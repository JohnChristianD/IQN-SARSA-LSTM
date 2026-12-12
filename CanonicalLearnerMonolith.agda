{-# OPTIONS
--rewriting
--confluence-check
--no-eta-equality
--erased-funext
--erased-quotients
--erased-propext
--prop
--no-projection-like
--no-fast-reduce
--sized-types
#-}

module CanonicalLearnerMonolith where

open import Agda.Primitive using (Level ; lzero ; lsuc ; _⊔_ ; Prop) public
open import Agda.Builtin.Equality.Rewrite public
open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to _Σ,_)
open import Agda.Builtin.String using () renaming (String to ReflString)
-- These imports provide erased function extensionality and set quotients.
open import Agda.Builtin.Erased.Funext public
import Agda.Builtin.Erased.Quotient
open import Agda.Builtin.Erased.Propext public using (propext)
open import Haskell.Prelude public
open import Haskell.Prim.Thunk public hiding (↑_)

-- Keep the runtime-relevant reflection surface explicit and collision-free.
-- The local audit opens the complete API only inside its compile-time module.
open import Agda.Builtin.Reflection public
  using
    ( Name; primQNameEquality; primShowQName
    ; visible; hidden; instance′
    ; relevant
    ; ArgInfo; arg-info; Arg; arg
    ; modality; Quantity; quantity-0; quantity-ω
    ; Term; var; con; def; lam; pat-lam; lit; meta; unknown; agda-sort
    ; Clause; clause; absurd-clause
    ; Definition; function; data-type; record-type; data-cons; axiom; prim-fun
    ; strErr
    ; TC; bindTC; returnTC; unify; typeError; quoteTC; getDefinition; getType; withReconstructed
    )
module Refl = Agda.Builtin.Reflection

-- Every directly used library is re-exported in full under a public module
-- name. The unqualified imports below retain only collision-free conveniences;
-- no library API is hidden: colliding names remain available qualified here.
module PublicAgdaPrimitive = Agda.Primitive
module PublicEqualityRewrite = Agda.Builtin.Equality.Rewrite
module PublicBuiltinSigma = Agda.Builtin.Sigma
module PublicBuiltinString = Agda.Builtin.String
module PublicErasedFunext = Agda.Builtin.Erased.Funext
module PublicErasedQuotient = Agda.Builtin.Erased.Quotient
module PublicErasedPropext = Agda.Builtin.Erased.Propext
module PublicHaskellPrelude = Haskell.Prelude
module PublicThunk = Haskell.Prim.Thunk

{-# FOREIGN AGDA2HS
import Numeric (log1p)

hsLog1pDouble :: Double -> Double
hsLog1pDouble = log1p
#-}

-- ============================================================================
-- SECTION I. METATHEORY + METAPROGRAMMING (FOUNDATIONS)
-- ============================================================================
natLeBool : Nat -> Nat -> Bool
natLeBool m n = m <= n

-- Enumerate a bounded natural range through the Prelude Enum instance.
natTokens : Nat -> List Nat
natTokens n = enumFromTo 1 n

{-# COMPILE AGDA2HS natTokens #-}

{-# COMPILE AGDA2HS natLeBool #-}

-- Explicit duplicators for the scalar types admitted by the affine
-- runtime. Their semantics are defined here, once, and extracted directly.
dupInt : Int -> (Int × Int)
dupInt x = x , x

dupInteger : Integer -> (Integer × Integer)
dupInteger x = x , x

dupNat : Nat -> (Nat × Nat)
dupNat x = x , x

dupBool : Bool -> (Bool × Bool)
dupBool x = x , x

@0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
dupIntSpec x = refl

@0 dupIntegerSpec : ∀ x -> dupInteger x ≡ (x , x)
dupIntegerSpec x = refl

@0 dupNatSpec : ∀ x -> dupNat x ≡ (x , x)
dupNatSpec x = refl

@0 dupBoolSpec : ∀ x -> dupBool x ≡ (x , x)
dupBoolSpec x = refl

{-# COMPILE AGDA2HS dupInt #-}
{-# COMPILE AGDA2HS dupInteger #-}
{-# COMPILE AGDA2HS dupNat #-}
{-# COMPILE AGDA2HS dupBool #-}

-- Native Double is isolated behind the two transcendental fallbacks.
hsExpDouble : Double -> Double
hsExpDouble = exp

hsLogDouble : Double -> Double
hsLogDouble = log

-- Agda fallback is log(1+x); extracted Haskell uses Numeric.log1p.
hsLog1pDouble : Double -> Double
hsLog1pDouble x = hsLogDouble (1.0 + x)

{-# COMPILE AGDA2HS hsExpDouble #-}
{-# COMPILE AGDA2HS hsLogDouble #-}
{-# COMPILE AGDA2HS hsLog1pDouble existing #-}

-- Q32.32 arithmetic uses signed Int storage and arbitrary-precision Integer
-- intermediates. Conversion back to Int is saturating; multiplication and
-- division truncate toward zero. fixedDiv and fixedRatio require nonzero
-- denominators. fixedSqrt maps negative inputs to zero.
fixedScale : Integer
fixedScale = 4294967296

fixedScaleSquared : Integer
fixedScaleSquared = fixedScale * fixedScale

fixedMaxInteger : Integer
fixedMaxInteger = 9223372036854775807

fixedMinInteger : Integer
fixedMinInteger = -9223372036854775808

fixedSaturate : Integer -> Int
fixedSaturate value =
  if fixedMaxInteger < value then Haskell.Prelude.fromInteger fixedMaxInteger
  else if value < fixedMinInteger then Haskell.Prelude.fromInteger fixedMinInteger
  else Haskell.Prelude.fromInteger value

fixedZero : Int
fixedZero = 0

fixedOne : Int
fixedOne = 4294967296

fixedRatio : Int -> Int -> Int
fixedRatio numerator denominator =
  fixedSaturate
    (quot (toInteger numerator * fixedScale)
          (toInteger denominator))

fixedMul : Int -> Int -> Int
fixedMul left right =
  fixedSaturate
    (quot (toInteger left * toInteger right) fixedScale)

fixedDiv : Int -> Int -> Int
fixedDiv numerator denominator =
  fixedSaturate
    (quot (toInteger numerator * fixedScale)
          (toInteger denominator))

fixedAdd : Int -> Int -> Int
fixedAdd left right =
  fixedSaturate (toInteger left + toInteger right)

fixedSub : Int -> Int -> Int
fixedSub left right =
  fixedSaturate (toInteger left - toInteger right)

fixedIntegerSqrt : List Nat -> Integer -> Integer -> Integer
fixedIntegerSqrt [] _ estimate = estimate
fixedIntegerSqrt (_ ∷ fuel) value estimate =
  let next = quot (estimate + quot value estimate) 2
  in if estimate <= next then estimate
     else fixedIntegerSqrt fuel value next

fixedSqrt : Int -> Int
fixedSqrt value =
  if value < 0 then fixedZero
  else
    let radicand = toInteger value * fixedScale
    in if radicand == 0 then fixedZero
       else fixedSaturate
         (fixedIntegerSqrt (natTokens 128) radicand radicand)

-- sqrt((numerator/S)/(denominator/S)) with one wide radicand.
-- Q32.32 output raw = isqrt(numeratorRaw * S² / denominatorRaw).
fixedSqrtRatio : Int -> Int -> Int
fixedSqrtRatio numerator denominator =
  if numerator <= 0 || denominator <= 0 then fixedZero
  else
    let radicand =
          quot (toInteger numerator * fixedScaleSquared)
               (toInteger denominator)
    in if radicand == 0 then fixedZero
       else fixedSaturate
         (fixedIntegerSqrt (natTokens 128) radicand radicand)

fixedToDouble : Int -> Double
fixedToDouble value =
  Haskell.Prelude.fromInteger (toInteger value) / 4294967296.0

fixedFromDouble : Double -> Int
fixedFromDouble value =
  if value >= 2147483648.0 then Haskell.Prelude.fromInteger fixedMaxInteger
  else if value <= -2147483648.0 then Haskell.Prelude.fromInteger fixedMinInteger
  else fixedSaturate
    (Haskell.Prelude.truncate (value * 4294967296.0))

fixedExp : Int -> Int
fixedExp value =
  fixedFromDouble (hsExpDouble (fixedToDouble value))

fixedLog1pFallback : Int -> Int
fixedLog1pFallback value =
  fixedFromDouble (hsLog1pDouble (fixedToDouble value))

fixedLog : Int -> Int
fixedLog value = fixedFromDouble (hsLogDouble (fixedToDouble value))

-- The exact Q32.32 L2 retention numerator is S² - η_raw·λ_raw.
-- Keeping this as Integer avoids overflowing the 64-bit Int product.
fixedL2RetentionNumerator : Int -> Int -> Integer
fixedL2RetentionNumerator learningRate l2Decay =
  fixedScaleSquared - toInteger learningRate * toInteger l2Decay

-- Both optimizer coefficients are computed once per transition:
-- rho = 1 - eta*lambda, and eta*S² for the signed displacement.
fixedL2StepNumerator : Int -> Integer
fixedL2StepNumerator learningRate =
  toInteger learningRate * fixedScaleSquared

fixedL2WeightUpdateWithStep :
  Integer -> Integer -> Int -> Int -> Int
fixedL2WeightUpdateWithStep retentionNumerator stepNumerator direction weight =
  let signedStep =
        if direction < 0 then 0 - stepNumerator
        else if direction > 0 then stepNumerator
        else 0
      numerator =
        retentionNumerator * toInteger weight - signedStep
  in fixedSaturate (quot numerator fixedScaleSquared)

-- Convenience specification of the per-coordinate update; the runtime
-- stream passes the precomputed step numerator to avoid recomputing it.
fixedL2WeightUpdate :
  Integer -> Int -> Int -> Int -> Int
fixedL2WeightUpdate retentionNumerator learningRate direction weight =
  fixedL2WeightUpdateWithStep retentionNumerator
    (fixedL2StepNumerator learningRate) direction weight

{-# COMPILE AGDA2HS fixedL2RetentionNumerator #-}
{-# COMPILE AGDA2HS fixedL2StepNumerator #-}
{-# COMPILE AGDA2HS fixedL2WeightUpdateWithStep #-}
{-# COMPILE AGDA2HS fixedL2WeightUpdate #-}

{-# COMPILE AGDA2HS fixedScale #-}
{-# COMPILE AGDA2HS fixedScaleSquared #-}
{-# COMPILE AGDA2HS fixedMaxInteger #-}
{-# COMPILE AGDA2HS fixedMinInteger #-}
{-# COMPILE AGDA2HS fixedZero #-}
{-# COMPILE AGDA2HS fixedOne #-}
{-# COMPILE AGDA2HS fixedSaturate #-}
{-# COMPILE AGDA2HS fixedRatio #-}
{-# COMPILE AGDA2HS fixedMul #-}
{-# COMPILE AGDA2HS fixedDiv #-}
{-# COMPILE AGDA2HS fixedAdd #-}
{-# COMPILE AGDA2HS fixedSub #-}
{-# COMPILE AGDA2HS fixedIntegerSqrt #-}
{-# COMPILE AGDA2HS fixedSqrt #-}
{-# COMPILE AGDA2HS fixedSqrtRatio #-}
{-# COMPILE AGDA2HS fixedToDouble #-}
{-# COMPILE AGDA2HS fixedFromDouble #-}
{-# COMPILE AGDA2HS fixedExp #-}
{-# COMPILE AGDA2HS fixedLog1pFallback #-}
{-# COMPILE AGDA2HS fixedLog #-}



record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor MkAffPair
  field
    affFst : a
    affSnd : b

open AffPair public

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

-- ============================================================================
-- SECTION I. METATHEORY CORE (SMN + DEPENDENT CHOICE)
-- ============================================================================

module Metatheory where

  @0 eqSym : ∀ {a : Set} {x y : a} -> x ≡ y -> y ≡ x
  eqSym refl = refl

  @0 eqTrans : ∀ {a : Set} {x y z : a} -> x ≡ y -> y ≡ z -> x ≡ z
  eqTrans refl q = q

  @0 eqCong : ∀ {a b : Set} (f : a -> b) {x y : a} -> x ≡ y -> f x ≡ f y
  eqCong _ refl = refl

  -- BendTT's Rwt: the sole proof-directed equality transport.
  -- Its refl computation is definitional; it is not a global rewrite rule.
  @0 bendRwt :
    ∀ {a : Set} (P : a -> Set) {x y : a} ->
      x ≡ y -> P x -> P y
  bendRwt _ refl px = px

  data Depth : Set where
    dZero : Depth
    dSuc  : Depth -> Depth

  @0 dN : Nat -> Depth
  dN zero    = dZero
  dN (suc n) = dSuc (dN n)

  data Ty : Set where
    tInt  : Ty
    tVar  : Depth -> Ty
    tArr  : Ty -> Ty -> Ty
    tProd : Ty -> Ty -> Ty
    tAll  : Ty -> Ty

  data Env : Set where
    nil  : Env
    cons : Ty -> Env -> Env

  lookupTy : Depth -> Env -> Ty
  lookupTy _        nil          = tInt
  lookupTy dZero    (cons h _)   = h
  lookupTy (dSuc n) (cons _ rst) = lookupTy n rst

  El : Depth -> Env -> Ty -> Set
  El dZero     e c           = Int
  El (dSuc d)  e tInt        = Int
  El (dSuc d)  e (tArr a b)  = El d e a -> El d e b
  El (dSuc d)  e (tProd a b) = AffPair (El d e a) (El d e b)
  El (dSuc d)  e (tVar i)    = El d e (lookupTy i e)
  El (dSuc d)  e (tAll body) = (a : Ty) -> El d (cons a e) body

  -- Definitional computation lemmas; no postulated rewrite equations.
  @0 elZero : ∀ e c -> El dZero e c ≡ Int
  elZero e c = refl

  @0 elInt : ∀ d e -> El (dSuc d) e tInt ≡ Int
  elInt d e = refl

  @0 elArr : ∀ d e a b -> El (dSuc d) e (tArr a b) ≡ (El d e a -> El d e b)
  elArr d e a b = refl

  @0 elProd : ∀ d e a b -> El (dSuc d) e (tProd a b) ≡ AffPair (El d e a) (El d e b)
  elProd d e a b = refl

  @0 elVar : ∀ d e i -> El (dSuc d) e (tVar i) ≡ El d e (lookupTy i e)
  elVar d e i = refl

  @0 elAll : ∀ d e body -> El (dSuc d) e (tAll body) ≡ ((a : Ty) -> El d (cons a e) body)
  elAll d e body = refl

  data Bot : Set where

  Not : Set -> Set
  Not p = p -> Bot

  record Exists (dom : Set) (pred : dom -> Set) : Set where
    no-eta-equality
    constructor witness
    field
      val : dom
      prf : pred val

  data LeNat : Nat -> Nat -> Set where
    zLe : ∀ {n} -> LeNat zero n
    sLe : ∀ {m n} -> LeNat m n -> LeNat (suc m) (suc n)

  data StepRes : Set where
    halt    : Nat -> StepRes
    pending : StepRes

  postulate
    _↦_ : {i j : Level}{A : Set i}{B : Set j} → A → B → Set (i ⊔ j)

  {-# BUILTIN REWRITE _↦_ #-}


  postulate
    qStep : Nat -> Nat -> Nat -> StepRes
    qSmn  : Nat -> Nat -> Nat
    qPair : Nat -> Nat -> Nat

  RunsTo : Nat -> Nat -> Nat -> Set
  RunsTo e x v = Exists Nat (\ fuel -> qStep e x fuel ≡ halt v)

  postulate
    @0 qStepStationary :
      ∀ e x fuel₁ fuel₂ v ->
      LeNat fuel₁ fuel₂ ->
      qStep e x fuel₁ ≡ halt v ->
      qStep e x fuel₂ ≡ halt v

    qStepZero    : ∀ e x -> qStep e x zero ↦ pending
    qStepSmnRule : ∀ e idx x fuel -> qStep (qSmn e idx) x (suc fuel) ↦ qStep e (qPair idx x) fuel

  {-# REWRITE qStepZero qStepSmnRule #-}

  pending≢halt : ∀ {v} -> pending ≡ halt v -> Bot
  pending≢halt ()

  botElim : ∀ {@0 a : Set} -> Bot -> a
  botElim ()

  qStepSmn :
    ∀ e idx x v ->
    AffPair
      (RunsTo (qSmn e idx) x v ->
       RunsTo e (qPair idx x) v)
      (RunsTo e (qPair idx x) v ->
       RunsTo (qSmn e idx) x v)
  qStepSmn e idx x v = MkAffPair fwd bwd
    where
      fwd : RunsTo (qSmn e idx) x v -> RunsTo e (qPair idx x) v
      fwd p with Exists.val p | Exists.prf p
      ... | zero  | eq = botElim (pending≢halt eq)
      ... | suc k | eq = witness k eq

      bwd : RunsTo e (qPair idx x) v -> RunsTo (qSmn e idx) x v
      bwd p = witness (suc (Exists.val p)) (Exists.prf p)

  record CanonicalLearnerSemantics : Set where
    no-eta-equality
    constructor mkCanonicalLearnerSemantics
    field
      @0 semanticsStationary :
        ∀ e x fuel₁ fuel₂ v ->
        LeNat fuel₁ fuel₂ ->
        qStep e x fuel₁ ≡ halt v ->
        qStep e x fuel₂ ≡ halt v
      semanticsSMN :
        ∀ e idx x v ->
        AffPair
          (RunsTo (qSmn e idx) x v ->
           RunsTo e (qPair idx x) v)
          (RunsTo e (qPair idx x) v ->
           RunsTo (qSmn e idx) x v)

  bellmanSelectAff : Nat -> (Nat -> Int) -> Nat
  bellmanSelectAff zero    _ = zero
  bellmanSelectAff (suc h) f =
    let bestRest = bellmanSelectAff h f
    in if f bestRest < f (suc h) then suc h else bestRest

  data Polarity : Set where
    pos : Polarity
    neg : Polarity

  infixr 7 _⊗_ _⊕_ _&_ _⅋_
  infix  8 ↑_ ↓_ ¬⁺_ ¬⁻_

  data 𝕋 : Polarity -> Set where
    _⊗_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _⊕_       : 𝕋 pos -> 𝕋 pos -> 𝕋 pos
    _&_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    _⅋_       : 𝕋 neg -> 𝕋 neg -> 𝕋 neg
    𝟙         : 𝕋 pos
    𝟘         : 𝕋 pos
    linTop    : 𝕋 neg
    linBottom : 𝕋 neg
    ↑_        : 𝕋 pos -> 𝕋 neg
    ↓_        : 𝕋 neg -> 𝕋 pos
    ¬⁺_       : 𝕋 pos -> 𝕋 pos
    ¬⁻_       : 𝕋 neg -> 𝕋 neg

  infix 9 ○_ ●_

  data T : Set where
    ○_ : ∀ {p} -> 𝕋 p -> T
    ●_ : ∀ {p} -> 𝕋 p -> T

  infix 5 :-_

  data J : Set where
    :-_ : T -> J
    #   : J

  data Occur : Set where
    ■ : Occur
    □ : Occur

  data SplitOcc : Occur -> Occur -> Occur -> Set where
    spLR : SplitOcc ■ □ ■
    spRL : SplitOcc □ ■ ■
    sp00 : SplitOcc □ □ □

  infixl 6 _∷ᶜ_

  data Ctx : Set where
    ε    : Ctx
    _∷ᶜ_ : Ctx -> (T × Occur) -> Ctx

  allZero : Ctx -> Ctx
  allZero ε              = ε
  allZero (g ∷ᶜ (t , _)) = allZero g ∷ᶜ (t , □)

  data _∋_ : Ctx -> T -> Set where
    zVar : ∀ {g t u} -> (g ∷ᶜ (t , u)) ∋ t
    sVar : ∀ {g t x u} -> g ∋ t -> (g ∷ᶜ (x , u)) ∋ t

  markVar : ∀ {g t} -> g ∋ t -> Ctx
  markVar (zVar {g} {t})    = allZero g ∷ᶜ (t , ■)
  markVar (sVar {x = x} ix) = markVar ix ∷ᶜ (x , □)

  data _⊎_≅_ : Ctx -> Ctx -> Ctx -> Set where
    spNil  : ε ⊎ ε ≅ ε
    spCons : ∀ {g1 g2 g3 t u1 u2 u3} -> g1 ⊎ g2 ≅ g3 -> SplitOcc u1 u2 u3 ->
             (g1 ∷ᶜ (t , u1)) ⊎ (g2 ∷ᶜ (t , u2)) ≅ (g3 ∷ᶜ (t , u3))

  infix 4 _⊢_

  data _⊢_ : Ctx -> J -> Set where
    var        : ∀ {g t} (ix : g ∋ t) -> markVar ix ⊢ :- t
    _·_        : ∀ {g1 g2 g3 p} {a : 𝕋 p} -> g1 ⊢ :- (● a) -> g2 ⊢ :- (○ a) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ #
    affineDrop : ∀ {g j t} -> g ⊢ j -> (g ∷ᶜ (t , □)) ⊢ j
    ⊢𝟙         : ε ⊢ :- (○ 𝟙)
    ⊢linTop    : ∀ {g} -> g ⊢ :- (● linTop)
    ⊢⊗         : ∀ {g1 g2 g3} {a b : 𝕋 pos} -> g1 ⊢ :- (○ a) -> g2 ⊢ :- (○ b) -> g1 ⊎ g2 ≅ g3 -> g3 ⊢ :- (○ (a ⊗ b))
    ⊢⊕₁        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ a) -> g ⊢ :- (○ (a ⊕ b))
    ⊢⊕₂        : ∀ {g} {a b : 𝕋 pos} -> g ⊢ :- (○ b) -> g ⊢ :- (○ (a ⊕ b))
    ⊢&         : ∀ {g} {a b : 𝕋 neg} -> g ⊢ :- (● a) -> g ⊢ :- (● b) -> g ⊢ :- (● (a & b))
    ⊢⅋         : ∀ {g} {a b : 𝕋 neg} -> ((g ∷ᶜ (○ (↓ a) , ■)) ∷ᶜ (○ (↓ b) , ■)) ⊢ # -> g ⊢ :- (● (a ⅋ b))
    ⊢↑         : ∀ {g} {a : 𝕋 pos} -> (g ∷ᶜ (○ a , ■)) ⊢ # -> g ⊢ :- (○ (↑ a))
    ⊢↓         : ∀ {g} {a : 𝕋 neg} -> (g ∷ᶜ (● a , ■)) ⊢ # -> g ⊢ :- (● (↓ a))

  splitZeroL : (g : Ctx) -> allZero g ⊎ g ≅ g
  splitZeroL ε              = spNil
  splitZeroL (g ∷ᶜ (_ , □)) = spCons (splitZeroL g) sp00
  splitZeroL (g ∷ᶜ (_ , ■)) = spCons (splitZeroL g) spRL

  ctxFromOccs : List Occur -> Ctx
  ctxFromOccs []       = ε
  ctxFromOccs (u ∷ us) = ctxFromOccs us ∷ᶜ (○ 𝟙 , u)

  tensorOfOccs : List Occur -> 𝕋 pos
  tensorOfOccs []       = 𝟙
  tensorOfOccs (□ ∷ us) = tensorOfOccs us
  tensorOfOccs (■ ∷ us) = 𝟙 ⊗ tensorOfOccs us

  synthTensorProof : (us : List Occur) -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us)
  synthTensorProof []       = ⊢𝟙
  synthTensorProof (□ ∷ us) = affineDrop (synthTensorProof us)
  synthTensorProof (■ ∷ us) =
    ⊢⊗ (var (zVar {g = ctxFromOccs us} {t = ○ 𝟙} {u = ■}))
       (affineDrop (synthTensorProof us))
       (spCons (splitZeroL (ctxFromOccs us)) spLR)

  mkAffCert : (us : List Occur) -> Exists (List Occur) (\ vs -> ctxFromOccs vs ⊢ :- (○ tensorOfOccs vs))
  mkAffCert us = witness us (synthTensorProof us)

  mutual
    interpPos : 𝕋 pos -> Ty
    interpPos (a ⊗ b) = tProd (interpPos a) (interpPos b)
    interpPos (a ⊕ b) = tProd tInt (tProd (interpPos a) (interpPos b))
    interpPos 𝟙       = tInt
    interpPos 𝟘       = tInt
    interpPos (↓ a)   = interpNeg a
    interpPos (¬⁺ a)  = tArr (interpPos a) tInt

    interpNeg : 𝕋 neg -> Ty
    interpNeg (a & b)   = tProd (interpNeg a) (interpNeg b)
    interpNeg (a ⅋ b)   = tArr (interpNeg a) (interpNeg b)
    interpNeg linTop    = tInt
    interpNeg linBottom = tInt
    interpNeg (↑ a)     = tArr (interpPos a) tInt
    interpNeg (¬⁻ a)    = tArr (interpNeg a) tInt

  interpTy : ∀ {p} -> 𝕋 p -> Ty
  interpTy {pos} a = interpPos a
  interpTy {neg} a = interpNeg a

  interpT : T -> Ty
  interpT (○ a) = interpTy a
  interpT (● a) = interpTy a

  @0 tensorN : Nat -> 𝕋 pos
  tensorN zero    = 𝟙
  tensorN (suc n) = 𝟙 ⊗ tensorN n

  @0 modelLinTy : 𝕋 pos
  modelLinTy = tensorN 17

  @0 modelElTy : Ty
  modelElTy = interpPos modelLinTy

  @0 stepElCode : Ty
  stepElCode = tAll (tArr (tArr (tVar dZero) (tVar dZero)) (tArr modelElTy modelElTy))

  @0 optCtx : Ctx
  @0 optCtx = (ε ∷ᶜ (○ (↓ (↑ 𝟙)) , ■)) ∷ᶜ (● (↑ 𝟙) , □)

  @0 optIx : optCtx ∋ (○ (↓ (↑ 𝟙)))
  @0 optIx = sVar (zVar {g = ε} {t = ○ (↓ (↑ 𝟙))} {u = ■})

  @0 optCert : optCtx ⊢ :- (○ (↓ (↑ 𝟙)))
  optCert = var optIx

open Metatheory public

-- Pédrot's CT∃ is proposition-valued, not computational Sigma data.
-- --prop gives definitional proof irrelevance; elimination from Squash into
-- computational Set data is intentionally unavailable.
data Squash (A : Set) : Prop where
  squash : A -> Squash A

KleeneTrace : Nat -> Nat -> Nat -> Nat -> Set
KleeneTrace program input fuel output =
  qStep program input fuel ≡ halt output

-- CT is proposition-valued: both the program witness and each
-- per-input fuel witness live beneath truncation. No computational Sigma
-- witness is exposed by the CT interface.
CT : (Nat -> Nat) -> Prop
CT f =
  Squash
    (Σ Nat
      (λ program ->
        (n : Nat) ->
        Σ Nat
          (λ fuel -> KleeneTrace program n fuel (f n))))

-- The MLTT term grammar mirrors Pédrot's one-universe fragment, including
-- the three quotation primitives. Binders use de Bruijn indices.
data MLTTSort : Set where
  mlSet : MLTTSort

data MLTTTerm : Set where
  mlRel       : Nat -> MLTTTerm
  mlSort      : MLTTSort -> MLTTTerm
  mlProd      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlLambda    : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlApp       : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlNatTy     : MLTTTerm
  mlZero      : MLTTTerm
  mlSucc      : MLTTTerm -> MLTTTerm
  mlNatElim   : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlEmptyTy   : MLTTTerm
  mlEmptyElim : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlSigma     : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlPair      : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlFst       : MLTTTerm -> MLTTTerm
  mlSnd       : MLTTTerm -> MLTTTerm
  mlId        : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlRefl      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlIdElim    : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
  mlQuote     : MLTTTerm -> MLTTTerm
  mlStep      : MLTTTerm -> MLTTTerm -> MLTTTerm
  mlReflect   : MLTTTerm -> MLTTTerm -> MLTTTerm

mlUpRen : (Nat -> Nat) -> Nat -> Nat
mlUpRen rho zero = zero
mlUpRen rho (suc n) = suc (rho n)

mutual
  mlRename : (Nat -> Nat) -> MLTTTerm -> MLTTTerm
  mlRename rho (mlRel n) = mlRel (rho n)
  mlRename rho (mlSort s) = mlSort s
  mlRename rho (mlProd a b) =
    mlProd (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlLambda a t) =
    mlLambda (mlRename rho a) (mlRename (mlUpRen rho) t)
  mlRename rho (mlApp f x) = mlApp (mlRename rho f) (mlRename rho x)
  mlRename rho mlNatTy = mlNatTy
  mlRename rho mlZero = mlZero
  mlRename rho (mlSucc n) = mlSucc (mlRename rho n)
  mlRename rho (mlNatElim p z s n) =
    mlNatElim (mlRename (mlUpRen rho) p)
      (mlRename rho z) (mlRename rho s) (mlRename rho n)
  mlRename rho mlEmptyTy = mlEmptyTy
  mlRename rho (mlEmptyElim p e) =
    mlEmptyElim (mlRename (mlUpRen rho) p) (mlRename rho e)
  mlRename rho (mlSigma a b) =
    mlSigma (mlRename rho a) (mlRename (mlUpRen rho) b)
  mlRename rho (mlPair a b x y) =
    mlPair (mlRename rho a) (mlRename (mlUpRen rho) b)
      (mlRename rho x) (mlRename rho y)
  mlRename rho (mlFst p) = mlFst (mlRename rho p)
  mlRename rho (mlSnd p) = mlSnd (mlRename rho p)
  mlRename rho (mlId a x y) =
    mlId (mlRename rho a) (mlRename rho x) (mlRename rho y)
  mlRename rho (mlRefl a x) = mlRefl (mlRename rho a) (mlRename rho x)
  mlRename rho (mlIdElim a x p hr y e) =
    mlIdElim (mlRename rho a) (mlRename rho x)
      (mlRename (mlUpRen (mlUpRen rho)) p)
      (mlRename rho hr) (mlRename rho y) (mlRename rho e)
  mlRename rho (mlQuote t) = mlQuote (mlRename rho t)
  mlRename rho (mlStep t u) = mlStep (mlRename rho t) (mlRename rho u)
  mlRename rho (mlReflect t u) = mlReflect (mlRename rho t) (mlRename rho u)

mlShift : MLTTTerm -> MLTTTerm
mlShift = mlRename suc

-- Pédrot's closedness convention ignores lambda annotations and pair types.
mlClosedn : Nat -> MLTTTerm -> Bool
mlClosedn depth (mlRel index) = natLeBool (suc index) depth
mlClosedn depth (mlSort _) = True
mlClosedn depth (mlProd a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlLambda _ body) = mlClosedn (suc depth) body
mlClosedn depth (mlApp f x) = mlClosedn depth f && mlClosedn depth x
mlClosedn depth mlNatTy = True
mlClosedn depth mlZero = True
mlClosedn depth (mlSucc n) = mlClosedn depth n
mlClosedn depth (mlNatElim p z s n) =
  mlClosedn (suc depth) p && mlClosedn depth z &&
  mlClosedn depth s && mlClosedn depth n
mlClosedn depth mlEmptyTy = True
mlClosedn depth (mlEmptyElim p e) =
  mlClosedn (suc depth) p && mlClosedn depth e
mlClosedn depth (mlSigma a b) =
  mlClosedn depth a && mlClosedn (suc depth) b
mlClosedn depth (mlPair _ _ x y) =
  mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlFst p) = mlClosedn depth p
mlClosedn depth (mlSnd p) = mlClosedn depth p
mlClosedn depth (mlId a x y) =
  mlClosedn depth a && mlClosedn depth x && mlClosedn depth y
mlClosedn depth (mlRefl a x) = mlClosedn depth a && mlClosedn depth x
mlClosedn depth (mlIdElim a x p hr y e) =
  mlClosedn depth a && mlClosedn depth x &&
  mlClosedn (suc (suc depth)) p &&
  mlClosedn depth hr && mlClosedn depth y && mlClosedn depth e
mlClosedn depth (mlQuote t) = mlClosedn depth t
mlClosedn depth (mlStep t u) = mlClosedn depth t && mlClosedn depth u
mlClosedn depth (mlReflect t u) = mlClosedn depth t && mlClosedn depth u

-- Deep normal/neutral test, structurally matching Pédrot's dnf/dne grammar.
mlIsNf : Bool -> MLTTTerm -> Bool
mlIsNf neutral (mlRel _) = True
mlIsNf neutral (mlSort _) = not neutral
mlIsNf neutral (mlProd a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlLambda _ body) = not neutral && mlIsNf False body
mlIsNf neutral (mlApp f x) = mlIsNf True f && mlIsNf False x
mlIsNf neutral mlNatTy = not neutral
mlIsNf neutral mlZero = not neutral
mlIsNf neutral (mlSucc n) = not neutral && mlIsNf False n
mlIsNf neutral (mlNatElim p z s n) =
  not neutral && mlIsNf False p && mlIsNf False z &&
  mlIsNf False s && mlIsNf True n
mlIsNf neutral mlEmptyTy = not neutral
mlIsNf neutral (mlEmptyElim p e) =
  not neutral && mlIsNf False p && mlIsNf True e
mlIsNf neutral (mlSigma a b) =
  not neutral && mlIsNf False a && mlIsNf False b
mlIsNf neutral (mlPair _ _ x y) =
  not neutral && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlFst p) = mlIsNf True p
mlIsNf neutral (mlSnd p) = mlIsNf True p
mlIsNf neutral (mlId a x y) =
  not neutral && mlIsNf False a && mlIsNf False x && mlIsNf False y
mlIsNf neutral (mlRefl a x) =
  not neutral && mlIsNf False a && mlIsNf False x
mlIsNf neutral (mlIdElim a x p hr y e) =
  not neutral && mlIsNf False a && mlIsNf False x &&
  mlIsNf False p && mlIsNf False hr && mlIsNf False y && mlIsNf True e
mlIsNf neutral (mlQuote t) =
  mlIsNf False t && not (mlClosedn zero t)
mlIsNf neutral (mlStep t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))
mlIsNf neutral (mlReflect t u) =
  mlIsNf False t && mlIsNf False u &&
  (not (mlClosedn zero t) || not (mlClosedn zero u))

mlPairCode : Nat -> Nat -> Nat
mlPairCode a b =
  let diagonal = a + b
  in diagonal * suc diagonal + b + b

mlCode1 : Nat -> Nat -> Nat
mlCode1 tag a = mlPairCode tag a

mlCode2 : Nat -> Nat -> Nat -> Nat
mlCode2 tag a b = mlPairCode tag (mlPairCode a b)

mlCode3 : Nat -> Nat -> Nat -> Nat -> Nat
mlCode3 tag a b c = mlPairCode tag (mlPairCode a (mlPairCode b c))

mlCode4 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode4 tag a b c d =
  mlPairCode tag (mlPairCode a (mlPairCode b (mlPairCode c d)))

mlCode6 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat
mlCode6 tag a b c d e f =
  mlPairCode tag
    (mlPairCode a (mlPairCode b (mlPairCode c
      (mlPairCode d (mlPairCode e f)))))

mlEncode : MLTTTerm -> Nat
mlEncode (mlRel n) = mlCode1 0 n
mlEncode (mlSort mlSet) = mlCode1 1 0
mlEncode (mlProd a b) = mlCode2 2 (mlEncode a) (mlEncode b)
mlEncode (mlLambda a t) = mlCode2 3 (mlEncode a) (mlEncode t)
mlEncode (mlApp f x) = mlCode2 4 (mlEncode f) (mlEncode x)
mlEncode mlNatTy = mlCode1 5 0
mlEncode mlZero = mlCode1 6 0
mlEncode (mlSucc n) = mlCode1 7 (mlEncode n)
mlEncode (mlNatElim p z s n) =
  mlCode4 8 (mlEncode p) (mlEncode z) (mlEncode s) (mlEncode n)
mlEncode mlEmptyTy = mlCode1 9 0
mlEncode (mlEmptyElim p e) = mlCode2 10 (mlEncode p) (mlEncode e)
mlEncode (mlSigma a b) = mlCode2 11 (mlEncode a) (mlEncode b)
mlEncode (mlPair a b x y) =
  mlCode4 12 (mlEncode a) (mlEncode b) (mlEncode x) (mlEncode y)
mlEncode (mlFst p) = mlCode1 13 (mlEncode p)
mlEncode (mlSnd p) = mlCode1 14 (mlEncode p)
mlEncode (mlId a x y) =
  mlCode3 15 (mlEncode a) (mlEncode x) (mlEncode y)
mlEncode (mlRefl a x) = mlCode2 16 (mlEncode a) (mlEncode x)
mlEncode (mlIdElim a x p hr y e) =
  mlCode6 17 (mlEncode a) (mlEncode x) (mlEncode p)
    (mlEncode hr) (mlEncode y) (mlEncode e)
mlEncode (mlQuote t) = mlCode1 18 (mlEncode t)
mlEncode (mlStep t u) = mlCode2 19 (mlEncode t) (mlEncode u)
mlEncode (mlReflect t u) = mlCode2 20 (mlEncode t) (mlEncode u)

mlNumeral : Nat -> MLTTTerm
mlNumeral zero = mlZero
mlNumeral (suc n) = mlSucc (mlNumeral n)

data MLTTNatView : Set where
  mlNotNumeral : MLTTNatView
  mlNumeralValue : Nat -> MLTTNatView

mlViewNat : MLTTTerm -> MLTTNatView
mlViewNat mlZero = mlNumeralValue zero
mlViewNat (mlSucc n) with mlViewNat n
... | mlNumeralValue k = mlNumeralValue (suc k)
... | mlNotNumeral = mlNotNumeral
mlViewNat _ = mlNotNumeral

-- Erase type annotations before assigning object-language codes.
-- Pédrot's full erase also contracts eta-expanded functions and pairs. This
-- local fragment canonicalizes annotations; it does not claim eta contraction.
mlErase : MLTTTerm -> MLTTTerm
mlErase (mlRel n) = mlRel n
mlErase (mlSort s) = mlSort s
mlErase (mlProd a b) = mlProd (mlErase a) (mlErase b)
mlErase (mlLambda _ body) = mlLambda (mlSort mlSet) (mlErase body)
mlErase (mlApp f x) = mlApp (mlErase f) (mlErase x)
mlErase mlNatTy = mlNatTy
mlErase mlZero = mlZero
mlErase (mlSucc n) = mlSucc (mlErase n)
mlErase (mlNatElim p z s n) =
  mlNatElim (mlErase p) (mlErase z) (mlErase s) (mlErase n)
mlErase mlEmptyTy = mlEmptyTy
mlErase (mlEmptyElim p e) = mlEmptyElim (mlErase p) (mlErase e)
mlErase (mlSigma a b) = mlSigma (mlErase a) (mlErase b)
mlErase (mlPair _ _ x y) =
  mlPair (mlSort mlSet) (mlSort mlSet) (mlErase x) (mlErase y)
mlErase (mlFst p) = mlFst (mlErase p)
mlErase (mlSnd p) = mlSnd (mlErase p)
mlErase (mlId a x y) = mlId (mlErase a) (mlErase x) (mlErase y)
mlErase (mlRefl a x) = mlRefl (mlErase a) (mlErase x)
mlErase (mlIdElim a x p hr y e) =
  mlIdElim (mlErase a) (mlErase x) (mlErase p)
    (mlErase hr) (mlErase y) (mlErase e)
mlErase (mlQuote t) = mlQuote (mlErase t)
mlErase (mlStep t u) = mlStep (mlErase t) (mlErase u)
mlErase (mlReflect t u) = mlReflect (mlErase t) (mlErase u)

mlQuoteKernel : MLTTTerm -> MLTTTerm
mlQuoteKernel t with mlClosedn zero t | mlIsNf False t
... | True | True = mlNumeral (mlEncode (mlErase t))
... | _ | _ = mlQuote t

mlQuoteClosedDnfRule :
  (t : MLTTTerm) ->
  mlClosedn zero t ≡ True ->
  mlIsNf False t ≡ True ->
  mlQuoteKernel t ≡ mlNumeral (mlEncode (mlErase t))
mlQuoteClosedDnfRule t closed normal rewrite closed | normal = refl

mlQuoteOpenStuck :
  mlQuoteKernel (mlRel zero) ≡ mlQuote (mlRel zero)
mlQuoteOpenStuck = refl

mlQuoteRedexStuck :
  mlQuoteKernel (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero) ≡
  mlQuote (mlApp (mlLambda mlNatTy (mlRel zero)) mlZero)
mlQuoteRedexStuck = refl

mlQuoteErasesLambdaAnnotation :
  mlQuoteKernel (mlLambda mlNatTy (mlRel zero)) ≡
  mlQuoteKernel (mlLambda (mlSort mlSet) (mlRel zero))
mlQuoteErasesLambdaAnnotation = refl

mlQuoteErasesPairAnnotations :
  mlQuoteKernel (mlPair mlNatTy mlNatTy mlZero mlZero) ≡
  mlQuoteKernel (mlPair (mlSort mlSet) (mlSort mlSet) mlZero mlZero)
mlQuoteErasesPairAnnotations = refl

record MLTTKleeneRun (program input : Nat) : Set where
  no-eta-equality
  constructor mkMLTTKleeneRun
  field
    mlRunFuel : Nat
    mlRunOutput : Nat
    mlRunEvidence : KleeneTrace program input mlRunFuel mlRunOutput

data MLTTOption (A : Set) : Set where
  mlNone : MLTTOption A
  mlSome : A -> MLTTOption A

-- Search fuel in increasing order. The returned trace therefore has least
-- fuel among all terminating runs visible within the supplied bound.
mlFindKleeneRun :
  (program input bound : Nat) -> MLTTOption (MLTTKleeneRun program input)
mlFindKleeneRun program input zero = mlNone
mlFindKleeneRun program input (suc bound)
  with mlFindKleeneRun program input bound
... | mlSome run = mlSome run
... | mlNone with qStep program input bound in stepEq
...   | pending = mlNone
...   | halt output = mlSome (mkMLTTKleeneRun bound output stepEq)

mlNoRunBeforeFirstStep :
  (program input : Nat) ->
  mlFindKleeneRun program input (suc zero) ≡ mlNone
mlNoRunBeforeFirstStep program input = refl

mlPartialNatType : MLTTTerm
mlPartialNatType = mlProd mlNatTy (mlShift mlNatTy)

mlTAnd : MLTTTerm -> MLTTTerm -> MLTTTerm
mlTAnd a b = mlSigma a (mlShift b)

mlIsValue : MLTTTerm -> MLTTTerm -> MLTTTerm
mlIsValue partial value = mlId mlNatTy partial (mlSucc value)

mlIsNil : MLTTTerm -> MLTTTerm
mlIsNil partial = mlId mlNatTy partial mlZero

mlShiftPartial : MLTTTerm -> MLTTTerm
mlShiftPartial partial =
  mlLambda mlNatTy
    (mlApp (mlShift partial) (mlSucc (mlRel zero)))

-- Object-language T(p,n,k,v), represented in the dependent MLTT syntax.
mlKleeneEvalType : MLTTTerm -> MLTTTerm -> MLTTTerm -> MLTTTerm
mlKleeneEvalType partial fuel value =
  mlApp
    (mlNatElim
      (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
      (mlLambda mlPartialNatType
        (mlIsValue (mlApp (mlRel zero) mlZero) (mlShift value)))
      (mlLambda mlNatTy
        (mlLambda (mlProd mlPartialNatType (mlShift (mlSort mlSet)))
          (mlLambda mlPartialNatType
            (mlTAnd
              (mlIsNil (mlApp (mlRel zero) mlZero))
              (mlApp (mlRel (suc zero))
                (mlShiftPartial (mlRel zero)))))))
      fuel)
    partial

mlQEvalType : Nat -> Nat -> MLTTTerm
mlQEvalType zero value =
  mlId mlNatTy (mlSucc (mlNumeral value)) (mlSucc (mlNumeral value))
mlQEvalType (suc fuel) value =
  mlTAnd (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)

-- Canonical MLTT proof term for qStep's nil^k · succ(value) trace.
mlQEvalTerm : Nat -> Nat -> MLTTTerm
mlQEvalTerm zero value =
  mlRefl mlNatTy (mlSucc (mlNumeral value))
mlQEvalTerm (suc fuel) value =
  mlPair (mlId mlNatTy mlZero mlZero) (mlQEvalType fuel value)
    (mlRefl mlNatTy mlZero) (mlQEvalTerm fuel value)

mlStepReady : MLTTTerm -> MLTTTerm -> Bool
mlStepReady program input =
  mlClosedn zero program && mlIsNf False program &&
  mlClosedn zero input && mlIsNf False input

-- The step primitive reduces to the first visible halting fuel, or remains
-- neutral when inputs are open/non-normal or the bounded search finds none.
mlStepKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlStepKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlNumeral (MLTTKleeneRun.mlRunFuel run)
... | mlNone = mlStep program input

mlStepKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlStepKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlStepKernelSearch program input n bound
... | _ | _ = mlStep program input

-- reflect returns the canonical MLTT trace term for the same first halting
-- run that step reports. mlQEvalTerm is the syntax-level trace certificate.
mlReflectKernelSearch : MLTTTerm -> MLTTTerm -> Nat -> Nat -> MLTTTerm
mlReflectKernelSearch program input n bound
  with mlFindKleeneRun (mlEncode (mlErase program)) n bound
... | mlSome run = mlQEvalTerm (MLTTKleeneRun.mlRunFuel run) (MLTTKleeneRun.mlRunOutput run)
... | mlNone = mlReflect program input

mlReflectKernel : MLTTTerm -> MLTTTerm -> Nat -> MLTTTerm
mlReflectKernel program input bound
  with mlStepReady program input | mlViewNat input
... | True | mlNumeralValue n =
  mlReflectKernelSearch program input n bound
... | _ | _ = mlReflect program input

record MLTTProgramRealizes (program : MLTTTerm) (f : Nat -> Nat) : Set where
  no-eta-equality
  field
    mlProgramClosed : mlClosedn zero program ≡ True
    mlProgramDnf : mlIsNf False program ≡ True
    mlProgramRuns :
      (n : Nat) ->
      Σ Nat (λ fuel -> KleeneTrace (mlEncode (mlErase program)) n fuel (f n))

mlttProgramCT :
  (program : MLTTTerm) (f : Nat -> Nat) ->
  MLTTProgramRealizes program f -> CT f
mlttProgramCT program f realizes =
  squash
    (mlEncode (mlErase program) Σ,
      λ n -> MLTTProgramRealizes.mlProgramRuns realizes n)

-- Constructive dependent choice over a sequence of possibly distinct fibres.
-- Each successor selector is explicit Sigma-style witness data; recursion on
-- Nat assembles the sequence without a dependent-choice postulate.
ddcNat : ∀ {X : Nat -> Set} (r : ∀ n -> X n -> X (suc n) -> Set) (x0 : X zero) ->
         (∀ n (x : X n) -> Exists (X (suc n)) (\ y -> r n x y)) ->
         Exists (∀ n -> X n)
           (\ seqFn -> AffPair (seqFn zero ≡ x0)
             (∀ n -> r n (seqFn n) (seqFn (suc n))))
ddcNat {X} r x0 step = witness seqFn (MkAffPair refl prfStep)
  where
    seqFn : ∀ n -> X n
    seqFn zero    = x0
    seqFn (suc n) = Exists.val (step n (seqFn n))

    prfStep : ∀ n -> r n (seqFn n) (seqFn (suc n))
    prfStep n = Exists.prf (step n (seqFn n))

@0 inductiveInvariantDC :
  ∀ {a : Set} (inv : a -> Set) (stepFn : a -> a) (x0 : a) ->
  inv x0 ->
  (∀ x -> inv x -> inv (stepFn x)) ->
  (seqFn : Nat -> a) ->
  seqFn zero ≡ x0 ->
  (∀ n -> seqFn (suc n) ≡ stepFn (seqFn n)) ->
  ∀ n -> inv (seqFn n)
inductiveInvariantDC inv _ x0 initOk _ seqFn eq0 _ zero =
  bendRwt inv (eqSym eq0) initOk
inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep (suc n) =
  bendRwt inv (eqSym (eqStep n))
    (stepOk (seqFn n)
      (inductiveInvariantDC inv stepFn x0 initOk stepOk seqFn eq0 eqStep n))

-- Dependent choice over an arbitrary explicitly indexed family.
-- This is witness projection, not a set-theoretic choice postulate.
acChoice : ∀ {A : Set} {B : A -> Set} {R : ∀ x -> B x -> Set} ->
           (∀ x -> Exists (B x) (R x)) ->
           Exists ((x : A) -> B x) (\ f -> ∀ x -> R x (f x))
acChoice choices =
  witness
    (\ x -> Exists.val (choices x))
    (\ x -> Exists.prf (choices x))

-- Countable dependent choice / AC-N, stated directly over X : Nat -> Set.
acChoiceN : ∀ {X : Nat -> Set} {P : (n : Nat) -> X n -> Set} ->
            (∀ n -> Exists (X n) (P n)) ->
            Exists ((n : Nat) -> X n) (\ f -> ∀ n -> P n (f n))
acChoiceN choices =
  witness
    (\ n -> Exists.val (choices n))
    (\ n -> Exists.prf (choices n))

dcNat : ∀ {a : Set} (r : a -> a -> Set) (x0 : a) ->
        (∀ x -> Exists a (\ y -> r x y)) ->
        Exists (Nat -> a)
          (\ seqFn -> AffPair (seqFn zero ≡ x0)
            (∀ n -> r (seqFn n) (seqFn (suc n))))
dcNat {a} r x0 step =
  ddcNat {X = \ _ -> a} (\ _ -> r) x0 (\ _ -> step)

open CanonicalLearnerSemantics public

canonicalLearnerSemantics : CanonicalLearnerSemantics
canonicalLearnerSemantics =
  mkCanonicalLearnerSemantics qStepStationary qStepSmn


-- One generic affine split; caller supplies a duplicator for a permitted scalar.
withPair : ∀ {a b c : Set} -> (a × b) -> (a -> b -> c) -> c
withPair (x , y) k = k x y

split2 :
  ∀ {a b : Set} ->
  (a -> a × a) -> a -> (a -> a -> b) -> b
split2 duplicate x k = withPair (duplicate x) k

falseEvidence : ∀ {b : Bool} → @0 (b ≡ False) → IsFalse b
falseEvidence refl = Haskell.Prelude.IsFalse.itsFalse

@0 split2Spec :
  ∀ {@0 a b : Set}
    (duplicate : a -> a × a) ->
    (∀ x -> duplicate x ≡ (x , x)) ->
    (x : a) -> (k : a -> a -> b) ->
    split2 duplicate x k ≡ k x x
split2Spec duplicate duplicateSpec x k =
  bendRwt (λ p -> withPair p k ≡ k x x)
    (eqSym (duplicateSpec x)) refl

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}



-- ============================================================================
-- ============================================================================
-- SECTION II. PHILOX4X32-10
--
-- Pure Agda specification of Random123 Philox4x32-10. Each 32-bit lane is
-- carried by Agda2HS-supported Word64; the lane invariant is maintained by
-- word32. Missing bitwise operations remain ordinary Agda functions.
-- The 128-bit counter is addressed directly; RandomGen.split is not involved.
-- ============================================================================

{-# FOREIGN AGDA2HS
word32 :: Natural -> Word
word32 value = fromIntegral (value `mod` 4294967296)

word32Nat :: Word -> Natural
word32Nat = fromIntegral

intToWord32 :: Int -> Word
intToWord32 value = fromIntegral (value `mod` 4294967296)

philoxWord32ToInt :: Word -> Int
philoxWord32ToInt = fromIntegral

#-}

word32 : Nat -> Word
word32 value =
  fromInteger (Haskell.Prelude.Integer.pos (mod value 4294967296))

-- Every call site supplies a Philox 32-bit lane, so this conversion
-- stays below 2^32 and the Prelude Int bridge is exact.
word32Nat : Word -> Nat
word32Nat value =
  unsafeIntToNat
    (Haskell.Prelude.integerToInt (Haskell.Prelude.wordToInteger value))

{-# COMPILE AGDA2HS word32Nat existing #-}

word32Half : Nat -> Nat
word32Half value = div value 2

word32Odd : Nat -> Bool
word32Odd value = mod value 2 == 1

xorBit32 : Bool -> Bool -> Bool
xorBit32 False False = False
xorBit32 False True = True
xorBit32 True False = True
xorBit32 True True = False

xorWord32Step32 :
  Nat × (Nat × (Nat × Nat)) ->
  Nat ->
  Nat × (Nat × (Nat × Nat))
xorWord32Step32 (acc , (left , (right , place))) _ =
  let (leftQuotient , leftBit) = divMod left 2
      (rightQuotient , rightBit) = divMod right 2
      bit = xorBit32 (leftBit == 1) (rightBit == 1)
      contribution = if bit then place else 0
  in (acc + contribution ,
      (leftQuotient , (rightQuotient , place + place)))

xorWord32 : Word -> Word -> Word
xorWord32 left right =
  let (result , _) =
        foldl' xorWord32Step32
          (0 , (word32Nat left , (word32Nat right , 1)))
          (enumFromTo 0 31)
  in word32 result

philoxMulHiLo32 : Word -> Word -> Word × Word
philoxMulHiLo32 left right =
  let product = word32Nat left * word32Nat right
      (high , low) = divMod product 4294967296
  in (word32 high , word32 low)

philoxRound32 :
  Word -> Word -> Nat ->
  Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRound32 key0 key1 round (c0 , (c1 , (c2 , c3))) =
  split2 dupNat round (\ round0 round1 ->
    let roundKey0 = word32 (word32Nat key0 + 2654435769 * round0)
        roundKey1 = word32 (word32Nat key1 + 3144134277 * round1)
    in withPair (philoxMulHiLo32 c0 (word32 3528531795)) (\ hi0 lo0 ->
       withPair (philoxMulHiLo32 c2 (word32 3449720151)) (\ hi1 lo1 ->
         (xorWord32 (xorWord32 hi1 c1) roundKey0 ,
           (lo1 ,
             (xorWord32 (xorWord32 hi0 c3) roundKey1 , lo0))))))

philoxRoundStep32 :
  Word -> Word ->
  Nat × (Word × (Word × (Word × Word))) ->
  Nat ->
  Nat × (Word × (Word × (Word × Word)))
philoxRoundStep32 key0 key1 (round , counter) _ =
  (round + 1 , philoxRound32 key0 key1 round counter)

philoxRounds32 :
  Nat -> Word -> Word -> Nat ->
  Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRounds32 rounds key0 key1 round counter =
  if rounds == 0 then counter
  else
    snd (foldl' (philoxRoundStep32 key0 key1)
      (round , counter) (enumFromTo 1 rounds))

philox4x32Core :
  Word -> Word -> Word -> Word -> Word -> Word ->
  Word × (Word × (Word × Word))
philox4x32Core key0 key1 c0 c1 c2 c3 =
  philoxRounds32 10
    (word32 (word32Nat key0))
    (word32 (word32Nat key1)) 0
    (word32 (word32Nat c0) ,
      (word32 (word32Nat c1) ,
        (word32 (word32Nat c2) , word32 (word32Nat c3))))

{-# COMPILE AGDA2HS word32 existing #-}
{-# COMPILE AGDA2HS word32Half #-}
{-# COMPILE AGDA2HS word32Odd #-}
{-# COMPILE AGDA2HS xorBit32 #-}
{-# COMPILE AGDA2HS xorWord32Step32 #-}
{-# COMPILE AGDA2HS xorWord32 #-}
{-# COMPILE AGDA2HS philoxMulHiLo32 #-}
{-# COMPILE AGDA2HS philoxRound32 #-}
{-# COMPILE AGDA2HS philoxRoundStep32 #-}
{-# COMPILE AGDA2HS philoxRounds32 #-}
{-# COMPILE AGDA2HS philox4x32Core #-}

intToWord32 : Int -> Word
intToWord32 value = word32 (unsafeIntToNat value)

{-# COMPILE AGDA2HS intToWord32 existing #-}

philoxWord32ToInt : Word -> Int
philoxWord32ToInt value =
  Haskell.Prelude.fromInteger (toInteger (word32Nat value))

philoxWordsToInt :
  Word × (Word × (Word × Word)) ->
  Int × (Int × (Int × Int))
philoxWordsToInt (w0 , (w1 , (w2 , w3))) =
  (philoxWord32ToInt w0 ,
    (philoxWord32ToInt w1 ,
      (philoxWord32ToInt w2 , philoxWord32ToInt w3)))

philox4x32Ten :
  Int -> Int -> Nat -> Nat -> Nat -> Nat ->
  Int × (Int × (Int × Int))
philox4x32Ten key0 key1 c0 c1 c2 c3 =
  philoxWordsToInt
    (philox4x32Core
      (intToWord32 key0) (intToWord32 key1)
      (word32 c0) (word32 c1) (word32 c2) (word32 c3))

{-# COMPILE AGDA2HS philoxWord32ToInt existing #-}
{-# COMPILE AGDA2HS philoxWordsToInt #-}
{-# COMPILE AGDA2HS philox4x32Ten #-}

-- SECTION III. RNN LEARNER + ITERATIVE CHAD RUNTIME
-- ============================================================================

-- Machine Int is used for signed keys/seeds. Nat carries nonnegative counters,
-- lengths and action indices. Continuous model quantities use Q32.32 Prelude Int.
-- Q32.32 uses Integer intermediates and saturating Int results.

-- The first Philox lane is uniform on [0,1); its centered form is uniform
-- on [-1,1). Conversion to Int is exact for all 32-bit lane values.
-- Q32.32 maps a Philox lane directly to raw fixed-point:
-- w / 2^32 has raw representation w; 2w / 2^32 - 1 has raw 2w - 2^32.
natToFixed : Nat -> Int
natToFixed value =
  fixedSaturate
    (toInteger value * fixedScale)
{-# COMPILE AGDA2HS natToFixed #-}

philoxWord32UnitFixed : Word -> Int
philoxWord32UnitFixed value =
  Haskell.Prelude.fromInteger (toInteger (word32Nat value))

philoxWord32CenteredFixed : Word -> Int
philoxWord32CenteredFixed value =
  fixedSaturate
    (2 * toInteger (word32Nat value) - fixedScale)

philoxFirstWord : Word × (Word × (Word × Word)) -> Word
philoxFirstWord (first , _) = first

philoxSecondWord : Word × (Word × (Word × Word)) -> Word
philoxSecondWord (_ , (second , _)) = second

philoxThirdWord : Word × (Word × (Word × Word)) -> Word
philoxThirdWord (_ , (_ , (third , _))) = third

philoxFourthWord : Word × (Word × (Word × Word)) -> Word
philoxFourthWord (_ , (_ , (_ , fourth))) = fourth

{-# COMPILE AGDA2HS philoxThirdWord #-}
{-# COMPILE AGDA2HS philoxFourthWord #-}

philoxFirstUnit :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstUnit key0 key1 episode stepIndex site block =
  philoxWord32UnitFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 block)))

philoxFirstCentered :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstCentered key0 key1 episode stepIndex site block =
  philoxWord32CenteredFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 block)))


{-# COMPILE AGDA2HS philoxWord32UnitFixed #-}
{-# COMPILE AGDA2HS philoxWord32CenteredFixed #-}
{-# COMPILE AGDA2HS philoxFirstWord #-}
{-# COMPILE AGDA2HS philoxSecondWord #-}
{-# COMPILE AGDA2HS philoxFirstUnit #-}
{-# COMPILE AGDA2HS philoxFirstCentered #-}




absAff : Int -> Int
absAff value =
  if value < 0 then fixedSaturate (0 - toInteger value) else value

minFixed : Int -> Int -> Int
minFixed left right = if left < right then left else right

maxFixed : Int -> Int -> Int
maxFixed left right = if left < right then right else left

appendList : List a -> List a -> List a
appendList [] ys = ys
appendList (x ∷ xs) ys = x ∷ appendList xs ys

listZerosFixed : Nat -> List Int
listZerosFixed n = map (λ _ -> fixedZero) (enumFromTo 1 n)

listSumFixed : List Int -> Int
listSumFixed [] = fixedZero
listSumFixed (x ∷ xs) = fixedAdd x (listSumFixed xs)

listAtFixed : Nat -> Int -> List Int -> Int
listAtFixed index fallback values =
  snd (foldl' advance (values , fallback) (enumFromTo 0 index))
  where
    advance : List Int × Int -> Nat -> List Int × Int
    advance ([] , result) _ = ([] , result)
    advance ((value ∷ rest) , result) position =
      if position == index then (rest , value) else (rest , result)

{-# COMPILE AGDA2HS absAff #-}
{-# COMPILE AGDA2HS minFixed #-}
{-# COMPILE AGDA2HS maxFixed #-}
{-# COMPILE AGDA2HS appendList #-}
{-# COMPILE AGDA2HS listZerosFixed #-}
{-# COMPILE AGDA2HS listSumFixed #-}
{-# COMPILE AGDA2HS listAtFixed #-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    gamma lambda tau munchausenAlpha learningRate beta2 l2Decay noiseScale kellyFraction : Int
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withHyper (MkHyper gm la t alpha lr b2 wd sigma kelly) k =
  k gm la t alpha lr b2 wd sigma kelly

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}

champHyper : Hyper
champHyper = MkHyper fixedOne (fixedRatio 19 20) fixedOne fixedOne
  (fixedRatio 1 1000) (fixedRatio 19999 20000)
  (fixedRatio 1 10000) (fixedRatio 1 2) fixedOne

{-# COMPILE AGDA2HS champHyper #-}

record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pTrace pEnvelope : Int
open ParamState public

withParam : ∀ {a : Set} -> ParamState -> (Int -> Int -> Int -> a) -> a
withParam (MkParam w e g) k = k w e g

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}

record NetworkShape : Set where
  no-eta-equality; pattern
  constructor MkNetworkShape
  field
    observationDim hiddenDim recurrentLayers actionCount : Nat
open NetworkShape public

withNetworkShape :
  ∀ {a : Set} -> NetworkShape ->
  (Nat -> Nat -> Nat -> Nat -> a) -> a
withNetworkShape (MkNetworkShape observation hiddenWidth layers actions) k =
  k observation hiddenWidth layers actions

{-# COMPILE AGDA2HS NetworkShape #-}
{-# COMPILE AGDA2HS withNetworkShape #-}

networkObservationDim : NetworkShape -> Nat
networkObservationDim shape =
  withNetworkShape shape (λ observation _ _ _ -> observation)

networkHiddenDim : NetworkShape -> Nat
networkHiddenDim shape =
  withNetworkShape shape (λ _ hiddenWidth _ _ -> hiddenWidth)

networkRecurrentLayers : NetworkShape -> Nat
networkRecurrentLayers shape =
  withNetworkShape shape (λ _ _ layers _ -> layers)

networkActionCount : NetworkShape -> Nat
networkActionCount shape =
  withNetworkShape shape (λ _ _ _ actions -> actions)

networkShapeValid : NetworkShape -> Bool
networkShapeValid shape =
  withNetworkShape shape (λ observation hiddenWidth layers actions ->
    natLeBool 1 observation && natLeBool 1 hiddenWidth &&
    natLeBool 1 layers && natLeBool 1 actions)

listLengthNat : List a -> Nat
listLengthNat [] = 0
listLengthNat (_ ∷ xs) = 1 + listLengthNat xs
{-# COMPILE AGDA2HS listLengthNat #-}

fixedL2AlignedLength : List Int -> List Int -> Nat
fixedL2AlignedLength [] _ = 0
fixedL2AlignedLength (_ ∷ _) [] = 0
fixedL2AlignedLength (_ ∷ weights) (_ ∷ steps) =
  suc (fixedL2AlignedLength weights steps)

fixedL2WeightsWithStep :
  Integer -> Integer -> List Int -> List Int -> List Int
fixedL2WeightsWithStep _ _ [] _ = []
fixedL2WeightsWithStep _ _ (_ ∷ _) [] = []
fixedL2WeightsWithStep retention stepNumerator
  (weight ∷ weights) (step ∷ steps) =
  fixedL2WeightUpdateWithStep retention stepNumerator step weight ∷
  fixedL2WeightsWithStep retention stepNumerator weights steps

fixedL2Weights :
  Integer -> Int -> List Int -> List Int -> List Int
fixedL2Weights retention learningRate weights steps =
  fixedL2WeightsWithStep retention (fixedL2StepNumerator learningRate)
    weights steps

@0 fixedL2SucCong : ∀ {left right : Nat} ->
  left ≡ right -> suc left ≡ suc right
fixedL2SucCong refl = refl

@0 fixedL2WeightsBishop :
  (retention stepNumerator : Integer) ->
  (weights steps : List Int) ->
  listLengthNat (fixedL2WeightsWithStep retention stepNumerator weights steps) ≡
  fixedL2AlignedLength weights steps
fixedL2WeightsBishop _ _ [] _ = refl
fixedL2WeightsBishop _ _ (_ ∷ _) [] = refl
fixedL2WeightsBishop retention stepNumerator (_ ∷ weights) (_ ∷ steps) =
  fixedL2SucCong
    (fixedL2WeightsBishop retention stepNumerator weights steps)

{-# COMPILE AGDA2HS fixedL2AlignedLength #-}
{-# COMPILE AGDA2HS fixedL2WeightsWithStep #-}
{-# COMPILE AGDA2HS fixedL2Weights #-}

takeNatCompat : Nat -> List a -> List a
takeNatCompat _ [] = []
takeNatCompat count (x ∷ xs) =
  if count < 1 then [] else λ {{countPositive}} →
    x ∷ takeNatCompat ((count - 1) {{falseEvidence countPositive}}) xs
{-# COMPILE AGDA2HS takeNatCompat #-}

networkRangeFrom : Nat -> Nat -> List Nat
networkRangeFrom start count =
  takeNatCompat count (enumFromTo start (start + count))

networkRange : Nat -> List Nat
networkRange count = networkRangeFrom zero count

networkReplicate : Nat -> a -> List a
networkReplicate count value =
  map (λ _ -> value) (networkRange count)

networkSumNat : List Nat -> Nat
networkSumNat [] = zero
networkSumNat (value ∷ values) =
  value + networkSumNat values

networkMaxNat : Nat -> Nat -> Nat
networkMaxNat left right =
  if natLeBool left right then right else left

networkEncoderSlots : NetworkShape -> Nat
networkEncoderSlots shape =
  networkObservationDim shape * networkHiddenDim shape

networkDecoderSlots : NetworkShape -> Nat
networkDecoderSlots shape =
  networkHiddenDim shape * networkActionCount shape

networkGruLayerSlots : NetworkShape -> Nat
networkGruLayerSlots shape =
  3 * networkHiddenDim shape * networkHiddenDim shape

networkMatrixSlots : NetworkShape -> List Nat
networkMatrixSlots shape =
  networkEncoderSlots shape ∷
  networkDecoderSlots shape ∷
  networkReplicate (networkRecurrentLayers shape)
    (networkGruLayerSlots shape)

-- SparseInit keeps at least one connection in each logical output block:
-- encoder, Q head, and candidate/update/highway block of every GRU layer.
networkMaskSlots : NetworkShape -> List Nat
networkMaskSlots shape =
  networkEncoderSlots shape ∷
  networkDecoderSlots shape ∷
  networkReplicate (3 * networkRecurrentLayers shape)
    (networkHiddenDim shape * networkHiddenDim shape)

networkMatrixFanIns : NetworkShape -> List Nat
networkMatrixFanIns shape =
  networkObservationDim shape ∷
  networkHiddenDim shape ∷
  networkReplicate (networkRecurrentLayers shape)
    (networkHiddenDim shape)

networkWeightCount : NetworkShape -> Nat
networkWeightCount shape = networkSumNat (networkMatrixSlots shape)

networkDecoderOffset : NetworkShape -> Nat
networkDecoderOffset = networkEncoderSlots

networkRecurrentOffset : NetworkShape -> Nat -> Nat
networkRecurrentOffset shape layer =
  networkEncoderSlots shape + networkDecoderSlots shape +
  layer * networkGruLayerSlots shape

{-# COMPILE AGDA2HS networkObservationDim #-}
{-# COMPILE AGDA2HS networkHiddenDim #-}
{-# COMPILE AGDA2HS networkRecurrentLayers #-}
{-# COMPILE AGDA2HS networkActionCount #-}
{-# COMPILE AGDA2HS networkShapeValid #-}
{-# COMPILE AGDA2HS networkRangeFrom #-}
{-# COMPILE AGDA2HS networkRange #-}
{-# COMPILE AGDA2HS networkReplicate #-}
{-# COMPILE AGDA2HS networkSumNat #-}
{-# COMPILE AGDA2HS networkMaxNat #-}
{-# COMPILE AGDA2HS networkEncoderSlots #-}
{-# COMPILE AGDA2HS networkDecoderSlots #-}
{-# COMPILE AGDA2HS networkGruLayerSlots #-}
{-# COMPILE AGDA2HS networkMatrixSlots #-}
{-# COMPILE AGDA2HS networkMaskSlots #-}
{-# COMPILE AGDA2HS networkMatrixFanIns #-}
{-# COMPILE AGDA2HS networkWeightCount #-}
{-# COMPILE AGDA2HS networkDecoderOffset #-}
{-# COMPILE AGDA2HS networkRecurrentOffset #-}

data MinGruFrame : Set where
  MkMinGruFrame : List Int -> List Int -> MinGruFrame

{-# COMPILE AGDA2HS MinGruFrame #-}

withMinGruFrame :
  ∀ {a : Set} -> MinGruFrame ->
  (List Int -> List Int -> a) -> a
withMinGruFrame (MkMinGruFrame observation noise) k =
  k observation noise

{-# COMPILE AGDA2HS withMinGruFrame #-}

data Model : Set where
  MkModel :
    NetworkShape -> List ParamState -> List MinGruFrame ->
    Int -> Int -> Bool -> Nat -> Model

{-# COMPILE AGDA2HS Model #-}

withModel :
  ∀ {a : Set} -> Model ->
  (NetworkShape -> List ParamState -> List MinGruFrame ->
   Int -> Int -> Bool -> Nat -> a) -> a
withModel (MkModel shape params frames actionGap qOld hasPending action) k =
  k shape params frames actionGap qOld hasPending action

{-# COMPILE AGDA2HS withModel #-}

modelAction : Model -> Nat
modelAction (MkModel _ _ _ _ _ _ action) = action

{-# COMPILE AGDA2HS modelAction #-}

data ModelStepResult : Set where
  ModelStepReady : Model -> ModelStepResult
  ModelStepObservationSizeMismatch : Nat -> Nat -> ModelStepResult

{-# COMPILE AGDA2HS ModelStepResult #-}

sigmoidAff : Int -> Int
sigmoidAff x =
  let z = fixedExp (fixedSub fixedZero (absAff x))
      denominator = fixedAdd fixedOne z
  in if x < fixedZero then fixedDiv z denominator
     else fixedDiv fixedOne denominator

sigmoidSlopeAff : Int -> Int
sigmoidSlopeAff x =
  let probability = sigmoidAff x
  in fixedMul probability (fixedSub fixedOne probability)

pufferCandidateAff : Int -> Int
pufferCandidateAff x =
  if x < fixedZero then sigmoidAff x else fixedAdd x (fixedRatio 1 2)

sigmoidJet : Int -> Int × Int
sigmoidJet x = (sigmoidAff x , sigmoidSlopeAff x)

pufferCandidateJet : Int -> Int × Int
pufferCandidateJet x =
  (pufferCandidateAff x ,
    (if x < fixedZero then sigmoidSlopeAff x else fixedOne))

mulCotangentPair : Int -> Int -> Int -> Int × Int
mulCotangentPair dy left right = (fixedMul dy right , fixedMul dy left)

{-# COMPILE AGDA2HS sigmoidJet #-}
{-# COMPILE AGDA2HS pufferCandidateJet #-}
{-# COMPILE AGDA2HS mulCotangentPair #-}

-- Kelly's canonical full-Kelly log-wealth utility. The admissible domain is
-- 1 + fR > 0. No clipping or finite bankruptcy sentinel is applied.
kellyGrossWealth : Int -> Int -> Int
kellyGrossWealth fraction simpleReturn = fixedAdd fixedOne (fixedMul fraction simpleReturn)

kellyReturnAdmissible : Int -> Int -> Bool
kellyReturnAdmissible fraction simpleReturn =
  kellyGrossWealth fraction simpleReturn > fixedZero

kellyLogGrowth : Int -> Int -> Int
kellyLogGrowth fraction simpleReturn =
  fixedLog1pFallback (fixedMul fraction simpleReturn)

kellyLogGrowthLoss : Int -> Int -> Int
kellyLogGrowthLoss fraction simpleReturn =
  fixedSub fixedZero (kellyLogGrowth fraction simpleReturn)

{-# COMPILE AGDA2HS sigmoidAff #-}
{-# COMPILE AGDA2HS sigmoidSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateAff #-}
{-# COMPILE AGDA2HS kellyGrossWealth #-}
{-# COMPILE AGDA2HS kellyReturnAdmissible #-}
{-# COMPILE AGDA2HS kellyLogGrowth #-}
{-# COMPILE AGDA2HS kellyLogGrowthLoss #-}

-- Marsaglia's polar method. Each Philox4x32 block supplies two
-- candidate pairs. A 32-block bound preserves the previous 64-candidate cap.
normalPolarTry : Int -> Int -> Bool × (Int × Int)
normalPolarTry u v =
  let radius = fixedAdd (fixedMul u u) (fixedMul v v)
  in if radius <= fixedZero || radius >= fixedOne then
       (False , (fixedZero , fixedZero))
     else
       let radialScale =
             fixedMul (fixedRatio 2 1)
               (fixedSub fixedZero (fixedLog radius))
           factor = fixedSqrtRatio radialScale radius
       in (True , (fixedMul u factor , fixedMul v factor))

normalPolarAttempt :
  List Nat -> Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> Int × Int
normalPolarAttempt [] _ _ _ _ _ _ _ = (fixedZero , fixedZero)
normalPolarAttempt (_ ∷ fuel) key0 key1 episode stepIndex site baseBlock block =
  let words = philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (word32 episode) (word32 stepIndex)
        (word32 site) (word32 (baseBlock + block))
      firstTry =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxFirstWord words))
          (philoxWord32CenteredFixed (philoxSecondWord words))
      secondTry =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxThirdWord words))
          (philoxWord32CenteredFixed (philoxFourthWord words))
  in if fst firstTry then snd firstTry
     else if fst secondTry then snd secondTry
     else normalPolarAttempt fuel key0 key1 episode stepIndex site
            baseBlock (suc block)

{-# COMPILE AGDA2HS normalPolarTry #-}
{-# COMPILE AGDA2HS normalPolarAttempt #-}

normalMarsagliaPolarPair :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int × Int
normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex =
  normalPolarAttempt (natTokens 32) key0 key1 episode stepIndex site
    (pairIndex * 32) 0

normalMarsagliaPolar :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
normalMarsagliaPolar key0 key1 episode stepIndex site sampleIndex =
  let pairIndex = word32Half sampleIndex
      useSecond = word32Odd sampleIndex
  in withPair
       (normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex)
       (λ first second -> if useSecond then second else first)

signedSqrtNormal : Int -> Int
signedSqrtNormal x =
  if x < fixedZero
  then fixedSub fixedZero (fixedSqrt (absAff x))
  else fixedSqrt (absAff x)

factorizedNoiseFactorsFrom :
  Int -> Int -> Nat -> Nat -> Nat -> List Nat -> List Int
factorizedNoiseFactorsFrom _ _ _ _ _ [] = []
factorizedNoiseFactorsFrom key0 key1 episode stepIndex site
  (sampleIndex ∷ []) =
  withPair
    (normalMarsagliaPolarPair key0 key1 episode stepIndex site
      (word32Half sampleIndex))
    (λ first second ->
      (if word32Odd sampleIndex
       then signedSqrtNormal second
       else signedSqrtNormal first) ∷ [])
factorizedNoiseFactorsFrom key0 key1 episode stepIndex site
  (sampleIndex ∷ nextIndex ∷ samples) =
  withPair
    (normalMarsagliaPolarPair key0 key1 episode stepIndex site
      (word32Half sampleIndex))
    (λ first second ->
      if word32Odd sampleIndex
      then
        signedSqrtNormal second ∷
          factorizedNoiseFactorsFrom key0 key1 episode stepIndex site
            (nextIndex ∷ samples)
      else if nextIndex == suc sampleIndex
      then
        signedSqrtNormal first ∷ signedSqrtNormal second ∷
          factorizedNoiseFactorsFrom key0 key1 episode stepIndex site samples
      else
        signedSqrtNormal first ∷
          factorizedNoiseFactorsFrom key0 key1 episode stepIndex site
            (nextIndex ∷ samples))

factorizedNoiseFactors :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> List Int
factorizedNoiseFactors key0 key1 episode stepIndex site index count =
  factorizedNoiseFactorsFrom key0 key1 episode stepIndex site
    (networkRangeFrom index count)

factorizedNoiseRow : Bool -> Int -> List Int -> List Int
factorizedNoiseRow _ _ [] = []
factorizedNoiseRow anti outputFactor (inputFactor ∷ inputs) =
  let raw = fixedMul inputFactor outputFactor
      value = if anti then fixedSub fixedZero raw else raw
  in value ∷ factorizedNoiseRow anti outputFactor inputs

factorizedNoiseRows : Bool -> List Int -> List Int -> List Int
factorizedNoiseRows _ [] _ = []
factorizedNoiseRows anti (outputFactor ∷ outputs) inputs =
  appendList (factorizedNoiseRow anti outputFactor inputs)
    (factorizedNoiseRows anti outputs inputs)

factorizedMatrixNoise :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool -> List Int
factorizedMatrixNoise key0 key1 episode stepIndex site inputDim outputDim anti =
  let inputFactors =
        factorizedNoiseFactors key0 key1 episode stepIndex site zero inputDim
      outputFactors =
        factorizedNoiseFactors key0 key1 episode stepIndex site
          inputDim outputDim
  in factorizedNoiseRows anti outputFactors inputFactors

modelNoiseLayers :
  Int -> Int -> Nat -> Nat -> Nat -> NetworkShape -> Bool ->
  List Nat -> List Int
modelNoiseLayers _ _ _ _ _ _ _ [] = []
modelNoiseLayers key0 key1 episode stepIndex site shape anti
  (layer ∷ layers) =
  appendList
    (factorizedMatrixNoise key0 key1 episode stepIndex
      (site + 2 + layer) (networkHiddenDim shape)
      (3 * networkHiddenDim shape) anti)
    (modelNoiseLayers key0 key1 episode stepIndex site shape anti layers)

modelNoiseVector :
  Int -> Int -> Nat -> Nat -> Nat -> NetworkShape -> Bool -> List Int
modelNoiseVector key0 key1 episode stepIndex site shape anti =
  appendList
    (factorizedMatrixNoise key0 key1 episode stepIndex site
      (networkObservationDim shape) (networkHiddenDim shape) anti)
    (appendList
      (factorizedMatrixNoise key0 key1 episode stepIndex (site + 1)
        (networkHiddenDim shape) (networkActionCount shape) anti)
      (modelNoiseLayers key0 key1 episode stepIndex site shape anti
        (networkRange (networkRecurrentLayers shape))))

{-# COMPILE AGDA2HS factorizedNoiseFactorsFrom #-}
{-# COMPILE AGDA2HS factorizedNoiseFactors #-}
{-# COMPILE AGDA2HS factorizedNoiseRow #-}
{-# COMPILE AGDA2HS factorizedNoiseRows #-}
{-# COMPILE AGDA2HS factorizedMatrixNoise #-}
{-# COMPILE AGDA2HS modelNoiseLayers #-}

data NoiseStream (@0 i : Size) : Set where
  NoiseNil : NoiseStream i
  NoiseCons : Int -> (⊤ → Thunk NoiseStream i) -> NoiseStream i

{-# COMPILE AGDA2HS NoiseStream #-}

mutual
  optimizerNoiseFromFourth :
    ∀ {@0 i : Size} ->
    Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> Nat ->
    Word -> NoiseStream i
  optimizerNoiseFromFourth key0 key1 episode stepIndex site anti
    block count word =
    split2 dupNat count (λ _ countTail ->
      if countTail < 1 then NoiseNil else λ {{countPositive}} →
        split2 dupBool anti (λ antiHead antiTail →
          let uniform = philoxWord32CenteredFixed word
              noise = if antiHead then fixedSub fixedZero uniform else uniform
          in NoiseCons noise
               (λ _ → λ where
                 .Thunk.force →
                   optimizerNoiseStreamFrom
                     key0 key1 episode stepIndex site antiTail
                     (suc block)
                     ((countTail - 1) {{falseEvidence countPositive}})
        )))
  
  optimizerNoiseFromThird :
    ∀ {@0 i : Size} ->
    Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> Nat ->
    Word -> Word -> NoiseStream i
  optimizerNoiseFromThird key0 key1 episode stepIndex site anti
    block count word2 word3 =
    split2 dupNat count (λ _ countTail ->
      if countTail < 1 then NoiseNil else λ {{countPositive}} →
        split2 dupBool anti (λ antiHead antiTail →
          let uniform = philoxWord32CenteredFixed word2
              noise = if antiHead then fixedSub fixedZero uniform else uniform
          in NoiseCons noise
               (λ _ → λ where
                 .Thunk.force →
                   optimizerNoiseFromFourth
                     key0 key1 episode stepIndex site antiTail block
                     ((countTail - 1) {{falseEvidence countPositive}})
                     word3
        )))
  
  optimizerNoiseFromSecond :
    ∀ {@0 i : Size} ->
    Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> Nat ->
    Word -> Word -> Word -> NoiseStream i
  optimizerNoiseFromSecond key0 key1 episode stepIndex site anti
    block count word1 word2 word3 =
    split2 dupNat count (λ _ countTail ->
      if countTail < 1 then NoiseNil else λ {{countPositive}} →
        split2 dupBool anti (λ antiHead antiTail →
          let uniform = philoxWord32CenteredFixed word1
              noise = if antiHead then fixedSub fixedZero uniform else uniform
          in NoiseCons noise
               (λ _ → λ where
                 .Thunk.force →
                   optimizerNoiseFromThird
                     key0 key1 episode stepIndex site antiTail block
                     ((countTail - 1) {{falseEvidence countPositive}})
                     word2 word3
        )))
  
  optimizerNoiseFromFirst :
    ∀ {@0 i : Size} ->
    Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> Nat ->
    Word -> Word -> Word -> Word -> NoiseStream i
  optimizerNoiseFromFirst key0 key1 episode stepIndex site anti
    block count word0 word1 word2 word3 =
    split2 dupNat count (λ _ countTail ->
      if countTail < 1 then NoiseNil else λ {{countPositive}} →
        split2 dupBool anti (λ antiHead antiTail →
          let uniform = philoxWord32CenteredFixed word0
              noise = if antiHead then fixedSub fixedZero uniform else uniform
          in NoiseCons noise
               (λ _ → λ where
                 .Thunk.force →
                   optimizerNoiseFromSecond
                     key0 key1 episode stepIndex site antiTail block
                     ((countTail - 1) {{falseEvidence countPositive}})
                     word1 word2 word3
        )))
  
  optimizerNoiseStreamFrom :
    ∀ {@0 i : Size} ->
    Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> Nat -> NoiseStream i
  optimizerNoiseStreamFrom key0 key1 episode stepIndex site anti block count =
    split2 dupNat count (λ countGuard countStream →
      if countGuard < 1 then NoiseNil else λ {{countPositive}} →
        split2 dupInt key0 (λ key0Core key0Tail →
        split2 dupInt key1 (λ key1Core key1Tail →
        split2 dupNat episode (λ episodeCore episodeTail →
        split2 dupNat stepIndex (λ stepCore stepTail →
        split2 dupNat site (λ siteCore siteTail →
        split2 dupNat block (λ blockCore blockTail →
          let words = philox4x32Core
                (intToWord32 key0Core) (intToWord32 key1Core)
                (word32 episodeCore) (word32 stepCore)
                (word32 siteCore) (word32 blockCore)
          in optimizerNoiseFromFirst
               key0Tail key1Tail episodeTail stepTail siteTail anti
               blockTail countStream
               (philoxFirstWord words)
               (philoxSecondWord words)
               (philoxThirdWord words)
               (philoxFourthWord words)
        )))))))
{-# COMPILE AGDA2HS optimizerNoiseFromFourth #-}
{-# COMPILE AGDA2HS optimizerNoiseFromThird #-}
{-# COMPILE AGDA2HS optimizerNoiseFromSecond #-}
{-# COMPILE AGDA2HS optimizerNoiseFromFirst #-}
{-# COMPILE AGDA2HS optimizerNoiseStreamFrom #-}

optimizerNoiseStream :
  ∀ {@0 i : Size} ->
  Int -> Int -> Nat -> Nat -> Nat -> Bool -> Nat -> NoiseStream i
optimizerNoiseStream key0 key1 episode stepIndex site anti count =
  optimizerNoiseStreamFrom key0 key1 episode stepIndex site anti zero count
{-# COMPILE AGDA2HS optimizerNoiseStream #-}

-- Algebraic decoupled-L2 fusion:
--   θ - η·sign - η·λ·θ = (1 - η·λ)·θ - η·sign.
-- Compute the shared retention coefficient once; each coordinate then
-- performs only the retention multiply and displacement subtraction.
mutual
  stoSignUpdateStream :
    Int -> Integer -> Integer ->
    List ParamState -> List Int -> NoiseStream ∞ -> List ParamState
  stoSignUpdateStream _ _ _ [] _ _ = []
  stoSignUpdateStream beta2 l2Retention l2StepNumerator
    (p ∷ ps) gradients noiseStream =
    stoSignUpdateAfterParam
      beta2 l2Retention l2StepNumerator p ps gradients noiseStream

  stoSignUpdateAfterParam :
    Int -> Integer -> Integer ->
    ParamState -> List ParamState -> List Int ->
    NoiseStream ∞ -> List ParamState
  stoSignUpdateAfterParam _ _ _ _ _ [] _ = []
  stoSignUpdateAfterParam beta2 l2Retention l2StepNumerator p ps
    (gradient ∷ gradients) noiseStream =
    stoSignUpdateAfterGradient
      beta2 l2Retention l2StepNumerator p ps gradient gradients noiseStream

  stoSignUpdateAfterGradient :
    Int -> Integer -> Integer ->
    ParamState -> List ParamState -> Int -> List Int ->
    NoiseStream ∞ -> List ParamState
  stoSignUpdateAfterGradient _ _ _ _ _ _ _ NoiseNil = []
  stoSignUpdateAfterGradient beta2 l2Retention l2StepNumerator p ps
    gradient gradients (NoiseCons noise tail) =
    withParam p (λ weight trace oldEnvelope →
      let envelope = maxFixed (fixedMul beta2 oldEnvelope) (absAff gradient)
          direction = fixedAdd gradient (fixedMul envelope noise)
          nextWeight =
            fixedL2WeightUpdateWithStep l2Retention l2StepNumerator direction weight
      in MkParam nextWeight trace envelope ∷
         stoSignUpdateStream beta2 l2Retention l2StepNumerator
           ps gradients (force (tail tt)))

uniformForPolicy :
  Int -> Int -> Nat -> Nat -> Nat -> Bool -> Int
uniformForPolicy key0 key1 episode stepIndex site anti =
  let raw = philoxFirstUnit key0 key1 episode stepIndex (site + 99) 0
  in if anti then fixedSub fixedOne raw else raw

{-# COMPILE AGDA2HS normalMarsagliaPolarPair #-}
{-# COMPILE AGDA2HS normalMarsagliaPolar #-}
{-# COMPILE AGDA2HS signedSqrtNormal #-}
{-# COMPILE AGDA2HS modelNoiseVector #-}

{-# COMPILE AGDA2HS stoSignUpdateStream #-}
{-# COMPILE AGDA2HS stoSignUpdateAfterParam #-}
{-# COMPILE AGDA2HS stoSignUpdateAfterGradient #-}
{-# COMPILE AGDA2HS uniformForPolicy #-}



data CotIndex : Set where
  CotIndexZero : CotIndex
  CotIndexSuc : CotIndex -> CotIndex

{-# COMPILE AGDA2HS CotIndex #-}

cotIndexOfNat : Nat -> CotIndex
cotIndexOfNat n =
  foldl' (λ index _ -> CotIndexSuc index) CotIndexZero (enumFromTo 1 n)

{-# COMPILE AGDA2HS cotIndexOfNat #-}

data CotExpr : Set where
  CotConst : Int -> CotExpr
  CotVar : CotIndex -> Int -> CotExpr
  CotAdd : CotExpr -> CotExpr -> CotExpr
  CotNeg : CotExpr -> CotExpr
  CotMul : CotExpr -> CotExpr -> CotExpr
  CotSigmoid : CotExpr -> CotExpr
  CotPufferCandidate : CotExpr -> CotExpr

{-# COMPILE AGDA2HS CotExpr #-}

data CotTape : Set where
  TapeConst : CotTape
  TapeVar : CotIndex -> CotTape
  TapeAdd : CotTape -> CotTape -> CotTape
  TapeNeg : CotTape -> CotTape
  TapeMul : CotTape -> CotTape -> Int -> Int -> CotTape
  TapeSigmoid : CotTape -> Int -> CotTape
  TapePufferCandidate : CotTape -> Int -> CotTape

{-# COMPILE AGDA2HS CotTape #-}

data CotFuel : Set where
  CotFuelZero : CotFuel
  CotFuelSuc : CotFuel -> CotFuel

{-# COMPILE AGDA2HS CotFuel #-}

cotFuelAdd : CotFuel -> CotFuel -> CotFuel
cotFuelAdd CotFuelZero b = b
cotFuelAdd (CotFuelSuc a) b = CotFuelSuc (cotFuelAdd a b)

{-# COMPILE AGDA2HS cotFuelAdd #-}

data CotTapeResult : Set where
  MkCotTapeResult : CotTape -> CotFuel -> Int -> CotTapeResult

{-# COMPILE AGDA2HS CotTapeResult #-}

withCotTapeResult :
  ∀ {a : Set} -> CotTapeResult -> (CotTape -> CotFuel -> Int -> a) -> a
withCotTapeResult (MkCotTapeResult tape fuel value) k = k tape fuel value

{-# COMPILE AGDA2HS withCotTapeResult #-}

cotTape : CotExpr -> CotTapeResult
cotTape (CotConst value) =
  MkCotTapeResult TapeConst (CotFuelSuc CotFuelZero) value
cotTape (CotVar index value) =
  MkCotTapeResult (TapeVar index) (CotFuelSuc CotFuelZero) value
cotTape (CotAdd left right) =
  withCotTapeResult (cotTape left) (λ l lf lv ->
    withCotTapeResult (cotTape right) (λ r rf rv ->
      MkCotTapeResult (TapeAdd l r) (CotFuelSuc (cotFuelAdd lf rf)) (fixedAdd lv rv)))
cotTape (CotNeg expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    MkCotTapeResult (TapeNeg tape) (CotFuelSuc fuel) (fixedSub fixedZero value))
cotTape (CotMul left right) =
  withCotTapeResult (cotTape left) (λ l lf lv ->
    withCotTapeResult (cotTape right) (λ r rf rv ->
      MkCotTapeResult (TapeMul l r lv rv)
        (CotFuelSuc (cotFuelAdd lf rf)) (fixedMul lv rv)))
cotTape (CotSigmoid expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    withPair (sigmoidJet value) (λ probability slope ->
      MkCotTapeResult (TapeSigmoid tape slope)
        (CotFuelSuc fuel) probability))
cotTape (CotPufferCandidate expr) =
  withCotTapeResult (cotTape expr) (λ tape fuel value ->
    withPair (pufferCandidateJet value) (λ candidate slope ->
      MkCotTapeResult (TapePufferCandidate tape slope)
        (CotFuelSuc fuel) candidate))

{-# COMPILE AGDA2HS cotTape #-}

cotZeros : List Int -> List Int
cotZeros [] = []
cotZeros (_ ∷ xs) = fixedZero ∷ cotZeros xs

{-# COMPILE AGDA2HS cotZeros #-}

cotangentAccumulate : CotIndex -> Int -> List Int -> List Int
cotangentAccumulate _ _ [] = []
cotangentAccumulate CotIndexZero dy (x ∷ xs) = fixedAdd x dy ∷ xs
cotangentAccumulate (CotIndexSuc index) dy (x ∷ xs) =
  x ∷ cotangentAccumulate index dy xs

{-# COMPILE AGDA2HS cotangentAccumulate #-}

-- Cotangent scalar arena: each Int is inserted once and addressed by Nat.
-- Add fan-out shares the arena index; multiplication inserts two distinct
-- cotangents, then sends only their Nat handles to downstream work items.
cotangentWorklist :
  CotFuel -> List Int -> List Int ->
  List (CotTape × Nat) -> List Int
cotangentWorklist CotFuelZero acc _ _ = acc
cotangentWorklist (CotFuelSuc _) acc _ [] = acc
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeConst , _) ∷ work) =
    cotangentWorklist fuel acc arena work
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeVar index , ref) ∷ work) =
    cotangentWorklist fuel
      (cotangentAccumulate index (listAtFixed ref fixedZero arena) acc)
      arena work
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeAdd left right , ref) ∷ work) =
    split2 dupNat ref (λ leftRef rightRef ->
      cotangentWorklist fuel acc arena
        ((left , leftRef) ∷ (right , rightRef) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeNeg child , ref) ∷ work) =
    let value = fixedSub fixedZero (listAtFixed ref fixedZero arena)
        nextRef = listLengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeMul left right lv rv , ref) ∷ work) =
    withPair
      (mulCotangentPair (listAtFixed ref fixedZero arena) lv rv)
      (λ leftCot rightCot ->
        let leftRef = listLengthNat arena
            rightRef = suc leftRef
            nextArena = appendList arena (leftCot ∷ rightCot ∷ [])
        in cotangentWorklist fuel acc nextArena
             ((left , leftRef) ∷ (right , rightRef) ∷ work))
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapeSigmoid child slope , ref) ∷ work) =
    let value = fixedMul (listAtFixed ref fixedZero arena) slope
        nextRef = listLengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)
cotangentWorklist (CotFuelSuc fuel) acc arena
  ((TapePufferCandidate child slope , ref) ∷ work) =
    let value = fixedMul (listAtFixed ref fixedZero arena) slope
        nextRef = listLengthNat arena
    in cotangentWorklist fuel acc (appendList arena (value ∷ []))
         ((child , nextRef) ∷ work)

{-# COMPILE AGDA2HS cotangentWorklist #-}

iterativeCotangents : CotExpr -> List Int -> Int -> List Int
iterativeCotangents expression zeroShape seed =
  withCotTapeResult (cotTape expression) (λ tape fuel _ ->
    cotangentWorklist fuel (cotZeros zeroShape) (seed ∷ [])
      ((tape , zero) ∷ []))

{-# COMPILE AGDA2HS iterativeCotangents #-}



paramWeights : List ParamState -> List Int
paramWeights [] = []
paramWeights (mu ∷ sigma ∷ rest) =
  withParam mu (λ wMu _ _ ->
    withParam sigma (λ wSigma _ _ -> wMu ∷ wSigma ∷ paramWeights rest))
paramWeights _ = []

{-# COMPILE AGDA2HS paramWeights #-}

cotIndexAtParam : Nat -> CotIndex
cotIndexAtParam n = cotIndexOfNat n

{-# COMPILE AGDA2HS cotIndexAtParam #-}

cotParamValue : Nat -> List ParamState -> Int
cotParamValue index params =
  listAtFixed index fixedZero (paramWeights params)

{-# COMPILE AGDA2HS cotParamValue #-}

cotNoisyWeight : Nat -> Int -> List ParamState -> CotExpr
cotNoisyWeight index noise params =
  let muIndex = index * 2
      sigmaIndex = muIndex + 1
      muValue = cotParamValue muIndex params
      sigmaValue = cotParamValue sigmaIndex params
  in CotAdd
       (CotVar (cotIndexAtParam muIndex) muValue)
       (CotMul (CotVar (cotIndexAtParam sigmaIndex) sigmaValue)
         (CotConst noise))

{-# COMPILE AGDA2HS cotNoisyWeight #-}

cotFrameNoise : Nat -> List Int -> Int
cotFrameNoise index noise = listAtFixed index fixedZero noise

{-# COMPILE AGDA2HS cotFrameNoise #-}

mapCotConst : List Int -> List CotExpr
mapCotConst [] = []
mapCotConst (value ∷ values) =
  CotConst value ∷ mapCotConst values

cotLinearRowFrom :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> Nat ->
  List CotExpr -> CotExpr -> CotExpr
cotLinearRowFrom _ _ _ _ _ _ [] total = total
cotLinearRowFrom params noise offset inputWidth outputRow inputIndex
  (value ∷ values) total =
  let weightIndex = offset + outputRow * inputWidth + inputIndex
      weight = cotNoisyWeight weightIndex
        (cotFrameNoise weightIndex noise) params
      nextTotal = CotAdd total (CotMul weight value)
  in cotLinearRowFrom params noise offset inputWidth outputRow
       (suc inputIndex) values nextTotal

cotLinearRow :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List CotExpr -> CotExpr
cotLinearRow params noise offset inputWidth outputRow input =
  cotLinearRowFrom params noise offset inputWidth outputRow zero input
    (CotConst fixedZero)

cotLinearVectorFrom :
  List ParamState -> List Int -> Nat -> Nat ->
  List Nat -> List CotExpr -> List CotExpr
cotLinearVectorFrom _ _ _ _ [] _ = []
cotLinearVectorFrom params noise offset inputWidth (row ∷ rows) input =
  cotLinearRow params noise offset inputWidth row input ∷
  cotLinearVectorFrom params noise offset inputWidth rows input

cotLinearVector :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List CotExpr -> List CotExpr
cotLinearVector params noise offset inputWidth outputWidth input =
  cotLinearVectorFrom params noise offset inputWidth
    (networkRange outputWidth) input

cotEncoderExpr :
  List ParamState -> NetworkShape -> MinGruFrame -> List CotExpr
cotEncoderExpr params shape frame =
  withMinGruFrame frame (λ observation noise ->
    cotLinearVector params noise zero (networkObservationDim shape)
      (networkHiddenDim shape) (mapCotConst observation))

cotMinGruLayerUnits :
  List ParamState -> List Int -> Nat -> Nat ->
  List Nat -> List CotExpr -> List CotExpr -> List CotExpr ->
  List CotExpr × List CotExpr
cotMinGruLayerUnits _ _ _ _ [] _ _ _ = ([] , [])
cotMinGruLayerUnits _ _ _ _ (_ ∷ _) [] _ _ = ([] , [])
cotMinGruLayerUnits params noise offset hiddenWidth
  (unit ∷ units) (previous ∷ previousStates)
  (inputUnit ∷ inputUnits) inputVector =
  let candidate =
        CotPufferCandidate
          (cotLinearRow params noise offset hiddenWidth unit inputVector)
      gate =
        CotSigmoid
          (cotLinearRow params noise offset hiddenWidth
            (hiddenWidth + unit) inputVector)
      highway =
        CotSigmoid
          (cotLinearRow params noise offset hiddenWidth
            (2 * hiddenWidth + unit) inputVector)
      nextState =
        CotAdd previous
          (CotMul gate (CotAdd candidate (CotNeg previous)))
      output =
        CotAdd
          (CotMul highway nextState)
          (CotMul
            (CotAdd (CotConst fixedOne) (CotNeg highway))
            inputUnit)
  in withPair
       (cotMinGruLayerUnits params noise offset hiddenWidth units
         previousStates inputUnits inputVector)
       (λ nextStates outputs ->
         (nextState ∷ nextStates , output ∷ outputs))
cotMinGruLayerUnits _ _ _ _ _ _ _ _ = ([] , [])

cotMinGruLayerStep :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List CotExpr -> List CotExpr -> List CotExpr × List CotExpr
cotMinGruLayerStep params shape noise layer previousState input =
  cotMinGruLayerUnits params noise
    (networkRecurrentOffset shape layer)
    (networkHiddenDim shape)
    (networkRange (networkHiddenDim shape))
    previousState input input

cotMinGruLayers :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List (List CotExpr) -> List CotExpr ->
  List (List CotExpr) × List CotExpr
cotMinGruLayers _ _ _ _ [] input = ([] , input)
cotMinGruLayers params shape noise layer
  (previousState ∷ previousStates) input =
  withPair
    (cotMinGruLayerStep params shape noise layer previousState input)
    (λ nextState output ->
      withPair
        (cotMinGruLayers params shape noise (suc layer)
          previousStates output)
        (λ nextStates finalOutput ->
          (nextState ∷ nextStates , finalOutput)))

cotMinGruSequenceStep :
  List ParamState -> NetworkShape ->
  List (List CotExpr) -> MinGruFrame ->
  List (List CotExpr) × List CotExpr
cotMinGruSequenceStep params shape previousStates frame =
  withMinGruFrame frame (λ _ noise ->
    cotMinGruLayers params shape noise zero previousStates
      (cotEncoderExpr params shape frame))

cotZerosExpr : Nat -> List CotExpr
cotZerosExpr count = networkReplicate count (CotConst fixedZero)

minGruInitialStates : NetworkShape -> List (List CotExpr)
minGruInitialStates shape =
  networkReplicate (networkRecurrentLayers shape)
    (cotZerosExpr (networkHiddenDim shape))

minGruSequenceFrom :
  List ParamState -> NetworkShape -> List (List CotExpr) ->
  List MinGruFrame -> List (List CotExpr) × List CotExpr
minGruSequenceFrom _ _ states [] = (states , [])
minGruSequenceFrom params shape states (frame ∷ []) =
  cotMinGruSequenceStep params shape states frame
minGruSequenceFrom params shape states (frame ∷ (nextFrame ∷ frames)) =
  withPair (cotMinGruSequenceStep params shape states frame)
    (λ nextStates _ ->
      minGruSequenceFrom params shape nextStates (nextFrame ∷ frames))

minGruSequenceStateExpr :
  List ParamState -> NetworkShape -> List MinGruFrame ->
  List (List CotExpr)
minGruSequenceStateExpr params shape frames =
  withPair
    (minGruSequenceFrom params shape (minGruInitialStates shape) frames)
    (λ states _ -> states)

splitLastMinGruFrame :
  List MinGruFrame -> List MinGruFrame × MinGruFrame
splitLastMinGruFrame [] = ([] , MkMinGruFrame [] [])
splitLastMinGruFrame (frame ∷ []) = ([] , frame)
splitLastMinGruFrame (frame ∷ frames) =
  withPair (splitLastMinGruFrame frames) (λ prefix last ->
    (frame ∷ prefix , last))

minGruSequenceOutputExpr :
  List ParamState -> NetworkShape -> List MinGruFrame -> List CotExpr
minGruSequenceOutputExpr params shape frames =
  withPair
    (minGruSequenceFrom params shape (minGruInitialStates shape) frames)
    (λ _ output -> output)

minGruSequenceQExpr :
  List ParamState -> NetworkShape -> List MinGruFrame -> Nat -> CotExpr
minGruSequenceQExpr params shape frames action =
  withPair (splitLastMinGruFrame frames) (λ _ last ->
    withMinGruFrame last (λ _ noise ->
      cotLinearRow params noise (networkDecoderOffset shape)
        (networkHiddenDim shape) action
        (minGruSequenceOutputExpr params shape frames)))

evalCotExpr : CotExpr -> Int
evalCotExpr expression =
  withCotTapeResult (cotTape expression) (λ _ _ value -> value)

{-# COMPILE AGDA2HS mapCotConst #-}
{-# COMPILE AGDA2HS cotLinearRowFrom #-}
{-# COMPILE AGDA2HS cotLinearRow #-}
{-# COMPILE AGDA2HS cotLinearVectorFrom #-}
{-# COMPILE AGDA2HS cotLinearVector #-}
{-# COMPILE AGDA2HS cotEncoderExpr #-}
{-# COMPILE AGDA2HS cotMinGruLayerUnits #-}
{-# COMPILE AGDA2HS cotMinGruLayerStep #-}
{-# COMPILE AGDA2HS cotMinGruLayers #-}
{-# COMPILE AGDA2HS cotMinGruSequenceStep #-}
{-# COMPILE AGDA2HS cotZerosExpr #-}
{-# COMPILE AGDA2HS minGruInitialStates #-}
{-# COMPILE AGDA2HS minGruSequenceFrom #-}
{-# COMPILE AGDA2HS minGruSequenceStateExpr #-}
{-# COMPILE AGDA2HS splitLastMinGruFrame #-}
{-# COMPILE AGDA2HS minGruSequenceOutputExpr #-}
{-# COMPILE AGDA2HS minGruSequenceQExpr #-}
{-# COMPILE AGDA2HS evalCotExpr #-}

minGruSequenceQValue :
  List ParamState -> NetworkShape -> List MinGruFrame -> Nat -> Int
minGruSequenceQValue params shape frames action =
  evalCotExpr (minGruSequenceQExpr params shape frames action)

minGruSequenceQValues :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Nat ->
  List Int
minGruSequenceQValues _ _ _ [] = []
minGruSequenceQValues params shape frames (action ∷ actions) =
  minGruSequenceQValue params shape frames action ∷
  minGruSequenceQValues params shape frames actions

minGruSequenceCotangents :
  List ParamState -> NetworkShape -> List MinGruFrame -> Nat -> List Int
minGruSequenceCotangents params shape frames action =
  iterativeCotangents
    (minGruSequenceQExpr params shape frames action)
    (listZerosFixed (listLengthNat params))
    fixedOne

{-# COMPILE AGDA2HS minGruSequenceQValue #-}
{-# COMPILE AGDA2HS minGruSequenceQValues #-}
{-# COMPILE AGDA2HS minGruSequenceCotangents #-}

data SparseAction : Set where
  MkSparseAction : Nat -> Int -> Int -> SparseAction

{-# COMPILE AGDA2HS SparseAction #-}

withSparseAction :
  ∀ {a : Set} -> SparseAction -> (Nat -> Int -> Int -> a) -> a
withSparseAction (MkSparseAction action score probability) k =
  k action score probability

{-# COMPILE AGDA2HS withSparseAction #-}

sortInsertDesc : Int -> List Int -> List Int
sortInsertDesc value [] = value ∷ []
sortInsertDesc value (x ∷ xs) =
  if x < value then value ∷ x ∷ xs else x ∷ sortInsertDesc value xs

sortDescFixed : List Int -> List Int
sortDescFixed [] = []
sortDescFixed (x ∷ xs) = sortInsertDesc x (sortDescFixed xs)

sparseThresholdDesc : Int -> Nat -> List Int -> Int
sparseThresholdDesc total support [] =
  if natLeBool 1 support then
    fixedDiv (fixedSub total fixedOne) (natToFixed support)
  else fixedZero
sparseThresholdDesc total support (x ∷ xs) =
  let candidate =
        fixedDiv (fixedSub (fixedAdd total x) fixedOne) (natToFixed (suc support))
  in if x > candidate
       then sparseThresholdDesc (fixedAdd total x) (suc support) xs
       else if natLeBool 1 support then
              fixedDiv (fixedSub total fixedOne) (natToFixed support)
            else fixedZero

{-# COMPILE AGDA2HS sparseThresholdDesc #-}

sparseRawProbs : Int -> List Int -> List Int
sparseRawProbs _ [] = []
sparseRawProbs tau (q ∷ qs) =
  maxFixed fixedZero (fixedSub q tau) ∷ sparseRawProbs tau qs

{-# COMPILE AGDA2HS sparseRawProbs #-}

scaleSparseProbs : Int -> List Int -> List Int
scaleSparseProbs _ [] = []
scaleSparseProbs total (p ∷ ps) =
  fixedDiv p total ∷ scaleSparseProbs total ps

{-# COMPILE AGDA2HS scaleSparseProbs #-}

addSparseResidual : Int -> List Int -> List Int
addSparseResidual _ [] = []
addSparseResidual residual (p ∷ ps) =
  if p > fixedZero then fixedAdd p residual ∷ ps
  else p ∷ addSparseResidual residual ps

{-# COMPILE AGDA2HS addSparseResidual #-}

normalizeSparseProbs : List Int -> List Int
normalizeSparseProbs [] = []
normalizeSparseProbs (first ∷ rest) =
  let raw = first ∷ rest
      total = fixedAdd first (listSumFixed rest)
  in if total <= fixedZero then fixedOne ∷ listZerosFixed (listLengthNat rest)
     else
       let scaled = scaleSparseProbs total raw
           residual = fixedSub fixedOne (listSumFixed scaled)
       in addSparseResidual residual scaled

{-# COMPILE AGDA2HS normalizeSparseProbs #-}

sparsemaxProbsAff : List Int -> List Int
sparsemaxProbsAff [] = []
sparsemaxProbsAff scores =
  let sorted = sortDescFixed scores
      threshold = sparseThresholdDesc fixedZero 0 sorted
  in normalizeSparseProbs (sparseRawProbs threshold scores)

{-# COMPILE AGDA2HS sortInsertDesc #-}
{-# COMPILE AGDA2HS sortDescFixed #-}
{-# COMPILE AGDA2HS sparsemaxProbsAff #-}

sampleSparseGo :
  List Int -> List Int -> Nat -> Int -> Int ->
  Int -> Int -> SparseAction
sampleSparseGo [] [] action _ _ lastScore lastProb =
  MkSparseAction action lastScore lastProb
sampleSparseGo (score ∷ scores) (prob ∷ probs)
  action uniform cumulative lastScore lastProb =
  let nextCumulative = fixedAdd cumulative prob
  in if uniform < nextCumulative then MkSparseAction action score prob
     else sampleSparseGo scores probs (action + 1)
            uniform nextCumulative score prob
sampleSparseGo _ _ action _ _ lastScore lastProb =
  MkSparseAction action lastScore lastProb

{-# COMPILE AGDA2HS sampleSparseGo #-}

sampleSparsemaxAff :
  Int -> List Int -> List Int -> SparseAction
sampleSparsemaxAff uniform scores probabilities =
  sampleSparseGo scores probabilities 0 uniform fixedZero fixedZero fixedZero

{-# COMPILE AGDA2HS sampleSparsemaxAff #-}

scaleSparseScores : Int -> List Int -> List Int
scaleSparseScores _ [] = []
scaleSparseScores tau (q ∷ qs) =
  fixedDiv q tau ∷ scaleSparseScores tau qs

{-# COMPILE AGDA2HS scaleSparseScores #-}

sparseExpectedActionValue : List Int -> List Int -> Int
sparseExpectedActionValue [] _ = fixedZero
sparseExpectedActionValue _ [] = fixedZero
sparseExpectedActionValue (q ∷ qs) (probability ∷ probabilities) =
  fixedAdd (fixedMul q probability) (sparseExpectedActionValue qs probabilities)

{-# COMPILE AGDA2HS sparseExpectedActionValue #-}

initialParamStates : List Int -> List Int -> List ParamState
initialParamStates [] [] = []
initialParamStates (mean ∷ means) (sigma ∷ sigmas) =
  MkParam mean fixedZero fixedZero ∷ MkParam sigma fixedZero fixedZero ∷
  initialParamStates means sigmas
initialParamStates _ _ = []




{-# COMPILE AGDA2HS initialParamStates #-}

-- A single pass computes exact quotient and remainder by twenty.
divMod20 : Nat -> Nat × Nat
divMod20 n = foldl advance (zero , zero) (natTokens n)
  where
    advance : Nat × Nat -> Nat -> Nat × Nat
    advance (quotient , remainder) _ =
      if remainder == 19
        then (quotient + 1 , zero)
        else (quotient , remainder + 1)

{-# COMPILE AGDA2HS divMod20 #-}

data SparseMask : Set where
  SparseMaskNil : SparseMask
  SparseMaskDrop : SparseMask -> SparseMask
  SparseMaskKeep : SparseMask -> SparseMask

{-# COMPILE AGDA2HS SparseMask #-}

sparseMaskBits : SparseMask -> List Bool
sparseMaskBits SparseMaskNil = []
sparseMaskBits (SparseMaskDrop mask) = False ∷ sparseMaskBits mask
sparseMaskBits (SparseMaskKeep mask) = True ∷ sparseMaskBits mask

{-# COMPILE AGDA2HS sparseMaskBits #-}

sparseMaskSlots : SparseMask -> Nat
sparseMaskSlots SparseMaskNil = zero
sparseMaskSlots (SparseMaskDrop mask) = suc (sparseMaskSlots mask)
sparseMaskSlots (SparseMaskKeep mask) = suc (sparseMaskSlots mask)

{-# COMPILE AGDA2HS sparseMaskSlots #-}

sparseMaskRetained : SparseMask -> Nat
sparseMaskRetained SparseMaskNil = zero
sparseMaskRetained (SparseMaskDrop mask) = sparseMaskRetained mask
sparseMaskRetained (SparseMaskKeep mask) = suc (sparseMaskRetained mask)

{-# COMPILE AGDA2HS sparseMaskRetained #-}

@0 sparseMaskBitCount : List Bool -> Nat
sparseMaskBitCount [] = zero
sparseMaskBitCount (False ∷ bits) = sparseMaskBitCount bits
sparseMaskBitCount (True ∷ bits) = suc (sparseMaskBitCount bits)

@0 sparseMaskLength :
  (mask : SparseMask) ->
  listLengthNat (sparseMaskBits mask) ≡ sparseMaskSlots mask
sparseMaskLength SparseMaskNil = refl
sparseMaskLength (SparseMaskDrop mask)
  rewrite sparseMaskLength mask = refl
sparseMaskLength (SparseMaskKeep mask)
  rewrite sparseMaskLength mask = refl

@0 sparseMaskCardinality :
  (mask : SparseMask) ->
  sparseMaskBitCount (sparseMaskBits mask) ≡ sparseMaskRetained mask
sparseMaskCardinality SparseMaskNil = refl
sparseMaskCardinality (SparseMaskDrop mask) = sparseMaskCardinality mask
sparseMaskCardinality (SparseMaskKeep mask)
  rewrite sparseMaskCardinality mask = refl

data SparseMaskResult : Set where
  SparseMaskReady : SparseMask -> SparseMaskResult
  SparseMaskUnavailable : SparseMaskResult

{-# COMPILE AGDA2HS SparseMaskResult #-}

sparseMaskDropResult : SparseMaskResult -> SparseMaskResult
sparseMaskDropResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskDrop mask)
sparseMaskDropResult SparseMaskUnavailable = SparseMaskUnavailable

sparseMaskKeepResult : SparseMaskResult -> SparseMaskResult
sparseMaskKeepResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskKeep mask)
sparseMaskKeepResult SparseMaskUnavailable = SparseMaskUnavailable

{-# COMPILE AGDA2HS sparseMaskDropResult #-}
{-# COMPILE AGDA2HS sparseMaskKeepResult #-}

sparseMaskKeepNext : Int -> Nat -> Nat -> Nat -> Nat -> Bool
sparseMaskKeepNext seed layer index slots selected =
  let randomUnit =
        philoxFirstUnit seed (seed + 2654435769) layer zero zero index
      threshold =
        fixedDiv (natToFixed selected) (natToFixed slots)
  in randomUnit < threshold

{-# COMPILE AGDA2HS sparseMaskKeepNext #-}

sparseMaskBuild :
  ∀ {a : Set} ->
  Int -> Nat -> Nat -> (slots : List a) -> (selected : List Nat) ->
  SparseMaskResult
sparseMaskBuild seed layer index [] [] =
  SparseMaskReady SparseMaskNil
sparseMaskBuild _ _ _ [] (_ ∷ _) =
  SparseMaskUnavailable
sparseMaskBuild seed layer index (_ ∷ slots) [] =
  sparseMaskDropResult
    (sparseMaskBuild seed layer (index + 1) slots [])
sparseMaskBuild seed layer index (_ ∷ slots) (_ ∷ selected) =
  if sparseMaskKeepNext seed layer index
       (suc (listLengthNat slots)) (suc (listLengthNat selected))
  then
    sparseMaskKeepResult
      (sparseMaskBuild seed layer (index + 1) slots selected)
  else
    sparseMaskDropResult
      (sparseMaskBuild seed layer (index + 1) slots (zero ∷ selected))

{-# COMPILE AGDA2HS sparseMaskBuild #-}

networkMaskBudgetsFrom : List Nat -> List (Nat × Nat)
networkMaskBudgetsFrom [] = []
networkMaskBudgetsFrom (slots ∷ rest) =
  let floorRetained = fst (divMod20 slots)
      retained = networkMaxNat 1 floorRetained
  in (slots , retained) ∷ networkMaskBudgetsFrom rest

networkMaskBudgets : NetworkShape -> List (Nat × Nat)
networkMaskBudgets shape = networkMaskBudgetsFrom (networkMaskSlots shape)

networkBudgetRetainedCount : List (Nat × Nat) -> Nat
networkBudgetRetainedCount [] = zero
networkBudgetRetainedCount ((_ , retained) ∷ rest) =
  retained + networkBudgetRetainedCount rest

data SparseNetworkMask : Set where
  MkSparseNetworkMask : List SparseMask -> SparseNetworkMask

{-# COMPILE AGDA2HS SparseNetworkMask #-}

data SparseNetworkMaskResult : Set where
  SparseNetworkMaskReady : SparseNetworkMask -> SparseNetworkMaskResult
  SparseNetworkMaskUnavailable : SparseNetworkMaskResult

{-# COMPILE AGDA2HS SparseNetworkMaskResult #-}

sparseNetworkMaskContinue :
  SparseMaskResult -> SparseNetworkMaskResult -> SparseNetworkMaskResult
sparseNetworkMaskContinue (SparseMaskReady mask)
  (SparseNetworkMaskReady (MkSparseNetworkMask masks)) =
  SparseNetworkMaskReady (MkSparseNetworkMask (mask ∷ masks))
sparseNetworkMaskContinue _ _ = SparseNetworkMaskUnavailable

sparseNetworkMaskBuildFrom :
  Int -> Nat -> List (Nat × Nat) -> SparseNetworkMaskResult
sparseNetworkMaskBuildFrom _ _ [] =
  SparseNetworkMaskReady (MkSparseNetworkMask [])
sparseNetworkMaskBuildFrom seed layer ((slots , retained) ∷ groups) =
  sparseNetworkMaskContinue
    (sparseMaskBuild seed layer zero
      (networkRange slots) (networkRange retained))
    (sparseNetworkMaskBuildFrom seed (suc layer) groups)

sparseNetworkMaskBuild : Int -> NetworkShape -> SparseNetworkMaskResult
sparseNetworkMaskBuild seed shape =
  sparseNetworkMaskBuildFrom seed zero (networkMaskBudgets shape)

appendMaskBits : List Bool -> List Bool -> List Bool
appendMaskBits [] right = right
appendMaskBits (bit ∷ left) right =
  bit ∷ appendMaskBits left right

sparseNetworkMaskBits : SparseNetworkMask -> List Bool
sparseNetworkMaskBits (MkSparseNetworkMask []) = []
sparseNetworkMaskBits (MkSparseNetworkMask (mask ∷ masks)) =
  appendMaskBits (sparseMaskBits mask)
    (sparseNetworkMaskBits (MkSparseNetworkMask masks))

sparseNetworkSlotsFrom : List SparseMask -> Nat
sparseNetworkSlotsFrom [] = zero
sparseNetworkSlotsFrom (mask ∷ masks) =
  sparseMaskSlots mask + sparseNetworkSlotsFrom masks

sparseNetworkSlots : SparseNetworkMask -> Nat
sparseNetworkSlots (MkSparseNetworkMask masks) =
  sparseNetworkSlotsFrom masks

sparseNetworkRetainedFrom : List SparseMask -> Nat
sparseNetworkRetainedFrom [] = zero
sparseNetworkRetainedFrom (mask ∷ masks) =
  sparseMaskRetained mask + sparseNetworkRetainedFrom masks

sparseNetworkRetainedCount : SparseNetworkMask -> Nat
sparseNetworkRetainedCount (MkSparseNetworkMask masks) =
  sparseNetworkRetainedFrom masks

sparseNetworkWeightBits : SparseNetworkMask -> List Bool
sparseNetworkWeightBits = sparseNetworkMaskBits

sparseNetworkParameterBits : SparseNetworkMask -> List Bool
sparseNetworkParameterBits = sparseNetworkMaskBits

sparseNetworkSigmaParameterBits : SparseNetworkMask -> List Bool
sparseNetworkSigmaParameterBits = sparseNetworkMaskBits

{-# COMPILE AGDA2HS networkMaskBudgetsFrom #-}
{-# COMPILE AGDA2HS networkMaskBudgets #-}
{-# COMPILE AGDA2HS networkBudgetRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkMaskContinue #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuildFrom #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuild #-}
{-# COMPILE AGDA2HS appendMaskBits #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBits #-}
{-# COMPILE AGDA2HS sparseNetworkSlotsFrom #-}
{-# COMPILE AGDA2HS sparseNetworkSlots #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedFrom #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkWeightBits #-}
{-# COMPILE AGDA2HS sparseNetworkParameterBits #-}
{-# COMPILE AGDA2HS sparseNetworkSigmaParameterBits #-}

applySparseMask : List Bool -> List Int -> List Int
applySparseMask [] [] = []
applySparseMask (True ∷ masks) (weight ∷ weights) =
  weight ∷ applySparseMask masks weights
applySparseMask (False ∷ masks) (_ ∷ weights) =
  fixedZero ∷ applySparseMask masks weights
applySparseMask _ _ = []

{-# COMPILE AGDA2HS applySparseMask #-}

-- LeCun-uniform initialization is evaluated in native Int arithmetic.
uniformInitValue : Int -> Nat -> Nat -> Int
uniformInitValue seed index fanIn =
  let centered =
        philoxFirstCentered seed (seed + 2654435769) zero zero 701 index
      safeFanIn = if natLeBool 1 fanIn then fanIn else 1
      scale =
        fixedSqrt (fixedDiv (fixedRatio 3 1) (natToFixed safeFanIn))
  in fixedMul centered scale

matrixMeanValuesFrom :
  Int -> Nat -> Nat -> Nat -> List Int
matrixMeanValuesFrom seed index fanIn slots =
  map (λ offset -> uniformInitValue seed (index + offset) fanIn)
    (networkRange slots)

networkMeanValuesFrom :
  Int -> Nat -> List Nat -> List Nat -> List Int
networkMeanValuesFrom _ _ [] [] = []
networkMeanValuesFrom seed index (slots ∷ slotGroups) (fanIn ∷ fanIns) =
  appendList (matrixMeanValuesFrom seed index fanIn slots)
    (networkMeanValuesFrom seed (index + slots) slotGroups fanIns)
networkMeanValuesFrom _ _ _ _ = []

networkMeanValues : Int -> NetworkShape -> List Int
networkMeanValues seed shape =
  networkMeanValuesFrom seed zero
    (networkMatrixSlots shape) (networkMatrixFanIns shape)

matrixSigmaValues : Int -> Nat -> Nat -> List Int
matrixSigmaValues noiseScale fanIn slots =
  networkReplicate slots
    (fixedDiv noiseScale
      (fixedSqrt (natToFixed (networkMaxNat 1 fanIn))))

networkSigmaValuesFrom :
  Int -> List Nat -> List Nat -> List Int
networkSigmaValuesFrom _ [] [] = []
networkSigmaValuesFrom noiseScale (slots ∷ slotGroups) (fanIn ∷ fanIns) =
  appendList (matrixSigmaValues noiseScale fanIn slots)
    (networkSigmaValuesFrom noiseScale slotGroups fanIns)
networkSigmaValuesFrom _ _ _ = []

networkSigmaValues : Int -> NetworkShape -> List Int
networkSigmaValues noiseScale shape =
  networkSigmaValuesFrom noiseScale
    (networkMatrixSlots shape) (networkMatrixFanIns shape)

data SparseInitResult : Set where
  SparseInitReady : Model -> SparseInitResult
  SparseInitInvalidShape : SparseInitResult
  SparseInitMaskUnavailable : Nat -> Nat -> SparseInitResult

{-# COMPILE AGDA2HS SparseInitResult #-}

finishSparseInit :
  NetworkShape -> Hyper -> Int -> (total retained : Nat) ->
  SparseNetworkMaskResult -> SparseInitResult
finishSparseInit _ _ _ total retained SparseNetworkMaskUnavailable =
  SparseInitMaskUnavailable total retained
finishSparseInit shape h seed total retained
  (SparseNetworkMaskReady mask) =
  if sparseNetworkSlots mask == total
  then if sparseNetworkRetainedCount mask == retained
       then withHyper h (λ _ _ _ _ _ _ _ noiseScale _ ->
         let meanMask = sparseNetworkParameterBits mask
             sigmaMask = sparseNetworkSigmaParameterBits mask
             means = applySparseMask meanMask (networkMeanValues seed shape)
             sigmas = applySparseMask sigmaMask (networkSigmaValues noiseScale shape)
             params = initialParamStates means sigmas
         in SparseInitReady (MkModel shape params [] fixedZero fixedZero False 0))
       else SparseInitMaskUnavailable total retained
  else SparseInitMaskUnavailable total retained

{-# COMPILE AGDA2HS finishSparseInit #-}

initModel : NetworkShape -> Hyper -> Int -> SparseInitResult
initModel shape h seed =
  if networkShapeValid shape
  then finishSparseInit shape h seed
         (networkWeightCount shape)
         (networkBudgetRetainedCount (networkMaskBudgets shape))
         (sparseNetworkMaskBuild seed shape)
  else SparseInitInvalidShape

{-# COMPILE AGDA2HS matrixMeanValuesFrom #-}
{-# COMPILE AGDA2HS networkMeanValuesFrom #-}
{-# COMPILE AGDA2HS networkMeanValues #-}
{-# COMPILE AGDA2HS matrixSigmaValues #-}
{-# COMPILE AGDA2HS networkSigmaValuesFrom #-}
{-# COMPILE AGDA2HS networkSigmaValues #-}
{-# COMPILE AGDA2HS initModel #-}

{-# COMPILE AGDA2HS uniformInitValue #-}

sumTraceDot : List ParamState -> List Int -> Int
sumTraceDot [] _ = fixedZero
sumTraceDot (_ ∷ _) [] = fixedZero
sumTraceDot (p ∷ ps) (g ∷ gs) =
  withParam p (λ _ trace _ -> fixedAdd (fixedMul trace g) (sumTraceDot ps gs))

dutchTraceParams :
  Int -> Int -> List ParamState -> List Int -> List ParamState
dutchTraceParams _ _ [] _ = []
dutchTraceParams _ _ (_ ∷ _) [] = []
dutchTraceParams gammaLambda correction (p ∷ ps) (g ∷ gs) =
  withParam p (λ w trace envelope ->
    MkParam w
      (fixedAdd (fixedMul gammaLambda trace) (fixedMul correction g))
      envelope ∷ dutchTraceParams gammaLambda correction ps gs)

-- StoSignSGD performs descent (weight - lr*sign(gradient)). Negate
-- the True-Online SARSA ascent increment to supply an actual loss gradient.
trueOnlineLossGradient :
  Int -> Int -> List ParamState -> List Int -> List Int
trueOnlineLossGradient _ _ [] _ = []
trueOnlineLossGradient _ _ (_ ∷ _) [] = []
trueOnlineLossGradient scale qDiff (p ∷ ps) (g ∷ gs) =
  withParam p (λ _ trace _ ->
    (fixedSub (fixedMul qDiff g) (fixedMul scale trace)) ∷
      trueOnlineLossGradient scale qDiff ps gs)


clearDutchTraces : List ParamState -> List ParamState
clearDutchTraces [] = []
clearDutchTraces (p ∷ ps) =
  withParam p (λ weight _ envelope ->
    MkParam weight fixedZero envelope ∷ clearDutchTraces ps)

updateTrueOnlineTransition :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat -> Bool ->
  Int -> Int -> Int -> Int -> Int -> Int ->
  List Int -> List ParamState -> List ParamState
updateTrueOnlineTransition h key0 key1 episode stepIndex site anti
  reward currentQ previousActionGap qOld nextQ nextActionGap currentGradient params =
  withHyper h (λ gamma lambda tau alpha learningRate beta2 l2Decay _ kellyFraction ->
    let previousMunch = fixedMul alpha previousActionGap
        nextMunch = fixedMul alpha nextActionGap
        kellyReward = kellyLogGrowth kellyFraction reward
        delta = fixedSub
                  (fixedAdd kellyReward
                    (fixedAdd previousMunch (fixedMul gamma (fixedSub nextQ nextMunch))))
                  currentQ
        qDifference = fixedSub currentQ qOld
        gammaLambda = fixedMul gamma lambda
        traceDot = sumTraceDot params currentGradient
        correction = fixedSub fixedOne (fixedMul (fixedMul learningRate gammaLambda) traceDot)
        traceNext = dutchTraceParams gammaLambda correction params currentGradient
        lossGradient = trueOnlineLossGradient
          (fixedAdd delta qDifference) qDifference traceNext currentGradient
        optimizerNoise = optimizerNoiseStream key0 key1 episode stepIndex
          (site + 17) anti (listLengthNat params)
    in stoSignUpdateStream beta2
         (fixedL2RetentionNumerator learningRate l2Decay)
         (fixedL2StepNumerator learningRate)
         traceNext lossGradient optimizerNoise)

{-# COMPILE AGDA2HS sumTraceDot #-}
{-# COMPILE AGDA2HS dutchTraceParams #-}
{-# COMPILE AGDA2HS trueOnlineLossGradient #-}
{-# COMPILE AGDA2HS clearDutchTraces #-}
{-# COMPILE AGDA2HS updateTrueOnlineTransition #-}

stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Bool -> ModelStepResult
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  observation reward terminal anti =
  withModel model (λ shape params history previousActionGap qOld
    hasPending previousAction ->
    if terminal then
      (let currentQ =
             if hasPending
               then minGruSequenceQValue params shape history previousAction
               else fixedZero
           currentGradient =
             if hasPending
               then minGruSequenceCotangents params shape history previousAction
               else listZerosFixed (listLengthNat params)
           paramsUpdated =
             if hasPending
               then updateTrueOnlineTransition h key0 key1 episode stepIndex
                      noiseSite anti reward currentQ previousActionGap qOld
                      fixedZero fixedZero currentGradient params
               else params
       in ModelStepReady
            (MkModel shape (clearDutchTraces paramsUpdated) []
              fixedZero fixedZero False 0))
    else if listLengthNat observation == networkObservationDim shape then
      withHyper h (λ _ _ tau _ _ _ _ _ _ ->
        let noiseVector =
              modelNoiseVector key0 key1 episode zero noiseSite shape anti
            frame = MkMinGruFrame observation noiseVector
            historyNow = appendList history (frame ∷ [])
            scores =
              minGruSequenceQValues params shape historyNow
                (networkRange (networkActionCount shape))
            scaledScores = scaleSparseScores tau scores
            probabilities = sparsemaxProbsAff scaledScores
            uniform =
              uniformForPolicy key0 key1 episode stepIndex noiseSite anti
            sampled = sampleSparsemaxAff uniform scores probabilities
        in withSparseAction sampled (λ action score probability ->
             let actionValueMean =
                   sparseExpectedActionValue scores probabilities
                 actionGap = fixedSub score actionValueMean
                 previousCurrentQ =
                   if hasPending
                     then minGruSequenceQValue params shape history previousAction
                     else fixedZero
                 previousGradient =
                   if hasPending
                     then minGruSequenceCotangents params shape history previousAction
                     else listZerosFixed (listLengthNat params)
                 paramsNext =
                   if hasPending
                     then updateTrueOnlineTransition h key0 key1 episode
                            stepIndex noiseSite anti reward previousCurrentQ
                            previousActionGap qOld score actionGap
                            previousGradient params
                     else params
             in ModelStepReady
                  (MkModel shape paramsNext historyNow actionGap
                    (if hasPending then score else fixedZero)
                    True action)))
    else
      ModelStepObservationSizeMismatch
        (networkObservationDim shape) (listLengthNat observation))

{-# COMPILE AGDA2HS stepModelRaw #-}

stepModelConnected :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Bool -> Model -> ModelStepResult
stepModelConnected _ h key0 key1 episode stepIndex noiseSite
  observation reward terminal anti model =
  stepModelRaw h model key0 key1 episode stepIndex noiseSite
    observation reward terminal anti

stepModelConnectedCRN :
  (@0 semantics : CanonicalLearnerSemantics) ->
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Bool -> Model -> ModelStepResult
stepModelConnectedCRN = stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}
{-# COMPILE AGDA2HS stepModelConnectedCRN #-}


record BendManifest : Set where
  no-eta-equality
  constructor mkBendManifest
  field
    runtimeRoots : List Name
    runtimeWhitelist : List Name
    contractionWhitelist : List Name
    chadRoots : List Name
    chadWhitelist : List Name
    trustedAxioms : List Name
    trustedPrimitives : List Name
    trustedTypes : List Name
    runtimeDataTypes : List Name
    dataConstructors : List Name
    trustedInstances : List Name
    trustedUniverses : List Name
    erasedConstraints : List Name
    rewriteRules : List Name
    metatheorySymbols : List Name
    copyPolicy : List (Name × Name)
    copyEliminators : List Name

open BendManifest public

record BendFunctionCertificate : Set where
  no-eta-equality
  constructor mkBendFunctionCertificate
  field
    @0 certifiedFunction : Name
    @0 certifiedAffineUse :
      Exists (List Occur) (\ us -> ctxFromOccs us ⊢ :- (○ tensorOfOccs us))

record BendCertificate : Set where
  no-eta-equality
  constructor mkBendCertificate
  field
    @0 certifiedRoots : List BendFunctionCertificate
    @0 certifiedRuntimeClosure : List Name
    @0 certifiedChadClosure : List Name
    @0 certifiedRewriteRules : List Name
    @0 certifiedMetatheorySymbols : List Name


learnerBendManifest : BendManifest
learnerBendManifest = record
  { runtimeRoots =
      quote initModel
      ∷ quote stepModelConnectedCRN
      ∷ quote modelAction
      ∷ []
  ; runtimeWhitelist =
      quote initModel
      ∷ quote stepModelConnected
      ∷ quote stepModelConnectedCRN
      ∷ quote stepModelRaw
      ∷ quote modelAction
      ∷ quote withModel
      ∷ quote withHyper
      ∷ quote withParam
      ∷ quote withMinGruFrame
      ∷ quote NetworkShape
      ∷ quote withNetworkShape
      ∷ quote networkObservationDim
      ∷ quote networkHiddenDim
      ∷ quote networkRecurrentLayers
      ∷ quote networkActionCount
      ∷ quote networkShapeValid
      ∷ quote networkRangeFrom
      ∷ quote networkRange
      ∷ quote networkReplicate
      ∷ quote enumFromTo
      ∷ quote takeNatCompat
      ∷ quote map
      ∷ quote networkSumNat
      ∷ quote networkMaxNat
      ∷ quote networkEncoderSlots
      ∷ quote networkDecoderSlots
      ∷ quote networkGruLayerSlots
      ∷ quote networkMatrixSlots
      ∷ quote networkMaskSlots
      ∷ quote networkMatrixFanIns
      ∷ quote networkWeightCount
      ∷ quote networkDecoderOffset
      ∷ quote networkRecurrentOffset
      ∷ quote ModelStepResult
      ∷ quote factorizedNoiseFactorsFrom
      ∷ quote factorizedNoiseFactors
      ∷ quote factorizedNoiseRow
      ∷ quote factorizedNoiseRows
      ∷ quote factorizedMatrixNoise
      ∷ quote modelNoiseLayers
      ∷ quote mapCotConst
      ∷ quote cotLinearRowFrom
      ∷ quote cotLinearRow
      ∷ quote cotLinearVectorFrom
      ∷ quote cotLinearVector
      ∷ quote cotMinGruLayerUnits
      ∷ quote cotMinGruLayerStep
      ∷ quote cotMinGruLayers
      ∷ quote cotMinGruSequenceStep
      ∷ quote cotZerosExpr
      ∷ quote minGruInitialStates
      ∷ quote minGruSequenceFrom
      ∷ quote networkMaskBudgetsFrom
      ∷ quote networkMaskBudgets
      ∷ quote networkBudgetRetainedCount
      ∷ quote sparseNetworkMaskContinue
      ∷ quote sparseNetworkMaskBuildFrom
      ∷ quote sparseNetworkMaskBits
      ∷ quote sparseNetworkSlotsFrom
      ∷ quote sparseNetworkRetainedFrom
      ∷ quote matrixMeanValuesFrom
      ∷ quote networkMeanValuesFrom
      ∷ quote matrixSigmaValues
      ∷ quote networkSigmaValuesFrom
      ∷ quote split2
      ∷ quote dupInt
      ∷ quote dupInteger
      ∷ quote dupNat
      ∷ quote dupBool
      ∷ quote natToFixed
      ∷ quote philoxWord32UnitFixed
      ∷ quote philoxWord32CenteredFixed
      ∷ quote fixedScale
      ∷ quote fixedScaleSquared
      ∷ quote fixedMaxInteger
      ∷ quote fixedMinInteger
      ∷ quote fixedZero
      ∷ quote fixedOne
      ∷ quote fixedSaturate
      ∷ quote fixedRatio
      ∷ quote fixedMul
      ∷ quote fixedDiv
      ∷ quote fixedAdd
      ∷ quote fixedSub
      ∷ quote fixedIntegerSqrt
      ∷ quote fixedSqrt
      ∷ quote fixedSqrtRatio
      ∷ quote fixedToDouble
      ∷ quote fixedFromDouble
      ∷ quote fixedExp
      ∷ quote fixedLog
      ∷ quote fixedLog1pFallback
      ∷ quote fixedL2RetentionNumerator
      ∷ quote fixedL2StepNumerator
      ∷ quote fixedL2WeightUpdateWithStep
      ∷ quote fixedL2WeightUpdate
      ∷ quote Haskell.Prelude.wordToInteger
      ∷ quote Haskell.Prelude.toInteger
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote Haskell.Prelude.quot
      ∷ quote primFloatTimes
      ∷ quote primFloatMinus
      ∷ quote philoxFirstWord
      ∷ quote philoxSecondWord
      ∷ quote philoxFirstUnit
      ∷ quote philoxFirstCentered
      ∷ quote hsExpDouble
      ∷ quote hsLogDouble
      ∷ quote hsLog1pDouble
      ∷ quote hsLog1pDouble
      ∷ quote absAff
      ∷ quote kellyGrossWealth
      ∷ quote kellyReturnAdmissible
      ∷ quote kellyLogGrowth
      ∷ quote kellyLogGrowthLoss
      ∷ quote normalPolarTry
      ∷ quote normalPolarAttempt
      ∷ quote normalMarsagliaPolarPair
      ∷ quote normalMarsagliaPolar
      ∷ quote signedSqrtNormal
      ∷ quote modelNoiseVector
      ∷ quote optimizerNoiseStream
      ∷ quote optimizerNoiseStreamFrom
      ∷ quote optimizerNoiseFromFirst
      ∷ quote optimizerNoiseFromSecond
      ∷ quote optimizerNoiseFromThird
      ∷ quote optimizerNoiseFromFourth
      ∷ quote philoxThirdWord
      ∷ quote philoxFourthWord
      ∷ quote stoSignUpdateStream
      ∷ quote stoSignUpdateAfterParam
      ∷ quote stoSignUpdateAfterGradient
      ∷ quote CotMul
      ∷ quote TapeMul
      ∷ quote listLengthNat
      ∷ quote philox4x32Ten
      ∷ quote philoxWordsToInt
      ∷ quote philoxWord32ToInt
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote Haskell.Prelude.toInteger
      ∷ quote Haskell.Prelude.quot
      ∷ quote Haskell.Prelude.Integer.pos
      ∷ quote Haskell.Prelude.Integer.negsuc
      ∷ quote Haskell.Prelude.Integer.negsuc
      ∷ quote intToWord32
      ∷ quote unsafeIntToNat
      ∷ quote philox4x32Core
      ∷ quote philoxRounds32
      ∷ quote philoxRound32
      ∷ quote philoxRoundStep32
      ∷ quote philoxMulHiLo32
      ∷ quote xorWord32
      ∷ quote xorWord32Step32
      ∷ quote xorBit32
      ∷ quote word32
      ∷ quote word32Nat
      ∷ quote word32Odd
      ∷ quote word32Half
      ∷ quote appendList
      ∷ quote sigmoidAff
      ∷ quote fixedZero
      ∷ quote fixedOne
      ∷ quote fixedSaturate
      ∷ quote fixedRatio
      ∷ quote fixedMul
      ∷ quote fixedDiv
      ∷ quote fixedAdd
      ∷ quote fixedSub
      ∷ quote fixedExp
      ∷ quote fixedSqrt
      ∷ quote fixedLog
      ∷ quote hsLog1pDouble
      ∷ quote Haskell.Prelude.toInteger
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote Haskell.Prelude.quot
      ∷ quote Haskell.Prelude.iNumInteger
      ∷ quote Haskell.Prelude.iIntegralInteger
      ∷ quote Haskell.Prelude.iRealInteger
      ∷ quote sigmoidSlopeAff
      ∷ quote pufferCandidateAff
      ∷ quote cotTape
      ∷ quote sigmoidJet
      ∷ quote pufferCandidateJet
      ∷ quote mulCotangentPair
      ∷ quote cotZeros
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote cotIndexAtParam
      ∷ quote cotIndexOfNat
      ∷ quote cotParamValue
      ∷ quote paramWeights
      ∷ quote cotNoisyWeight
      ∷ quote cotFrameNoise
      ∷ quote cotEncoderExpr
      ∷ quote minGruSequenceStateExpr
      ∷ quote splitLastMinGruFrame
      ∷ quote minGruSequenceOutputExpr
      ∷ quote minGruSequenceQExpr
      ∷ quote evalCotExpr
      ∷ quote minGruSequenceQValue
      ∷ quote minGruSequenceQValues
      ∷ quote minGruSequenceCotangents
      ∷ quote sortInsertDesc
      ∷ quote sparseThresholdDesc
      ∷ quote sparseRawProbs
      ∷ quote normalizeSparseProbs
      ∷ quote scaleSparseProbs
      ∷ quote addSparseResidual
      ∷ quote sparsemaxProbsAff
      ∷ quote sampleSparseGo
      ∷ quote sampleSparsemaxAff
      ∷ quote withSparseAction
      ∷ quote scaleSparseScores
      ∷ quote sparseExpectedActionValue
      ∷ quote initialParamStates
      ∷ quote natLeBool
      ∷ quote natTokens
      ∷ quote divMod20
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote sparseMaskBits
      ∷ quote sparseMaskSlots
      ∷ quote sparseMaskRetained
      ∷ quote sparseMaskDropResult
      ∷ quote sparseMaskKeepResult
      ∷ quote sparseMaskKeepNext
      ∷ quote sparseMaskBuild
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote sparseNetworkMaskBuild
      ∷ quote sparseNetworkSlots
      ∷ quote sparseNetworkRetainedCount
      ∷ quote appendMaskBits
      ∷ quote sparseNetworkWeightBits
      ∷ quote sparseNetworkParameterBits
      ∷ quote sparseNetworkSigmaParameterBits
      ∷ quote applySparseMask
      ∷ quote uniformInitValue
      ∷ quote networkMeanValues
      ∷ quote networkSigmaValues
      ∷ quote SparseInitResult
      ∷ quote finishSparseInit
      ∷ quote sumTraceDot
      ∷ quote dutchTraceParams
      ∷ quote trueOnlineLossGradient
      ∷ quote clearDutchTraces
      ∷ quote updateTrueOnlineTransition
      ∷ quote uniformForPolicy
      ∷ quote Hyper
      ∷ quote NetworkShape
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote ModelStepResult
      ∷ quote MinGruFrame
      ∷ quote SparseAction
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Double
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote Agda.Primitive.Level
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote True
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote tt
      ∷ quote []
      ∷ quote MkHyper
      ∷ quote MkNetworkShape
      ∷ quote MkParam
      ∷ quote MkModel
      ∷ quote ModelStepReady
      ∷ quote ModelStepObservationSizeMismatch
      ∷ quote MkMinGruFrame
      ∷ quote MkSparseAction
      ∷ quote SparseMaskNil
      ∷ quote SparseMaskDrop
      ∷ quote SparseMaskKeep
      ∷ quote SparseMaskReady
      ∷ quote SparseMaskUnavailable
      ∷ quote MkSparseNetworkMask
      ∷ quote SparseNetworkMaskReady
      ∷ quote SparseNetworkMaskUnavailable
      ∷ quote SparseInitReady
      ∷ quote SparseInitInvalidShape
      ∷ quote SparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotMul
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeMul
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote withCotTapeResult
      ∷ quote withPair
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote Haskell.Prim.Thunk.Thunk
      ∷ quote Haskell.Prim.Thunk.delay
      ∷ quote Haskell.Prim.Thunk.force
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []

  ; contractionWhitelist =
      quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ []
  ; chadRoots =
      quote minGruSequenceCotangents
      ∷ quote minGruSequenceQExpr
      ∷ []
  ; chadWhitelist =
      quote minGruSequenceCotangents
      ∷ quote minGruSequenceQExpr
      ∷ quote minGruSequenceStateExpr
      ∷ quote NetworkShape
      ∷ quote withNetworkShape
      ∷ quote networkObservationDim
      ∷ quote networkHiddenDim
      ∷ quote networkRecurrentLayers
      ∷ quote networkActionCount
      ∷ quote networkGruLayerSlots
      ∷ quote networkRangeFrom
      ∷ quote networkRange
      ∷ quote networkReplicate
      ∷ quote networkEncoderSlots
      ∷ quote networkDecoderSlots
      ∷ quote networkRecurrentOffset
      ∷ quote mapCotConst
      ∷ quote cotLinearRowFrom
      ∷ quote cotLinearRow
      ∷ quote cotLinearVectorFrom
      ∷ quote cotLinearVector
      ∷ quote cotMinGruLayerUnits
      ∷ quote cotMinGruLayerStep
      ∷ quote cotMinGruLayers
      ∷ quote cotMinGruSequenceStep
      ∷ quote cotZerosExpr
      ∷ quote minGruInitialStates
      ∷ quote minGruSequenceFrom
      ∷ quote minGruSequenceOutputExpr
      ∷ quote cotEncoderExpr
      ∷ quote cotNoisyWeight
      ∷ quote cotFrameNoise
      ∷ quote cotIndexAtParam
      ∷ quote cotIndexOfNat
      ∷ quote cotParamValue
      ∷ quote paramWeights
      ∷ quote cotTape
      ∷ quote sigmoidJet
      ∷ quote pufferCandidateJet
      ∷ quote mulCotangentPair
      ∷ quote cotFuelAdd
      ∷ quote withCotTapeResult
      ∷ quote cotZeros
      ∷ quote cotangentAccumulate
      ∷ quote cotangentWorklist
      ∷ quote iterativeCotangents
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote sigmoidAff
      ∷ quote pufferCandidateAff
      ∷ quote Haskell.Prelude.lengthNat
      ∷ quote split2
      ∷ quote withPair
      ∷ quote withParam
      ∷ quote appendList
      ∷ quote withMinGruFrame
      ∷ quote dupNat
      ∷ quote CotMul
      ∷ quote TapeMul
      ∷ quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Double
      ∷ quote List
      ∷ quote _×_
      ∷ quote zero
      ∷ quote suc
      ∷ quote hsExpDouble
      ∷ quote hsLogDouble
      ∷ quote hsLog1pDouble
      ∷ quote sigmoidSlopeAff
      ∷ quote absAff
      ∷ quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumDouble
      ∷ quote Haskell.Prelude.iNumberDouble
      ∷ quote Haskell.Prelude.iFractionalDouble
      ∷ quote Haskell.Prelude.iFloatingDouble
      ∷ quote Haskell.Prelude.iEqDouble
      ∷ quote Haskell.Prelude.iOrdDouble
      ∷ quote Haskell.Prelude.iNumInteger
      ∷ quote Haskell.Prelude.iEqInteger
      ∷ quote Haskell.Prelude.iOrdInteger
      ∷ quote Haskell.Prelude.iRealInteger
      ∷ quote Haskell.Prelude.iIntegralInteger
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote dupInt
      ∷ []


  ; trustedAxioms =
      quote Haskell.Prelude.iFractionalDouble
      ∷ quote Haskell.Prelude.iFloatingDouble
      ∷ quote Haskell.Prelude.integerToInt
      ∷ quote unsafeIntToNat
      ∷ []
  ; trustedPrimitives =
      quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
      ∷ quote Haskell.Prelude._/_
      ∷ quote exp
      ∷ quote log
      ∷ quote hsLog1pDouble
      ∷ quote sqrt
      ∷ quote Haskell.Prelude.wordToInteger
      ∷ quote primFloatTimes
      ∷ quote primFloatMinus
      ∷ []

  ; trustedTypes =
      quote List
      ∷ quote _×_
      ∷ quote Double
      ∷ quote Agda.Primitive.Level
      ∷ quote Integer
      ∷ quote Integer
      ∷ []

  ; runtimeDataTypes =
      quote List
      ∷ quote _×_
      ∷ quote Double
      ∷ quote Agda.Primitive.Level
      ∷ quote IsTrue
      ∷ quote IsFalse
      ∷ quote ⊤
      ∷ quote AffPair
      ∷ quote Hyper
      ∷ quote NetworkShape
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote ModelStepResult
      ∷ quote MinGruFrame
      ∷ quote SparseAction
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote SparseInitResult
      ∷ quote CotIndex
      ∷ quote CotExpr
      ∷ quote CotTape
      ∷ quote CotFuel
      ∷ quote CotTapeResult
      ∷ quote NoiseStream
      ∷ quote Haskell.Prim.Thunk.Thunk
      ∷ []

  ; dataConstructors =
      quote True
      ∷ quote Haskell.Prelude.Integer.pos
      ∷ quote False
      ∷ quote zero
      ∷ quote suc
      ∷ quote IsTrue.itsTrue
      ∷ quote IsFalse.itsFalse
      ∷ quote tt
      ∷ quote []
      ∷ quote _∷_
      ∷ quote MkAffPair
      ∷ quote MkHyper
      ∷ quote MkNetworkShape
      ∷ quote MkParam
      ∷ quote MkModel
      ∷ quote ModelStepReady
      ∷ quote ModelStepObservationSizeMismatch
      ∷ quote MkMinGruFrame
      ∷ quote MkSparseAction
      ∷ quote SparseMaskNil
      ∷ quote SparseMaskDrop
      ∷ quote SparseMaskKeep
      ∷ quote SparseMaskReady
      ∷ quote SparseMaskUnavailable
      ∷ quote MkSparseNetworkMask
      ∷ quote SparseNetworkMaskReady
      ∷ quote SparseNetworkMaskUnavailable
      ∷ quote SparseInitReady
      ∷ quote SparseInitInvalidShape
      ∷ quote SparseInitMaskUnavailable
      ∷ quote CotIndexZero
      ∷ quote CotIndexSuc
      ∷ quote CotConst
      ∷ quote CotVar
      ∷ quote CotAdd
      ∷ quote CotNeg
      ∷ quote CotSigmoid
      ∷ quote CotPufferCandidate
      ∷ quote TapeConst
      ∷ quote TapeVar
      ∷ quote TapeAdd
      ∷ quote TapeNeg
      ∷ quote TapeSigmoid
      ∷ quote TapePufferCandidate
      ∷ quote CotFuelZero
      ∷ quote CotFuelSuc
      ∷ quote MkCotTapeResult
      ∷ quote NoiseNil
      ∷ quote NoiseCons
      ∷ quote Haskell.Prim.Thunk.delay
      ∷ []

  ; trustedInstances =
      quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
      ∷ quote Haskell.Prelude.iNumDouble
      ∷ quote Haskell.Prelude.iNumberDouble
      ∷ quote Haskell.Prelude.iEqDouble
      ∷ quote Haskell.Prelude.iOrdDouble
      ∷ []

  ; trustedUniverses =
      quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []
  ; erasedConstraints =
      quote IsTrue
      ∷ []
  ; rewriteRules =
      quote qStepZero
      ∷ quote qStepSmnRule
      ∷ []
  ; metatheorySymbols =
      quote qStep
      ∷ quote qSmn
      ∷ quote qPair
      ∷ quote RunsTo
      ∷ quote qStepSmn
      ∷ quote canonicalLearnerSemantics
      ∷ quote acChoice
      ∷ quote acChoiceN
      ∷ quote ddcNat
      ∷ quote dcNat
      ∷ quote inductiveInvariantDC
      ∷ quote Squash
      ∷ quote squash
      ∷ quote KleeneTrace
      ∷ quote CT
      ∷ quote MLTTSort
      ∷ quote mlSet
      ∷ quote MLTTTerm
      ∷ quote mlRel
      ∷ quote mlSort
      ∷ quote mlProd
      ∷ quote mlLambda
      ∷ quote mlApp
      ∷ quote mlNatTy
      ∷ quote mlZero
      ∷ quote mlSucc
      ∷ quote mlNatElim
      ∷ quote mlEmptyTy
      ∷ quote mlEmptyElim
      ∷ quote mlSigma
      ∷ quote mlPair
      ∷ quote mlFst
      ∷ quote mlSnd
      ∷ quote mlId
      ∷ quote mlRefl
      ∷ quote mlIdElim
      ∷ quote mlQuote
      ∷ quote mlStep
      ∷ quote mlReflect
      ∷ quote mlUpRen
      ∷ quote mlRename
      ∷ quote mlShift
      ∷ quote mlClosedn
      ∷ quote mlIsNf
      ∷ quote mlPairCode
      ∷ quote mlCode1
      ∷ quote mlCode2
      ∷ quote mlCode3
      ∷ quote mlCode4
      ∷ quote mlCode6
      ∷ quote mlEncode
      ∷ quote mlNumeral
      ∷ quote MLTTNatView
      ∷ quote mlNotNumeral
      ∷ quote mlNumeralValue
      ∷ quote mlViewNat
      ∷ quote mlErase
      ∷ quote mlQuoteKernel
      ∷ quote mlQuoteClosedDnfRule
      ∷ quote mlQuoteOpenStuck
      ∷ quote mlQuoteRedexStuck
      ∷ quote mlQuoteErasesLambdaAnnotation
      ∷ quote mlQuoteErasesPairAnnotations
      ∷ quote MLTTKleeneRun
      ∷ quote mkMLTTKleeneRun
      ∷ quote MLTTKleeneRun.mlRunFuel
      ∷ quote MLTTKleeneRun.mlRunOutput
      ∷ quote MLTTKleeneRun.mlRunEvidence
      ∷ quote MLTTOption
      ∷ quote mlNone
      ∷ quote mlSome
      ∷ quote mlFindKleeneRun
      ∷ quote mlNoRunBeforeFirstStep
      ∷ quote mlPartialNatType
      ∷ quote mlTAnd
      ∷ quote mlIsValue
      ∷ quote mlIsNil
      ∷ quote mlShiftPartial
      ∷ quote mlKleeneEvalType
      ∷ quote mlQEvalType
      ∷ quote mlQEvalTerm
      ∷ quote mlStepReady
      ∷ quote mlStepKernel
      ∷ quote mlStepKernelSearch
      ∷ quote mlReflectKernel
      ∷ quote mlReflectKernelSearch
      ∷ quote MLTTProgramRealizes
      ∷ quote MLTTProgramRealizes.mlProgramClosed
      ∷ quote MLTTProgramRealizes.mlProgramDnf
      ∷ quote MLTTProgramRealizes.mlProgramRuns
      ∷ quote mlttProgramCT
      ∷ []
  ; copyPolicy =
      (quote split2 , quote dupInt)
      ∷ (quote split2 , quote dupInteger)
      ∷ (quote split2 , quote dupNat)
      ∷ (quote split2 , quote dupBool)
      ∷ []
  ; copyEliminators =
      quote split2
      ∷ []

  }
-- ============================================================================
-- SECTION I (CONTINUED). METAPROGRAMMING CLOSURE
-- Reflection's quoted runtime registry follows declarations it certifies; this
-- is the closing block of the single metatheory + metaprogramming section.
-- ============================================================================

module ReflectionAudit where

  private
    instance
      iIsStringRefl : IsString ReflString
      iIsStringRefl .IsString.Constraint _ = ⊤
      iIsStringRefl .IsString.fromString s = s

  infixl 1 _>>=TC_ _>>TC_

  _>>=TC_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
  _>>=TC_ = bindTC

  _>>TC_ : ∀ {a b : Set} -> TC a -> TC b -> TC b
  m >>TC n = m >>=TC (\ _ -> n)

  appendNames : List Name -> List Name -> List Name
  appendNames [] ys = ys
  appendNames (x ∷ xs) ys = x ∷ appendNames xs ys

  nameMember : Name -> List Name -> Bool
  nameMember _ [] = False
  nameMember x (y ∷ ys) = primQNameEquality x y || nameMember x ys

  removeName : Name -> List Name -> List Name
  removeName _ [] = []
  removeName x (y ∷ ys) =
    if primQNameEquality x y then removeName x ys else y ∷ removeName x ys

  appendNats : List Nat -> List Nat -> List Nat
  appendNats [] ys = ys
  appendNats (x ∷ xs) ys = x ∷ appendNats xs ys

  copyBoundaryMember : Name -> List (Name × Name) -> Bool
  copyBoundaryMember _ [] = False
  copyBoundaryMember owner ((boundary , _) ∷ policies) =
    primQNameEquality owner boundary || copyBoundaryMember owner policies

  rawCopyMember : Name -> List (Name × Name) -> Bool
  rawCopyMember _ [] = False
  rawCopyMember raw ((_ , candidate) ∷ policies) =
    primQNameEquality raw candidate || rawCopyMember raw policies


  isQuantityRuntime : Quantity -> Bool
  isQuantityRuntime quantity-0 = False
  isQuantityRuntime quantity-ω = True

  isSortOrLevel : Term -> Bool
  isSortOrLevel (agda-sort _) = True
  isSortOrLevel (def nm [])   = primQNameEquality nm (quote Agda.Primitive.Level)
  isSortOrLevel _             = False

  isErasedDomain : Arg Refl.Type -> Bool
  isErasedDomain (arg (arg-info _ (modality _ q)) ty) =
    not (isQuantityRuntime q) || isSortOrLevel ty

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality _ q)) = isQuantityRuntime q

  isVisibleArg : ArgInfo -> Bool
  isVisibleArg (arg-info visible _)   = True
  isVisibleArg (arg-info hidden _)    = False
  isVisibleArg (arg-info instance′ _) = False

  auditNatEq : Nat -> Nat -> Bool
  auditNatEq zero    zero    = True
  auditNatEq zero    (suc _) = False
  auditNatEq (suc _) zero    = False
  auditNatEq (suc a) (suc b) = auditNatEq a b

  natLe : Nat -> Nat -> Bool
  natLe zero    _       = True
  natLe (suc _) zero    = False
  natLe (suc a) (suc b) = natLe a b

  natAdd : Nat -> Nat -> Nat
  natAdd zero    b = b
  natAdd (suc a) b = suc (natAdd a b)

  natMax : Nat -> Nat -> Nat
  natMax zero    b       = b
  natMax (suc a) zero    = suc a
  natMax (suc a) (suc b) = suc (natMax a b)

  natMem : Nat -> List Nat -> Bool
  natMem _ []       = False
  natMem x (y ∷ ys) = auditNatEq x y || natMem x ys

  shiftIdxs : List Nat -> List Nat
  shiftIdxs []       = []
  shiftIdxs (x ∷ xs) = suc x ∷ shiftIdxs xs

  shiftNIdxs : Nat -> List Nat -> List Nat
  shiftNIdxs zero    xs = xs
  shiftNIdxs (suc n) xs = shiftNIdxs n (shiftIdxs xs)

  listLen : ∀ {A : Set} -> List A -> Nat
  listLen []       = zero
  listLen (_ ∷ xs) = suc (listLen xs)

  incAt : Nat -> List Nat -> List Nat
  incAt zero    []       = suc zero ∷ []
  incAt zero    (c ∷ cs) = suc c ∷ cs
  incAt (suc n) []       = zero ∷ incAt n []
  incAt (suc n) (c ∷ cs) = c ∷ incAt n cs

  vecAdd : List Nat -> List Nat -> List Nat
  vecAdd []       ys       = ys
  vecAdd (x ∷ xs) []       = x ∷ xs
  vecAdd (x ∷ xs) (y ∷ ys) = natAdd x y ∷ vecAdd xs ys

  vecMax : List Nat -> List Nat -> List Nat
  vecMax []       ys       = ys
  vecMax (x ∷ xs) []       = x ∷ xs
  vecMax (x ∷ xs) (y ∷ ys) = natMax x y ∷ vecMax xs ys

  allZeroCounts : List Nat -> Bool
  allZeroCounts []       = True
  allZeroCounts (c ∷ cs) = auditNatEq c zero && allZeroCounts cs

  revAcc : ∀ {A : Set} -> List A -> List A -> List A
  revAcc acc []       = acc
  revAcc acc (x ∷ xs) = revAcc (x ∷ acc) xs

  reverseList : ∀ {A : Set} -> List A -> List A
  reverseList xs = revAcc [] xs

  collectErasedIdxs : Nat -> List (Σ ReflString (\ _ -> Arg Refl.Type)) -> List Nat
  collectErasedIdxs _ [] = []
  collectErasedIdxs idx ((_ Σ, dom) ∷ ts) =
    if isErasedDomain dom
      then idx ∷ collectErasedIdxs (suc idx) ts
      else collectErasedIdxs (suc idx) ts

  popLam0 : (List Nat × Bool) -> (List Nat × Bool)
  popLam0 ([]      , ok) = ([] , ok)
  popLam0 (c0 ∷ cs , ok) = (cs , ok && natLe c0 (suc zero))

  peelTel : List (Σ ReflString (\ _ -> Arg Refl.Type)) -> List Nat -> (List Occur × (Bool × List Nat))
  peelTel [] bcs = ([] , (True , bcs))
  peelTel ((_ Σ, dom) ∷ ts) [] with peelTel ts []
  ... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
  peelTel ((_ Σ, dom) ∷ ts) (c ∷ cs) with peelTel ts cs
  ... | (occs , (okRest , remCs)) with isErasedDomain dom
  ...   | True  = (□ ∷ occs , (okRest && auditNatEq c zero , remCs))
  ...   | False = ((if auditNatEq c (suc zero) then ■ else □) ∷ occs , (okRest && natLe c (suc zero) , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = copyBoundaryMember fn (copyPolicy learnerBendManifest)

  isRawDup : Name -> Bool
  isRawDup nm = rawCopyMember nm (copyPolicy learnerBendManifest)

  trustedAxiom : Name -> Bool
  trustedAxiom nm = nameMember nm (trustedAxioms learnerBendManifest)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm = nameMember nm (trustedPrimitives learnerBendManifest)

  isContractionType : Name -> Bool
  isContractionType nm = nameMember nm (contractionWhitelist learnerBendManifest)

  trustedType : Name -> Bool
  trustedType nm =
    nameMember nm (trustedTypes learnerBendManifest) || isContractionType nm

  isAllowedDataCon : Name -> Bool
  isAllowedDataCon nm = nameMember nm (dataConstructors learnerBendManifest)

  trustedInstance : Name -> Bool
  trustedInstance nm = nameMember nm (trustedInstances learnerBendManifest)

  trustedUniverse : Name -> Bool
  trustedUniverse nm = nameMember nm (trustedUniverses learnerBendManifest)

  -- Universe constructors occur in reflected type applications, not as
  -- live runtime values. Their heads are restricted by trustedUniverses.
  isUniverseLevelTerm : Term -> Bool
  isUniverseLevelTerm (def nm _) = trustedUniverse nm
  isUniverseLevelTerm _ = False

  @0 lzeroIsUniverseLevel :
    isUniverseLevelTerm (def (quote Agda.Primitive.lzero) []) ≡ True
  lzeroIsUniverseLevel = refl

  isAgda2HsErasedConstraint : Name -> Bool
  isAgda2HsErasedConstraint nm = nameMember nm (erasedConstraints learnerBendManifest)

  isAllowedRuntimeData : Name -> Bool
  isAllowedRuntimeData nm =
    nameMember nm (runtimeDataTypes learnerBendManifest) || isContractionType nm

  isAllowedRewriteRule : Name -> Bool
  isAllowedRewriteRule nm = nameMember nm (rewriteRules learnerBendManifest)

  isAllowedSmnDdcSymbol : Name -> Bool
  isAllowedSmnDdcSymbol nm = nameMember nm (metatheorySymbols learnerBendManifest)

  isLeafAllowed : List Name -> Name -> Name -> Bool
  isLeafAllowed wl owner fn =
    nameMember fn wl &&
    ( trustedAxiom fn ||
      trustedPrimitive fn ||
      trustedType fn ||
      trustedInstance fn ||
      trustedUniverse fn ||
      isRawDup fn
    )

  mutual
    auditPattern : List Name -> Refl.Pattern -> Bool
    auditPattern wl (Refl.con c ps) =
      nameMember c wl && isAllowedDataCon c && auditPatterns wl ps
    auditPattern _ (Refl.var _)    = True
    auditPattern _ (Refl.lit _)    = True
    auditPattern _ (Refl.dot _)    = False
    auditPattern _ (Refl.proj _)   = False
    auditPattern _ (Refl.absurd _) = False

    auditPatterns : List Name -> List (Arg Refl.Pattern) -> Bool
    auditPatterns _ [] = True
    auditPatterns wl (arg _ p ∷ ps) =
      auditPattern wl p && auditPatterns wl ps

    isTypeLevelArg : List Nat -> Term -> Bool
    isTypeLevelArg erasedIdxs (var k [])    = natMem k erasedIdxs
    isTypeLevelArg _          (agda-sort _) = True
    isTypeLevelArg erasedIdxs (Refl.pi (arg _ d) (Refl.abs _ c)) =
      isTypeLevelArg erasedIdxs d &&
      isTypeLevelArg (if isSortOrLevel d then zero ∷ shiftIdxs erasedIdxs else shiftIdxs erasedIdxs) c
    isTypeLevelArg erasedIdxs (def nm es) =
      (isAllowedRuntimeData nm || trustedUniverse nm) && allTypeLevelArgs erasedIdxs es
    isTypeLevelArg _ _ = False

    allTypeLevelArgs : List Nat -> List (Arg Term) -> Bool
    allTypeLevelArgs _ [] = True
    allTypeLevelArgs erasedIdxs (arg _ t ∷ es) =
      isTypeLevelArg erasedIdxs t && allTypeLevelArgs erasedIdxs es

    auditTermVec : List Name -> List Nat -> Bool -> Term -> (List Nat × Bool)
    auditTermVec wl erasedIdxs _ (var x es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (incAt x ec , ok)
    auditTermVec wl erasedIdxs _ (con c es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (ec , ok && nameMember c wl && isAllowedDataCon c)
    auditTermVec wl erasedIdxs allowDup (def f es) =
      if nameMember f (copyEliminators learnerBendManifest)
        then (let (ec , ok) = auditCopyPairSpine wl erasedIdxs es
              in (ec , ok && nameMember f wl))
        else if isRawDup f then ([] , False)
        else (let (ec , ok) = auditElimsVec wl erasedIdxs False es
              in (ec , ok && nameMember f wl))
    auditTermVec wl erasedIdxs _ (lam _ (Refl.abs _ body)) =
      popLam0 (auditTermVec wl (shiftIdxs erasedIdxs) False body)
    auditTermVec _ _ _ (pat-lam [] _) = ([] , False)
    auditTermVec wl erasedIdxs _ (pat-lam (c ∷ cs) es) =
      let (ec , eok) = auditElimsVec wl erasedIdxs False es
          (cc , cok) = auditClausesVec wl erasedIdxs False (c ∷ cs)
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ _ _ (lit _)       = ([] , True)
    auditTermVec _ _ _ (meta _ _)    = ([] , False)
    auditTermVec _ _ _ unknown       = ([] , False)
    auditTermVec _ _ _ (Refl.pi _ _)  = ([] , False)
    auditTermVec _ _ _ (agda-sort _) = ([] , False)

    auditCopyPairSpine : List Name -> List Nat -> List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine _ _ [] = ([] , False)
    auditCopyPairSpine wl erasedIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine wl erasedIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs term
        then auditCopyPairSpine wl erasedIdxs es
        else ([] , False)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument wl erasedIdxs term
          (c2 , ok2) = auditElimsVec wl erasedIdxs False es
      in (vecAdd c1 c2 , ok1 && ok2)

    auditCopyArgument : List Name -> List Nat -> Term -> (List Nat × Bool)
    auditCopyArgument wl erasedIdxs (def f es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs False es
      in (ec , ok && nameMember f wl && isRawDup f)
    auditCopyArgument _ _ _ = ([] , False)

    auditElimsVec : List Name -> List Nat -> Bool -> List (Arg Term) -> (List Nat × Bool)
    auditElimsVec _ _ _ [] = ([] , True)
    auditElimsVec wl erasedIdxs allowDup (arg info t ∷ es) with isRuntimeArg info
    ... | False = auditElimsVec wl erasedIdxs allowDup es
    ... | True  =
      if (not (isVisibleArg info)) && isTypeLevelArg erasedIdxs t
        then auditElimsVec wl erasedIdxs allowDup es
        else (let (c1 , ok1) = auditTermVec wl erasedIdxs allowDup t
                  (c2 , ok2) = auditElimsVec wl erasedIdxs allowDup es
              in (vecAdd c1 c2 , ok1 && ok2))

    auditClausesVec : List Name -> List Nat -> Bool -> List Clause -> (List Nat × Bool)
    auditClausesVec _ _ _ [] = ([] , True)
    auditClausesVec _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
    auditClausesVec wl outerErased allowDup (clause tel ps body ∷ cs) =
      let pok                    = auditPatterns wl ps
          revTel                 = reverseList tel
          innerErased            = appendNats (collectErasedIdxs zero revTel) (shiftNIdxs (listLen tel) outerErased)
          (bcs , bok)            = auditTermVec wl innerErased allowDup body
          (_ , (inOk , outerCs)) = peelTel revTel bcs
          (ccs , cok)            = auditClausesVec wl outerErased allowDup cs
      in (vecMax outerCs ccs , pok && bok && inOk && cok)

  mergeOcc : Occur -> Occur -> Occur
  mergeOcc □ □ = □
  mergeOcc _ _ = ■

  lubOccsFlex : List Occur -> List Occur -> List Occur
  lubOccsFlex []       ys       = ys
  lubOccsFlex xs       []       = xs
  lubOccsFlex (x ∷ xs) (y ∷ ys) = mergeOcc x y ∷ lubOccsFlex xs ys

  auditClauseBody : List Name -> Bool -> List (Σ ReflString (\ _ -> Arg Refl.Type)) -> List (Arg Refl.Pattern) -> Term -> (List Occur × Bool)
  auditClauseBody wl allowDup tel ps body =
    let pok                    = auditPatterns wl ps
        revTel                 = reverseList tel
        erasedIdxs             = collectErasedIdxs zero revTel
        (bcs , bok)            = auditTermVec wl erasedIdxs allowDup body
        (occs , (inOk , remCs)) = peelTel revTel bcs
    in (reverseList occs , pok && bok && inOk && allZeroCounts remCs)

  auditTopClausesAcc : List Name -> Bool -> List Occur -> List Clause -> (List Occur × Bool)
  auditTopClausesAcc _ _ acc [] = (acc , True)
  auditTopClausesAcc _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClausesAcc wl allowDup acc (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup (lubOccsFlex acc o1) cs
    in (res , ok1 && okR)

  auditTopClauses : List Name -> Bool -> List Clause -> (List Occur × Bool)
  auditTopClauses _ _ [] = ([] , False)
  auditTopClauses _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClauses wl allowDup (clause tel ps body ∷ cs) =
    let (o1 , ok1)  = auditClauseBody wl allowDup tel ps body
        (res , okR) = auditTopClausesAcc wl allowDup o1 cs
    in (res , ok1 && okR)

  mutual
    refsTerm : Term -> List Name
    refsTerm (var _ es) = refsElims es
    refsTerm (con c es) = c ∷ refsElims es
    refsTerm (def f es) = f ∷ refsElims es
    refsTerm (lam _ (Refl.abs _ body)) = refsTerm body
    refsTerm (pat-lam cs es) = appendNames (refsElims es) (refsClauses cs)
    refsTerm (meta _ es) = refsElims es
    refsTerm _ = []

    refsElims : List (Arg Term) -> List Name
    refsElims [] = []
    refsElims (arg info term ∷ es) =
      if isRuntimeArg info then appendNames (refsTerm term) (refsElims es) else refsElims es

    refsPat : Refl.Pattern -> List Name
    refsPat (Refl.con c ps) = c ∷ refsPats ps
    refsPat (Refl.dot t)    = refsTerm t
    refsPat (Refl.proj f)   = f ∷ []
    refsPat _               = []

    refsPats : List (Arg Refl.Pattern) -> List Name
    refsPats [] = []
    refsPats (arg _ p ∷ ps) = appendNames (refsPat p) (refsPats ps)

    refsClauses : List Clause -> List Name
    refsClauses [] = []
    refsClauses (absurd-clause _ ps ∷ cs) = appendNames (refsPats ps) (refsClauses cs)
    refsClauses (clause _ ps body ∷ cs) = appendNames (refsPats ps) (appendNames (refsTerm body) (refsClauses cs))

  @0 intCopyAdapterAccepted :
    auditCopyArgument (quote dupInt ∷ []) [] (def (quote dupInt) []) ≡ ([] , True)
  intCopyAdapterAccepted = refl

  @0 integerCopyAdapterAccepted :
    auditCopyArgument (quote dupInteger ∷ []) [] (def (quote dupInteger) []) ≡ ([] , True)
  integerCopyAdapterAccepted = refl

  @0 natCopyAdapterAccepted :
    auditCopyArgument (quote dupNat ∷ []) [] (def (quote dupNat) []) ≡ ([] , True)
  natCopyAdapterAccepted = refl

  @0 boolCopyAdapterAccepted :
    auditCopyArgument (quote dupBool ∷ []) [] (def (quote dupBool) []) ≡ ([] , True)
  boolCopyAdapterAccepted = refl

  @0 unapprovedCopyAdapterRejected :
    auditCopyArgument (quote dupNat ∷ []) [] (def (quote dupInt) []) ≡ ([] , False)
  unapprovedCopyAdapterRejected = refl

  @0 rawCopyOutsideSplit2Rejected :
    auditTermVec (quote dupInt ∷ []) [] False (def (quote dupInt) []) ≡ ([] , False)
  rawCopyOutsideSplit2Rejected = refl



  isZeroSort : Refl.Sort -> Bool
  isZeroSort (Refl.lit zero) = True
  isZeroSort _               = False

  isSet0Sort : Term -> Bool
  isSet0Sort (agda-sort s) = isZeroSort s
  isSet0Sort _             = False

  mutual
    noOccIn : Name -> Term -> Bool
    noOccIn d (var _ es) = noOccInArgs d es
    noOccIn d (con c es) = not (primQNameEquality d c) && noOccInArgs d es
    noOccIn d (def f es) = not (primQNameEquality d f) && noOccInArgs d es
    noOccIn d (lam _ (Refl.abs _ b)) = noOccIn d b
    noOccIn d (Refl.pi (arg _ a) (Refl.abs _ b)) = noOccIn d a && noOccIn d b
    noOccIn _ (lit _) = True
    noOccIn _ (agda-sort _) = True
    noOccIn _ _ = False

    noOccInArgs : Name -> List (Arg Term) -> Bool
    noOccInArgs _ [] = True
    noOccInArgs d (arg info t ∷ es) =
      if isRuntimeArg info then noOccIn d t && noOccInArgs d es else noOccInArgs d es

    posField : Name -> Term -> Bool
    posField d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then posField d cod
        else noOccIn d dom && posField d cod
    posField _ t = auditValType t

    auditStrictlyPositive : Name -> Refl.Type -> Bool
    auditStrictlyPositive d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then auditStrictlyPositive d cod
        else posField d dom && auditStrictlyPositive d cod
    auditStrictlyPositive _ t = auditValType t

    auditValType : Term -> Bool
    auditValType (var _ es) = auditValTypeArgs es
    auditValType (def d es) = isAllowedRuntimeData d && auditValTypeArgs es
    auditValType (con c es) = isAllowedDataCon c && auditValTypeArgs es
    auditValType (lit _)    = True
    auditValType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
    ... | True  = auditValType c
    ... | False = auditValType d && auditValType c
    auditValType _ = False

    auditValTypeArgs : List (Arg Term) -> Bool
    auditValTypeArgs [] = True
    auditValTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info && not (isUniverseLevelTerm t)
        then auditValType t && auditValTypeArgs es
        else auditValTypeArgs es

    refsValType : Term -> List Name
    refsValType (var _ es) = refsTypeArgs es
    refsValType (def d es) = d ∷ refsTypeArgs es
    refsValType (con c es) = c ∷ refsTypeArgs es
    refsValType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
    ... | True  = refsValType c
    ... | False = appendNames (refsValType d) (refsValType c)
    refsValType _ = []

    refsTypeArgs : List (Arg Term) -> List Name
    refsTypeArgs [] = []
    refsTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info then appendNames (refsValType t) (refsTypeArgs es) else refsTypeArgs es

    refsPolType : Refl.Type -> List Name
    refsPolType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
    ... | True  = refsPolType c
    ... | False = appendNames (refsValType d) (refsPolType c)
    refsPolType (var _ es) = refsTypeArgs es
    refsPolType (def d es) = d ∷ refsTypeArgs es
    refsPolType (con c es) = c ∷ refsTypeArgs es
    refsPolType _          = []

  isSet0DataSig : Refl.Type -> Bool
  isSet0DataSig (agda-sort s) = isZeroSort s
  isSet0DataSig (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
    (isSet0Sort dom || auditValType dom) && isSet0DataSig cod
  isSet0DataSig _ = False

  auditPolType : Refl.Type -> Bool
  auditPolType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
  ... | True  = auditPolType c
  ... | False = auditValType d && auditPolType c
  auditPolType (var _ es) = auditValTypeArgs es
  auditPolType (def d es) = isAllowedRuntimeData d && auditValTypeArgs es
  auditPolType (con c es) = isAllowedDataCon c && auditValTypeArgs es
  auditPolType (lit _)    = True
  auditPolType _          = False

  checkNoMutualSelf : Name -> List Name -> List Name -> Bool
  checkNoMutualSelf _ _ [] = True
  checkNoMutualSelf self stackSeen (r ∷ rs) =
    if (not (primQNameEquality r self)) && nameMember r stackSeen
      then False
      else checkNoMutualSelf self stackSeen rs


  -- A completed helper may be shared; only references into the active path
  -- constitute a mutual-recursion back edge.
  auditSingleFn : List Name -> List Name -> Name -> TC (List Occur × List Name)
  auditSingleFn wl stackSeen fn =
    Refl.withReconstructed True (getDefinition fn)
      >>=TC \ d -> caseDef d
    where
      caseDef : Definition -> TC (List Occur × List Name)
      caseDef (function cs) =
        Refl.withReconstructed True (getType fn)
          >>=TC \ ty ->
            let (occs , affineOK) = auditTopClauses wl (isPrimitiveCopyBoundary fn) cs
                refs = appendNames (refsClauses cs) (refsPolType ty)
                polOK = auditPolType ty
                acycOK = checkNoMutualSelf fn stackSeen refs
                chadOK = nameMember fn wl
            in if not chadOK then
                 typeError (strErr "Iterative-CHAD global whitelist violation: " ∷ strErr (primShowQName fn) ∷ [])
               else if not polOK then
                 typeError (strErr "Bend/QTT live-dead wall violation in " ∷ strErr (primShowQName fn) ∷ [])
               else if not acycOK then
                 typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
               else if not affineOK then
                 typeError (strErr "Affine-use violation in " ∷ strErr (primShowQName fn) ∷ [])
               else returnTC (occs , refs)
      caseDef (data-type _ cs) =
        if not (nameMember fn wl && isAllowedRuntimeData fn)
          then typeError (strErr "Un-whitelisted datatype in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
          else if isAgda2HsErasedConstraint fn
            then returnTC ([] , cs)
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (isSet0DataSig ty)
                  then typeError (strErr "Non-Set0 datatype in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
                  else returnTC ([] , cs)
      caseDef (record-type c _) =
        if not (nameMember fn wl && isAllowedRuntimeData fn)
          then typeError (strErr "Un-whitelisted record in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (isSet0DataSig ty)
                  then typeError (strErr "Non-Set0 record in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
                  else returnTC ([] , c ∷ [])
      caseDef (data-cons d _) =
        if not (nameMember d wl && nameMember fn wl &&
                isAllowedRuntimeData d && isAllowedDataCon fn)
          then typeError (strErr "Un-whitelisted constructor: " ∷ strErr (primShowQName fn) ∷ [])
          else
            Refl.withReconstructed True (getType fn)
              >>=TC \ ty ->
                if not (auditStrictlyPositive d ty)
                  then typeError (strErr "Non-positive or dead-wall constructor: " ∷ strErr (primShowQName fn) ∷ [])
                  -- The constructor's result type necessarily names its
                  -- owning datatype. That edge is already covered by the
                  -- parent data-type audit, not a runtime recursion edge.
                  else returnTC ([] , removeName d (refsPolType ty))
      caseDef axiom =
        if nameMember fn wl && (trustedAxiom fn || trustedType fn || trustedInstance fn)
          then returnTC ([] , [])
          else typeError (strErr "Un-whitelisted axiom in affine runtime closure: " ∷ strErr (primShowQName fn) ∷ [])
      caseDef prim-fun =
        if nameMember fn wl && trustedPrimitive fn
          then returnTC ([] , [])
          else typeError (strErr "Un-whitelisted primitive in affine runtime closure: " ∷ strErr (primShowQName fn) ∷ [])

  -- Each live symbol must be in the canonical whitelist before it is treated
  -- as a completed node. Active ancestors remain distinct from completed DAG
  -- nodes, so shared helpers are accepted while true mutual recursion fails.
  mutual
    auditClosure : Nat -> List Name -> List Name -> List Name -> Name -> Name -> TC (List Name)
    auditClosure zero wl seen ancestors owner fn =
      if not (nameMember fn wl)
        then typeError (strErr "Symbol absent from global runtime whitelist: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
    auditClosure (suc fuel) wl seen ancestors owner fn =
      if not (nameMember fn wl)
        then typeError (strErr "Symbol absent from global runtime whitelist: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName fn) ∷ [])
      else if nameMember fn seen then returnTC seen
      else if isLeafAllowed wl owner fn then returnTC (fn ∷ seen)
      else auditSingleFn wl (fn ∷ ancestors) fn >>=TC \ (_ , refs) ->
        auditRefs fuel wl (fn ∷ seen) fn (fn ∷ ancestors) refs

    auditRefs : Nat -> List Name -> List Name -> Name -> List Name -> List Name -> TC (List Name)
    auditRefs _ _ seen _ _ [] = returnTC seen
    auditRefs zero _ _ _ _ (_ ∷ _) =
      typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
    auditRefs (suc fuel) wl seen owner ancestors (r ∷ rs) =
      if primQNameEquality r owner
        then auditRefs fuel wl seen owner ancestors rs
      else if nameMember r ancestors
        then typeError (strErr "Mutual recursion cycle banned in live runtime: " ∷ strErr (primShowQName r) ∷ [])
      else auditClosure fuel wl seen ancestors owner r >>=TC \ seen′ ->
        auditRefs fuel wl seen′ owner ancestors rs

  collectAndCheck : Nat -> List Name -> List Name -> List Name -> TC (List Name)
  collectAndCheck zero _ _ (_ ∷ _) =
    typeError (strErr "Affine closure traversal exceeded fuel bound" ∷ [])
  collectAndCheck _ _ seen [] = returnTC seen
  collectAndCheck (suc fuel) wl seen (fn ∷ queue) =
    auditClosure fuel wl seen [] fn fn >>=TC \ seen′ ->
      collectAndCheck fuel wl seen′ queue

  checkRewriteList : List Name -> TC ⊤
  checkRewriteList [] = returnTC tt
  checkRewriteList (r ∷ rs) =
    if not (isAllowedRewriteRule r)
      then typeError (strErr "Un-whitelisted rewrite rule: " ∷ strErr (primShowQName r) ∷ [])
      else Refl.withReconstructed True (getType r) >>TC checkRewriteList rs

  checkSmnDdcList : List Name -> TC ⊤
  checkSmnDdcList [] = returnTC tt
  checkSmnDdcList (s ∷ ss) =
    if not (isAllowedSmnDdcSymbol s)
      then typeError (strErr "Un-whitelisted SMN/DDC reflection symbol: " ∷ strErr (primShowQName s) ∷ [])
      else Refl.withReconstructed True (getDefinition s) >>TC
           Refl.withReconstructed True (getType s) >>TC
           checkSmnDdcList ss
  rootCertificatesWith : List Name -> List Name -> TC (List BendFunctionCertificate)
  rootCertificatesWith _ [] = returnTC []
  rootCertificatesWith wl (fn ∷ fns) =
    auditSingleFn wl [] fn >>=TC \ (occs , _) ->
      rootCertificatesWith wl fns >>=TC \ rest ->
        returnTC (mkBendFunctionCertificate fn (mkAffCert occs) ∷ rest)

  rootCertificates : List Name -> TC (List BendFunctionCertificate)
  rootCertificates = rootCertificatesWith (runtimeWhitelist learnerBendManifest)

  macro
    deriveBend : Term -> TC ⊤
    deriveBend hole =
      checkRewriteList (rewriteRules learnerBendManifest) >>TC
      checkSmnDdcList (metatheorySymbols learnerBendManifest) >>TC
      collectAndCheck 4096 (runtimeWhitelist learnerBendManifest) [] (runtimeRoots learnerBendManifest) >>=TC \ closure ->
        collectAndCheck 4096 (chadWhitelist learnerBendManifest) [] (chadRoots learnerBendManifest) >>=TC \ chadClosure ->
        rootCertificates (runtimeRoots learnerBendManifest) >>=TC \ roots ->
        quoteTC roots >>=TC \ qRoots ->
        quoteTC closure >>=TC \ qClosure ->
        quoteTC chadClosure >>=TC \ qChadClosure ->
        quoteTC (rewriteRules learnerBendManifest) >>=TC \ qRewrites ->
        quoteTC (metatheorySymbols learnerBendManifest) >>=TC \ qMetatheory ->
          unify hole
            (con (quote mkBendCertificate)
              (arg (arg-info visible (modality relevant quantity-0)) qRoots ∷
               arg (arg-info visible (modality relevant quantity-0)) qClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qChadClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qRewrites ∷
               arg (arg-info visible (modality relevant quantity-0)) qMetatheory ∷ []))

open ReflectionAudit public

