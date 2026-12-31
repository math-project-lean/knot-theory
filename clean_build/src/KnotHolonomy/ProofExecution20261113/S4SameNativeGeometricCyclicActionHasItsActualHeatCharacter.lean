import KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatHasItsActualGeometricCyclicAction
import KnotHolonomy.ProofExecution20261113.S4SameNativeGeometricCyclicActionActualHeatCharacterWholeType

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

open scoped _root_.Topology

/-- Real scalar multiplication on the original complex block endomorphisms is
continuous by restriction of the complex scalar action. -/
local instance b2454ProofContinuousRealSMulComplexBlockEndomorphisms
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] :
    ContinuousSMul ℝ (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) := by
  constructor
  change Continuous (fun z : ℝ × (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) =>
    (z.1 : ℂ) • z.2)
  exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeGeometricCyclicActionHasItsActualHeatCharacter

universe u v w

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open _root_.KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles (NativePlus NativeMinus)
open _root_.KnotHolonomy.ProofExecution20261113.S4RoundL2Projection (roundL2FieldOperator)
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open scoped NNReal

def ExpectedWholeB2454 : Prop :=
  FactoredWholeB2454.{u,v}

private theorem independentWholeB2454_eq :
    IndependentWholeB2454.{u,v} = ExpectedWholeB2454.{u,v} :=
  b2454_independent_whole_eq_factored.{u,v}

private theorem mapAnd2 {P1 P2 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ A) → (P1 ∧ P2 ∧ B) :=
  And.imp_right (And.imp_right f)

private theorem mapAnd3 {P1 P2 P3 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right f))

private theorem mapAnd4 {P1 P2 P3 P4 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))

private theorem mapAnd5 {P1 P2 P3 P4 P5 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))

private theorem mapAnd6 {P1 P2 P3 P4 P5 P6 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))

private theorem mapAnd9 {P1 P2 P3 P4 P5 P6 P7 P8 P9 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))))))

private theorem mapAnd10 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))

private theorem mapAnd11 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))))))))

private theorem mapAnd13 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f))))))))))))

private theorem mapAnd14 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))))))

private theorem mapAnd18 {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 A B : Prop} (f : A → B) :
    (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ A) → (P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ B) :=
  And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right f)))))))))))))))))

private theorem mapExists2
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {A B : ∀ (x1 : X1) (_x2 : X2 x1), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1), A x1 x2 → B x1 x2) :
    (∃ x1 x2, A x1 x2) → (∃ x1 x2, B x1 x2) :=
  Exists.imp (fun x1 => Exists.imp (f x1))

private theorem mapExists3
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2), A x1 x2 x3 → B x1 x2 x3) :
    (∃ x1 x2 x3, A x1 x2 x3) → (∃ x1 x2 x3, B x1 x2 x3) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (f x1 x2)))

private theorem mapExists4
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3), A x1 x2 x3 x4 → B x1 x2 x3 x4) :
    (∃ x1 x2 x3 x4, A x1 x2 x3 x4) → (∃ x1 x2 x3 x4, B x1 x2 x3 x4) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (f x1 x2 x3))))

private theorem mapExists6
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {X5 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Sort*}
    {X6 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (_x5 : X5 x1 x2 x3 x4), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (_x6 : X6 x1 x2 x3 x4 x5), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5), A x1 x2 x3 x4 x5 x6 → B x1 x2 x3 x4 x5 x6) :
    (∃ x1 x2 x3 x4 x5 x6, A x1 x2 x3 x4 x5 x6) → (∃ x1 x2 x3 x4 x5 x6, B x1 x2 x3 x4 x5 x6) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (fun x4 => Exists.imp (fun x5 => Exists.imp (f x1 x2 x3 x4 x5))))))

private theorem mapExists9
    {X1 : Sort*}
    {X2 : ∀ (_x1 : X1), Sort*}
    {X3 : ∀ (x1 : X1) (_x2 : X2 x1), Sort*}
    {X4 : ∀ (x1 : X1) (x2 : X2 x1) (_x3 : X3 x1 x2), Sort*}
    {X5 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (_x4 : X4 x1 x2 x3), Sort*}
    {X6 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (_x5 : X5 x1 x2 x3 x4), Sort*}
    {X7 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (_x6 : X6 x1 x2 x3 x4 x5), Sort*}
    {X8 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (_x7 : X7 x1 x2 x3 x4 x5 x6), Sort*}
    {X9 : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (_x8 : X8 x1 x2 x3 x4 x5 x6 x7), Sort*}
    {A B : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (x8 : X8 x1 x2 x3 x4 x5 x6 x7) (_x9 : X9 x1 x2 x3 x4 x5 x6 x7 x8), Prop}
    (f : ∀ (x1 : X1) (x2 : X2 x1) (x3 : X3 x1 x2) (x4 : X4 x1 x2 x3) (x5 : X5 x1 x2 x3 x4) (x6 : X6 x1 x2 x3 x4 x5) (x7 : X7 x1 x2 x3 x4 x5 x6) (x8 : X8 x1 x2 x3 x4 x5 x6 x7) (x9 : X9 x1 x2 x3 x4 x5 x6 x7 x8), A x1 x2 x3 x4 x5 x6 x7 x8 x9 → B x1 x2 x3 x4 x5 x6 x7 x8 x9) :
    (∃ x1 x2 x3 x4 x5 x6 x7 x8 x9, A x1 x2 x3 x4 x5 x6 x7 x8 x9) → (∃ x1 x2 x3 x4 x5 x6 x7 x8 x9, B x1 x2 x3 x4 x5 x6 x7 x8 x9) :=
  Exists.imp (fun x1 => Exists.imp (fun x2 => Exists.imp (fun x3 => Exists.imp (fun x4 => Exists.imp (fun x5 => Exists.imp (fun x6 => Exists.imp (fun x7 => Exists.imp (fun x8 => Exists.imp (f x1 x2 x3 x4 x5 x6 x7 x8)))))))))

private theorem mapAndUsingLeft {P A B : Prop} (f : P → A → B) : P ∧ A → P ∧ B :=
  fun h => ⟨h.1, f h.1 h.2⟩

set_option maxHeartbeats 15000000 in
private theorem transportActualB2452 (withActualGeometry : S4SameNativeRoundASDHeatHasItsActualGeometricCyclicAction.ExpectedWholeB2452.{u,v}) :
    ExpectedWholeB2454.{u,v} := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric hASD order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F₀ TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
  have hCombined :=
    @withActualGeometry
      E A hA hComplex hMetric hASD order hOrder d liftPlus liftMinus hTotal hCovariance
      hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
  intro VP VM SP SM JP JM DP DM μ X
  refine mapExists9 ?_ hCombined
  intro n gSP gSM gJP gJM iSP iSM iJP iJM hMeasured
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : NormedAddCommGroup JP := gJP
  letI : NormedAddCommGroup JM := gJM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  letI : InnerProductSpace ℂ JP := iJP
  letI : InnerProductSpace ℂ JM := iJM
  refine mapAnd4 ?_ hMeasured
  intro hMeasurements
  refine mapExists6 ?_ hMeasurements
  intro IP IM encP encM evP evM hMeasurements
  refine mapAnd18 ?_ hMeasurements
  intro hContraction
  refine mapExists2 ?_ hContraction
  intro CP CM hContraction
  refine mapAnd4 ?_ hContraction
  intro hOperators
  refine mapExists4 ?_ hOperators
  intro FP FM TP TM hOperators
  refine mapAnd14 ?_ hOperators
  intro hInclusion
  refine mapExists2 ?_ hInclusion
  intro iP iM hInclusion
  refine mapAnd10 ?_ hInclusion
  intro hAdjointFredholm
  refine mapExists2 ?_ hAdjointFredholm
  intro completeP completeM hAdjointFredholm
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  refine mapAnd3 ?_ hAdjointFredholm
  intro hBlock
  refine mapExists3 ?_ hBlock
  intro D i AF hBlock
  refine mapAnd6 ?_ hBlock
  intro hRemainder
  refine mapAndUsingLeft ?_ hRemainder
  intro hSmoothCore hRemainder
  refine mapAnd2 ?_ hRemainder
  intro hGraphAndResolvents
  refine Exists.imp ?_ hGraphAndResolvents
  intro e hGraphAndResolvents
  refine mapAnd4 ?_ hGraphAndResolvents
  intro hSpectral
  refine mapExists4 ?_ hSpectral
  intro SPlus SMinus RPlus RMinus hSpectral
  refine mapAnd11 ?_ hSpectral
  intro hSpectral
  refine mapAnd2 ?_ hSpectral
  intro hSpectral
  refine mapExists2 ?_ hSpectral
  intro b ev hCount
  refine And.imp_right ?_ hCount
  intro hCount
  refine mapExists4 ?_ hCount
  intro nAtlas C₀ Ccount approx hCount
  refine mapAnd9 ?_ hCount
  intro hHeat
  refine mapExists2 ?_ hHeat
  intro P HT hHeat
  refine mapAnd13 ?_ hHeat
  intro hTrace
  refine Exists.imp ?_ hTrace
  intro Pker hTrace
  refine mapAnd4 ?_ hTrace
  intro hPaired
  refine Exists.imp ?_ hPaired
  intro Γ hPaired
  refine mapAnd5 ?_ hPaired
  intro hPaired
  refine attachPairedTail D Γ b ev HT Pker _ ?_ hPaired.2
  intro Vminus finiteMinus hCyclicCharacter
  exact @attachCharacterToActualGeometry.{u,v,0} E order hOrder liftPlus liftMinus
    gSP gSM iSP iSM D _ _ b ev HT Γ Vminus finiteMinus hSmoothCore hPaired.1 hCyclicCharacter

theorem the_same_native_geometric_cyclic_action_has_its_actual_heat_character : ExpectedWholeB2454.{u,v} :=
  transportActualB2452.{u,v} S4SameNativeRoundASDHeatHasItsActualGeometricCyclicAction.the_same_native_round_asd_heat_has_its_actual_geometric_cyclic_action.{u,v}


end KnotHolonomy.ProofExecution20261113.S4SameNativeGeometricCyclicActionHasItsActualHeatCharacter
