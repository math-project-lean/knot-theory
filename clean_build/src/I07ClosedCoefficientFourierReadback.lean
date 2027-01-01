import I07ConcreteOriginalCoefficients
import I07ConcreteFourierApplication

/-! Final common entry point: the CLOSED original weighted-adjoint coefficients
C and C0 and all Fourier symbols use the same literal matrix columns. No frame,
regularity, coefficient-identification or operator-identification premise is added. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators FourierTransform

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ClosedCoefficientFourierReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalLocalAtlas I07ConcreteOriginalCoefficients I07ConcreteFourierApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions) {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance

/-- The matrix of the CLOSED C_j, with the actual 12-dimensional column indexing. -/
def closedLeadingMatrix (j : Fin 4) (x : I07FourierCore.Point 4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  fun a b => C S s hS hphi () j x (EuclideanSpace.single b 1) a

/-- The matrix of the CLOSED complete C0, including every original lower-order term. -/
def closedZeroMatrix (x : I07FourierCore.Point 4) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun a b => C0 S s hS hphi () x (EuclideanSpace.single b 1) a

local notation "CM" => closedLeadingMatrix S s hS hphi
local notation "C0M" => closedZeroMatrix S s hS hphi
local notation "CC" => I07FourierCore.complexifyCoefficients CM
local notation "CC0" => (fun x => I07FourierCore.complexifyMatrix (C0M x))

theorem same_leading_entry (j : Fin 4) (x : I07FourierCore.Point 4) (a b : Fin 12) :
    realLeading S s hS hphi j x a b =
      C S s hS hphi () j x (EuclideanSpace.single b 1) a := rfl

theorem same_zeroOrder_entry (x : I07FourierCore.Point 4) (a b : Fin 12) :
    realZeroOrder S s hS hphi x a b =
      C0 S s hS hphi () x (EuclideanSpace.single b 1) a := rfl

theorem same_leading_matrix : realLeading S s hS hphi = CM := rfl

theorem same_zeroOrder_matrix : realZeroOrder S s hS hphi = C0M := rfl

/-- A closed full-axis operator application using these very matrices. -/
theorem closed_native_matrix_formula
    (u : I07FourierCore.Point 4 → EuclideanSpace ℝ (Fin 12))
    (x : domain S s) (hu : DifferentiableAt ℝ u x.val) :
    I07NativeI06Coefficients.localizedNativeContraction (I07ConcreteOriginalFrames.actual S s hS)
      (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S (delta := S.delta) hphi s) () u x.val =
      (∑ j : Fin 4, Matrix.toEuclideanLin (CM j x.val)
        (fderiv ℝ u x.val (EuclideanSpace.single j 1))) +
      Matrix.toEuclideanLin (C0M x.val) (u x.val) :=
  actual_native_matrix_formula S s hS hphi u x hu

/-- Positive 2πi, with C_j read directly from the closed physical coefficient body. -/
theorem closed_principal_formula (x ξ : I07FourierCore.Point 4) :
    principal S s hS hphi x ξ =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
        ∑ j : Fin 4, (ξ j : ℂ) • (CM j x).map Complex.ofReal := rfl

theorem closed_inverse_cp3 (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    inverseSymbol S s hS hphi c x ξ =
      I07FourierCore.q CC (I07OriginalCutoffs.originalChi1 S s c)
        I07OriginalCutoffs.highFrequency x ξ := rfl

theorem closed_remainder_cp3 (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    remainderSymbol S s hS hphi c x ξ =
      I07FourierCore.b CC CC0 (I07OriginalCutoffs.originalChi1 S s c)
        I07OriginalCutoffs.highFrequency x ξ := rfl

/-- The same C_j and C0 appear in every term, including the derivative of q. -/
theorem closed_remainder_formula (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    remainderSymbol S s hS hphi c x ξ =
      (∑ j : Fin 4, (CM j x).map Complex.ofReal *
          fderiv ℝ (fun y => inverseSymbol S s hS hphi c y ξ) x (EuclideanSpace.single j 1)) +
      (C0M x).map Complex.ofReal * inverseSymbol S s hS hphi c x ξ := rfl

theorem closed_OpQ_cp3 (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpQ S s hS hphi c u x =
      I07FourierCore.OpQ CC (I07OriginalCutoffs.originalChi1 S s c)
        I07OriginalCutoffs.highFrequency u x := rfl

theorem closed_OpB_cp3 (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpB S s hS hphi c u x =
      I07FourierCore.OpB CC CC0 (I07OriginalCutoffs.originalChi1 S s c)
        I07OriginalCutoffs.highFrequency u x := rfl

/-- Unchanged CP3 Fourier integral, instantiated with the closed original coefficients. -/
theorem closed_OpQ_formula (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpQ S s hS hphi c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction
            (I07FourierCore.q CC (I07OriginalCutoffs.originalChi1 S s c)
              I07OriginalCutoffs.highFrequency x ξ) ((𝓕 u) ξ) :=
  actual_OpQ_formula S s hS hphi c u x

theorem closed_OpB_formula (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpB S s hS hphi c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction
            (I07FourierCore.b CC CC0 (I07OriginalCutoffs.originalChi1 S s c)
              I07OriginalCutoffs.highFrequency x ξ) ((𝓕 u) ξ) :=
  actual_OpB_formula S s hS hphi c u x

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ClosedCoefficientFourierReadback
