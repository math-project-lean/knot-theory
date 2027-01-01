import I07ConcreteOriginalFrames
import I07SameCoefficientFourier

/-! Actual I07 Fourier application. All frames are produced from the original
geometry inside this module's dependencies. No free frame, rank, smoothness,
operator equality, or coefficient equality premise occurs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators FourierTransform

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteFourierApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalLocalAtlas I07ConcreteOriginalFrames

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance

abbrev realLeading := I07SameCoefficientFourier.realLeading S s hS hphi (fs S s) (ft S s hS)
abbrev realZeroOrder := I07SameCoefficientFourier.realZeroOrder S s hS hphi (fs S s) (ft S s hS)
abbrev leading := I07SameCoefficientFourier.leading S s hS hphi (fs S s) (ft S s hS)
abbrev zeroOrder := I07SameCoefficientFourier.zeroOrder S s hS hphi (fs S s) (ft S s hS)
abbrev principal := I07SameCoefficientFourier.principal S s hS hphi (fs S s) (ft S s hS)
abbrev inverseSymbol := I07SameCoefficientFourier.inverseSymbol S s hS hphi (fs S s) (ft S s hS)
abbrev remainderSymbol := I07SameCoefficientFourier.remainderSymbol S s hS hphi (fs S s) (ft S s hS)
abbrev OpQ := I07SameCoefficientFourier.OpQ S s hS hphi (fs S s) (ft S s hS)
abbrev OpB := I07SameCoefficientFourier.OpB S s hS hphi (fs S s) (ft S s hS)

/-- Full-axis actual native contraction in the SAME matrices later used in p1, q and b. -/
theorem actual_native_matrix_formula
    (u : I07FourierCore.Point 4 → EuclideanSpace ℝ (Fin 12))
    (x : domain S s) (hu : DifferentiableAt ℝ u x.val) :
    I07NativeI06Coefficients.localizedNativeContraction (actual S s hS)
      (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S (delta := S.delta) hphi s) () u x.val =
      (∑ j : Fin 4, Matrix.toEuclideanLin (realLeading S s hS hphi j x.val)
        (fderiv ℝ u x.val (EuclideanSpace.single j 1))) +
      Matrix.toEuclideanLin (realZeroOrder S s hS hphi x.val) (u x.val) := by
  have hc := I07OriginalLocalCoefficientApplication.original_weighted_contraction_coefficients_of_columns
    S s hS (delta := S.delta) hphi (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS)
    () u x (inverse_columns S s hS () x) hu
  exact hc.trans (I07SameCoefficientFourier.actual_differential_matrix_expression
    S s hS hphi (fs S s) (ft S s hS) u x.val)

/-- Positive 2πi symbol built from the preceding literal actual coefficients. -/
theorem actual_principal_formula (x ξ : I07FourierCore.Point 4) :
    principal S s hS hphi x ξ =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
        ∑ j : Fin 4, (ξ j : ℂ) • (realLeading S s hS hphi j x).map Complex.ofReal :=
  I07SameCoefficientFourier.principal_same_coefficients S s hS hphi (fs S s) (ft S s hS) x ξ

theorem actual_inverse_formula (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    inverseSymbol S s hS hphi c x ξ =
      ((I07OriginalCutoffs.originalChi1 S s c x * I07OriginalCutoffs.highFrequency ξ : ℝ) : ℂ) •
        (principal S s hS hphi x ξ)⁻¹ :=
  I07SameCoefficientFourier.inverseSymbol_original_formula S s hS hphi (fs S s) (ft S s hS) c x ξ

/-- Every term in b uses precisely the same actual leading/lower matrices. -/
theorem actual_remainder_formula (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    remainderSymbol S s hS hphi c x ξ =
      (∑ j : Fin 4,
        (realLeading S s hS hphi j x).map Complex.ofReal *
          fderiv ℝ (fun y => inverseSymbol S s hS hphi c y ξ) x
            (EuclideanSpace.single j 1)) +
      (realZeroOrder S s hS hphi x).map Complex.ofReal * inverseSymbol S s hS hphi c x ξ :=
  I07SameCoefficientFourier.remainder_same_coefficients S s hS hphi (fs S s) (ft S s hS) c x ξ

theorem actual_OpQ_formula (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpQ S s hS hphi c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction (inverseSymbol S s hS hphi c x ξ) ((𝓕 u) ξ) :=
  I07SameCoefficientFourier.OpQ_integral S s hS hphi (fs S s) (ft S s hS) c u x

theorem actual_OpB_formula (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpB S s hS hphi c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction (remainderSymbol S s hS hphi c x ξ) ((𝓕 u) ξ) :=
  I07SameCoefficientFourier.OpB_integral S s hS hphi (fs S s) (ft S s hS) c u x

/-- The nested cutoffs are constructed on the original full chart itself. -/
theorem actual_cutoffs_valid (c : domain S s) :
    ContDiff ℝ ∞ (I07OriginalCutoffs.originalChi0 S s c) ∧
    ContDiff ℝ ∞ (I07OriginalCutoffs.originalChi1 S s c) ∧
    ContDiff ℝ ∞ (I07OriginalCutoffs.originalEta S s c) ∧
    HasCompactSupport (I07OriginalCutoffs.originalChi0 S s c) ∧
    HasCompactSupport (I07OriginalCutoffs.originalChi1 S s c) ∧
    HasCompactSupport (I07OriginalCutoffs.originalEta S s c) ∧
    tsupport (I07OriginalCutoffs.originalChi0 S s c) ⊆ domain S s ∧
    tsupport (I07OriginalCutoffs.originalChi1 S s c) ⊆ domain S s ∧
    tsupport (I07OriginalCutoffs.originalEta S s c) ⊆ domain S s := by
  have hs := I07OriginalCutoffs.cutoff_smooth ((atlas S s).domain_open ()) c
  have hc := I07OriginalCutoffs.cutoff_compact ((atlas S s).domain_open ()) c
  have hi := I07OriginalCutoffs.cutoff_support_inside ((atlas S s).domain_open ()) c
  exact ⟨hs.1,hs.2.1,hs.2.2,hc.1,hc.2.1,hc.2.2,hi.1,hi.2.1,hi.2.2⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteFourierApplication
