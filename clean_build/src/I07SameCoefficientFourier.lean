import I07OriginalPhysicalDensityWeightApplication
import I07OriginalCutoffs
import I07FourierCore

/-! CP3 Fourier symbols built from exactly the CP5 matrices on the original
full uniformizer. The only frame parameters here have the actual ranks 12 and
12; the closed original frame producer is supplied by the separate application.
No inverse estimate, composition law, or distribution extension is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators FourierTransform

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameCoefficientFourier

/-- Column readout recovers the entire real continuous linear map. -/
theorem matrix_columns_apply {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (fun a b => L (EuclideanSpace.single b 1) a) u = L u := by
  have he : (fun a b => L (EuclideanSpace.single b 1) a) =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis L.toLinearMap := by
    ext a b
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [he, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport
open I07OriginalLocalAtlas I07OriginalLocalCoefficientApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (sourceFrame : ∀ i, ∀ _x : (atlas S s).domain i,
    NativeOrdered 4 1 AdjointModel ≃L[ℝ] EuclideanSpace ℝ (Fin 12))
  (targetFrame : ∀ i, ∀ x : (atlas S s).domain i,
    genuineTargetFibre (I07OriginalLocalHodge.hodge S s hS)
      (I07OriginalLocalMetric.metric S s hS) (I07OriginalLocalAdjoint.adjoint S s) i x
      ≃L[ℝ] EuclideanSpace ℝ (Fin 12))

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance

local notation "D" => actualI06 S s hS (fun _ => 12) (fun _ => 12) sourceFrame targetFrame
local notation "w" => I07OriginalLocalWeight.originalWeight S (delta := S.delta) hphi s

/-- SAME actual principal matrices, with no rebinding or frozen substitution. -/
def realLeading (j : Fin 4) (x : I07FourierCore.Point 4) : Matrix (Fin 12) (Fin 12) ℝ :=
  I07NativeI06Coefficients.leadingMatrix D w () j x

/-- SAME complete actual lower matrix, retaining inverse-frame, weight and density derivatives. -/
def realZeroOrder (x : I07FourierCore.Point 4) : Matrix (Fin 12) (Fin 12) ℝ :=
  I07NativeI06Coefficients.zeroOrderMatrix D (referenceConnection S s hS) w () x

def leading : Fin 4 → I07FourierCore.Point 4 → I07FourierCore.Mat 12 :=
  I07FourierCore.complexifyCoefficients (realLeading S s hS hphi sourceFrame targetFrame)

def zeroOrder (x : I07FourierCore.Point 4) : I07FourierCore.Mat 12 :=
  I07FourierCore.complexifyMatrix (realZeroOrder S s hS hphi sourceFrame targetFrame x)

local notation "C" => leading S s hS hphi sourceFrame targetFrame
local notation "C₀" => zeroOrder S s hS hphi sourceFrame targetFrame

def principal (x ξ : I07FourierCore.Point 4) : I07FourierCore.Mat 12 :=
  I07FourierCore.p1dag C x ξ

def inverseSymbol (c : domain S s) (x ξ : I07FourierCore.Point 4) : I07FourierCore.Mat 12 :=
  I07FourierCore.q C (I07OriginalCutoffs.originalChi1 S s c) I07OriginalCutoffs.highFrequency x ξ

def remainderSymbol (c : domain S s) (x ξ : I07FourierCore.Point 4) : I07FourierCore.Mat 12 :=
  I07FourierCore.b C C₀ (I07OriginalCutoffs.originalChi1 S s c) I07OriginalCutoffs.highFrequency x ξ

def OpQ (c : domain S s) (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) : I07FourierCore.Fibre 12 :=
  I07FourierCore.OpQ C (I07OriginalCutoffs.originalChi1 S s c) I07OriginalCutoffs.highFrequency u x

def OpB (c : domain S s) (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) : I07FourierCore.Fibre 12 :=
  I07FourierCore.OpB C C₀ (I07OriginalCutoffs.originalChi1 S s c) I07OriginalCutoffs.highFrequency u x

/-- Exact connection from the CP5 continuous-linear-map expression to these finite matrices. -/
theorem actual_differential_matrix_expression
    (u : I07FourierCore.Point 4 → EuclideanSpace ℝ (Fin 12)) (x : I07FourierCore.Point 4) :
    differential (I07NativeI06Coefficients.leading D w ())
      (I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS) w ()) u x =
      (∑ j : Fin 4, Matrix.toEuclideanLin (realLeading S s hS hphi sourceFrame targetFrame j x)
        (fderiv ℝ u x (EuclideanSpace.single j 1))) +
      Matrix.toEuclideanLin (realZeroOrder S s hS hphi sourceFrame targetFrame x) (u x) := by
  unfold differential
  apply congrArg₂ (fun a b => a + b)
  · apply Finset.sum_congr rfl
    intro j hj
    exact (matrix_columns_apply (I07NativeI06Coefficients.leading D w () j x)
      (fderiv ℝ u x (EuclideanSpace.single j 1))).symm
  · exact (matrix_columns_apply
      (I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS) w () x) (u x)).symm

/-- The sign and 2π normalization are literally those of unchanged CP3. -/
theorem principal_same_coefficients (x ξ : I07FourierCore.Point 4) :
    principal S s hS hphi sourceFrame targetFrame x ξ =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
        ∑ j : Fin 4, (ξ j : ℂ) •
          (realLeading S s hS hphi sourceFrame targetFrame j x).map Complex.ofReal := rfl

theorem inverseSymbol_original_formula (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    inverseSymbol S s hS hphi sourceFrame targetFrame c x ξ =
      ((I07OriginalCutoffs.originalChi1 S s c x * I07OriginalCutoffs.highFrequency ξ : ℝ) : ℂ) •
        (principal S s hS hphi sourceFrame targetFrame x ξ)⁻¹ :=
  I07FourierCore.q_eq_original_formula C _ _ x ξ

theorem remainder_same_coefficients (c : domain S s) (x ξ : I07FourierCore.Point 4) :
    remainderSymbol S s hS hphi sourceFrame targetFrame c x ξ =
      (∑ j : Fin 4,
        (realLeading S s hS hphi sourceFrame targetFrame j x).map Complex.ofReal *
          fderiv ℝ (fun y => inverseSymbol S s hS hphi sourceFrame targetFrame c y ξ) x
            (EuclideanSpace.single j 1)) +
      (realZeroOrder S s hS hphi sourceFrame targetFrame x).map Complex.ofReal *
        inverseSymbol S s hS hphi sourceFrame targetFrame c x ξ := rfl

theorem inverseSymbol_zero_frequency (c : domain S s) (x : I07FourierCore.Point 4) :
    inverseSymbol S s hS hphi sourceFrame targetFrame c x 0 = 0 :=
  I07FourierCore.q_at_zero C _ _ x

theorem inverseSymbol_zero_where_cutoff_zero (c : domain S s) (x ξ : I07FourierCore.Point 4)
    (hr : I07OriginalCutoffs.highFrequency ξ = 0) :
    inverseSymbol S s hS hphi sourceFrame targetFrame c x ξ = 0 :=
  I07FourierCore.q_of_frequency_cutoff_zero C _ _ x ξ hr

theorem remainder_zero_where_cutoff_zero (c : domain S s) (x ξ : I07FourierCore.Point 4)
    (hr : I07OriginalCutoffs.highFrequency ξ = 0) :
    remainderSymbol S s hS hphi sourceFrame targetFrame c x ξ = 0 :=
  I07FourierCore.b_of_frequency_cutoff_zero C C₀ _ _ x ξ hr

theorem inverseSymbol_zero_outside_chart (c : domain S s) (x ξ : I07FourierCore.Point 4)
    (hx : x ∉ domain S s) : inverseSymbol S s hS hphi sourceFrame targetFrame c x ξ = 0 := by
  apply I07FourierCore.q_of_spatial_cutoff_zero C _ _ x ξ
  have hs := (I07OriginalCutoffs.cutoff_support_inside ((atlas S s).domain_open ()) c).2.1
  have hn : x ∉ tsupport (I07OriginalCutoffs.originalChi1 S s c) := fun h => hx (hs h)
  exact image_eq_zero_of_notMem_tsupport hn

/-- Original negative Fourier / positive inverse convention, with the same q. -/
theorem OpQ_integral (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpQ S s hS hphi sourceFrame targetFrame c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction (inverseSymbol S s hS hphi sourceFrame targetFrame c x ξ)
            ((𝓕 u) ξ) := by
  unfold OpQ
  rw [I07FourierCore.OpQ_readback]
  simp only [I07FourierCore.fourierInput_eq_schwartzFourier]
  rfl

theorem OpB_integral (c : domain S s)
    (u : SchwartzMap (I07FourierCore.Point 4) (I07FourierCore.Fibre 12))
    (x : I07FourierCore.Point 4) :
    OpB S s hS hphi sourceFrame targetFrame c u x =
      ∫ ξ : I07FourierCore.Point 4,
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          I07FourierCore.matrixAction (remainderSymbol S s hS hphi sourceFrame targetFrame c x ξ)
            ((𝓕 u) ξ) := by
  unfold OpB
  rw [I07FourierCore.OpB_readback]
  simp only [I07FourierCore.fourierInput_eq_schwartzFourier]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameCoefficientFourier
