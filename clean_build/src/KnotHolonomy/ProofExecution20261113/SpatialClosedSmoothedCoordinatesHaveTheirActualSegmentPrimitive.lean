import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialClosedSmoothedCoordinatesHaveTheirActualSegmentPrimitive

def ExpectedWholeB2412 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O W : Set E), IsOpen O → Convex ℝ O → (0 : E) ∈ O →
    IsOpen W → W ⊆ O →
    ∀ (u : E → E) (χ : E → ℝ),
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ O → (∀ x ∈ W, χ x = 1) →
      (∀ x ∈ O, ∀ i j : Fin 3, D i (fun z => u z j) x = D j (fun z => u z i) x) →
      let f := fun x : E =>
        χ x * (∫ t in (0 : ℝ)..1, ∑ i : Fin 3, u (t • x) i * x i)
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport χ ∧
      (∀ x ∈ W, ∀ i : Fin 3, D i f x = u x i) ∧
      ∀ x ∈ W, ∀ i j : Fin 3, D i (D j f) x = D i (fun z => u z j) x

set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Filter Function
open KnotHolonomy.Dots.Development.FlatCorrespondence

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev directional (i : Fin 3) (f : E3 → ℝ) (x : E3) :=
  fderiv ℝ f x (basis3 i)

private def coefficientCovector : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj i)

private theorem coefficient_covector_apply (v w : E3) :
    coefficientCovector v w = ∑ i : Fin 3, v i * w i := by
  simp only [coefficientCovector, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, smul_eq_mul]
  rfl

private theorem coefficient_covector_basis (v : E3) (j : Fin 3) :
    coefficientCovector v (basis3 j) = v j := by
  rw [coefficient_covector_apply, EuclideanSpace.basisFun_apply]
  simp [PiLp.single_apply]

private theorem basis_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L M : E3 →L[ℝ] F} (h : ∀ i : Fin 3, L (basis3 i) = M (basis3 i)) : L = M :=
  ContinuousLinearMap.coe_injective (basis3.toBasis.ext h)

private theorem symmetric_of_basis (B : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (h : ∀ i j : Fin 3, B (basis3 i) (basis3 j) = B (basis3 j) (basis3 i))
    (v w : E3) : B v w = B w v := by
  have hFlip : B = B.flip := basis_ext (fun i => basis_ext (h i))
  exact DFunLike.congr_fun (DFunLike.congr_fun hFlip v) w

private theorem coordinate_fderiv (u : E3 → E3)
    (hu : ContDiff ℝ ∞ u) (x v : E3) (j : Fin 3) :
    fderiv ℝ (coefficientCovector ∘ u) x v (basis3 j) =
      fderiv ℝ (fun z => u z j) x v := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis3 j)
  have hValue : (fun z => u z j) = ev ∘ (coefficientCovector ∘ u) :=
    funext fun z => (coefficient_covector_basis (u z) j).symm
  have hDiff := (coefficientCovector.contDiff.comp hu).differentiable (by simp) x
  rw [hValue]
  exact (DFunLike.congr_fun (ev.hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv v).symm

private theorem segment_coordinate_formula (u : E3 → E3) (x : E3) :
    segmentPrimitive (coefficientCovector ∘ u) 0 x =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, u (t • x) i * x i := by
  rw [segmentPrimitive, curveIntegral_segment]
  simp only [AffineMap.lineMap_apply_module, smul_zero, zero_add, sub_zero,
    comp_apply, coefficient_covector_apply]

set_option maxHeartbeats 3500000 in
theorem spatial_closed_smoothed_coordinates_have_their_actual_segment_primitive :
    ExpectedWholeB2412 := by
  intro O W hO hConv hZero hW hWO u χ hu hχ hχC hχO hOne hClosed
  let f (x : E3) := χ x * (∫ t in (0 : ℝ)..1, ∑ i : Fin 3, u (t • x) i * x i)
  change ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport χ ∧
    (∀ x ∈ W, ∀ i : Fin 3, directional i f x = u x i) ∧
    ∀ x ∈ W, ∀ i j : Fin 3, directional i (directional j f) x = directional i (fun z => u z j) x
  let form := coefficientCovector ∘ u
  let p := segmentPrimitive form 0
  have hForm : ContDiff ℝ ∞ form := coefficientCovector.contDiff.comp hu
  have hSymm (x : E3) (hx : x ∈ O) (v w : E3) :
      fderiv ℝ form x v w = fderiv ℝ form x w v := by
    apply symmetric_of_basis
    intro i j
    change fderiv ℝ (coefficientCovector ∘ u) x (basis3 i) (basis3 j) =
      fderiv ℝ (coefficientCovector ∘ u) x (basis3 j) (basis3 i)
    rw [coordinate_fderiv u hu, coordinate_fderiv u hu]
    exact hClosed x hx i j
  have hpSmooth : ContDiffOn ℝ ∞ p O :=
    segmentPrimitive_contDiffOn hConv hO form hForm.contDiffOn hSymm hZero
  have hpDerivative (x : E3) (hx : x ∈ O) : HasFDerivAt p (form x) x :=
    segmentPrimitive_hasFDerivAt hConv hO form (hForm.differentiable (by simp)).differentiableOn
      hSymm hZero hx
  have hfFormula (x : E3) : f x = χ x * p x := by
    change χ x * (∫ t in (0 : ℝ)..1, ∑ i : Fin 3, u (t • x) i * x i) = χ x * p x
    rw [show p x = _ from segment_coordinate_formula u x]
  have hfZero (x : E3) (hx : x ∉ tsupport χ) : f x = 0 := by
    rw [hfFormula, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hfSupport : tsupport f ⊆ tsupport χ :=
    closure_minimal (Function.support_subset_iff'.mpr hfZero) (isClosed_tsupport χ)
  have hfC : HasCompactSupport f := hχC.of_isClosed_subset (isClosed_tsupport f) hfSupport
  have hSmoothOn : ContDiffOn ℝ ∞ f O :=
    (hχ.contDiffOn.mul hpSmooth).congr (fun x _ => hfFormula x)
  have hfSmooth : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact (hSmoothOn x hx).contDiffAt (hO.mem_nhds hx)
    · have hxC : x ∉ tsupport χ := fun h => hx (hχO h)
      have hNear : f =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxC] with y hy
        exact hfZero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hNear
  have hFirst (x : E3) (hx : x ∈ W) (i : Fin 3) : directional i f x = u x i := by
    have hNear : f =ᶠ[nhds x] p := by
      filter_upwards [hW.mem_nhds hx] with y hy
      rw [hfFormula, hOne y hy, one_mul]
    change fderiv ℝ f x (basis3 i) = u x i
    rw [hNear.fderiv_eq, (hpDerivative x (hWO hx)).fderiv]
    exact coefficient_covector_basis (u x) i
  refine ⟨hfSmooth, hfC, hfSupport, hFirst, ?_⟩
  intro x hx i j
  have hNear : directional j f =ᶠ[nhds x] fun z => u z j := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact hFirst y hy j
  change fderiv ℝ (directional j f) x (basis3 i) = fderiv ℝ (fun z => u z j) x (basis3 i)
  rw [hNear.fderiv_eq]

end KnotHolonomy.ProofExecution20261113.SpatialClosedSmoothedCoordinatesHaveTheirActualSegmentPrimitive
