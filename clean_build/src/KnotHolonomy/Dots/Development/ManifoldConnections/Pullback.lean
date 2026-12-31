import KnotHolonomy.Dots.Development.GaugeGeometry.GaugeCurvature
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Actual local coordinate pullback of the existing matrix connection forms

The form type and curvature are the existing GaugeGeometry definitions.
Pullback uses the actual Fréchet derivative of the coordinate map. Curvature
naturality is proved under pointwise C¹/C² hypotheses, so the theorem applies
to genuine chart transitions defined smoothly only on open overlaps.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pull back the existing actual form by the actual derivative of the coordinate map. -/
def pullbackForm (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p : E) : E →L[ℝ] Matrix2 :=
  (A (φ p)).comp (fderiv ℝ φ p)

@[simp] theorem pullbackForm_apply (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p u : E) :
    pullbackForm φ A p u = A (φ p) (fderiv ℝ φ p u) := rfl

/-- Pointwise differentiability of pullback; no global regularity is assumed. -/
theorem pullbackForm_differentiableAt (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p : E)
    (hA : DifferentiableAt ℝ A (φ p)) (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (pullbackForm φ A) p := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hD := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hA.comp p hφd).clm_comp hD

/-- The actual derivative of pullback has its chain-rule and Hessian terms. -/
theorem pullbackForm_fderiv_apply (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p u w : E)
    (hA : DifferentiableAt ℝ A (φ p)) (hφ : ContDiffAt ℝ 2 φ p) :
    (fderiv ℝ (pullbackForm φ A) p u) w =
      (fderiv ℝ A (φ p) (fderiv ℝ φ p u)) (fderiv ℝ φ p w) +
        A (φ p) ((fderiv ℝ (fderiv ℝ φ) p u) w) := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hD := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : DifferentiableAt ℝ (fun q => A (φ q)) p := hA.comp p hφd
  have hchain : fderiv ℝ (fun q => A (φ q)) p =
      (fderiv ℝ A (φ p)).comp (fderiv ℝ φ p) := fderiv_comp p hA hφd
  change (fderiv ℝ (fun q => (A (φ q)).comp (fderiv ℝ φ q)) p u) w = _
  rw [fderiv_clm_comp hcomp hD, hchain]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, add_apply]
  exact add_comm _ _

/-- Genuine pointwise curvature naturality, with C² only at the chosen point.
Both curvatures are the already existing `matrixFormCurvature`. -/
theorem matrixFormCurvature_pullback (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p u w : E)
    (hA : DifferentiableAt ℝ A (φ p)) (hφ : ContDiffAt ℝ 2 φ p) :
    matrixFormCurvature (pullbackForm φ A) p u w =
      matrixFormCurvature A (φ p) (fderiv ℝ φ p u) (fderiv ℝ φ p w) := by
  have hsym : (fderiv ℝ (fderiv ℝ φ) p u) w = (fderiv ℝ (fderiv ℝ φ) p w) u :=
    (hφ.isSymmSndFDerivAt (by norm_num)).eq u w
  simp only [matrixFormCurvature, pullbackForm_fderiv_apply φ A _ _ _ hA hφ,
    pullbackForm_apply]
  rw [hsym]
  abel

/-- The same exact formula on genuine open coordinate domains. -/
theorem matrixFormCurvature_pullback_on_open (φ : E → F) (A : F → F →L[ℝ] Matrix2)
    {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t) (hmap : MapsTo φ s t)
    (hA : DifferentiableOn ℝ A t) (hφ : ContDiffOn ℝ 2 φ s) {p : E}
    (hp : p ∈ s) (u w : E) :
    matrixFormCurvature (pullbackForm φ A) p u w =
      matrixFormCurvature A (φ p) (fderiv ℝ φ p u) (fderiv ℝ φ p w) :=
  matrixFormCurvature_pullback φ A p u w
    ((hA (φ p) (hmap hp)).differentiableAt (ht.mem_nhds (hmap hp)))
    ((hφ p hp).contDiffAt (hs.mem_nhds hp))

/-- Pullback is functorial wherever both coordinate maps are actually differentiable. -/
theorem pullbackForm_comp (φ : E → F) (ψ : F → G) (A : G → G →L[ℝ] Matrix2) (p : E)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ (φ p)) :
    pullbackForm (ψ ∘ φ) A p = pullbackForm φ (pullbackForm ψ A) p := by
  simp only [pullbackForm, Function.comp_apply, fderiv_comp p hψ hφ,
    ContinuousLinearMap.comp_assoc]

@[simp] theorem pullbackForm_id (A : E → E →L[ℝ] Matrix2) : pullbackForm id A = A := by
  funext p
  simp [pullbackForm]

/-- Existing curvature depends only on the actual germ of a form. -/
theorem matrixFormCurvature_congr_of_eventuallyEq {A B : E → E →L[ℝ] Matrix2} {p : E}
    (h : A =ᶠ[𝓝 p] B) (u w : E) :
    matrixFormCurvature A p u w = matrixFormCurvature B p u w := by
  simp only [matrixFormCurvature, h.fderiv_eq, h.eq_of_nhds]

/-- Pointwise su(2) range pulls back without an additional derivative assumption. -/
theorem pullbackForm_mem_su2 (φ : E → F) (A : F → F →L[ℝ] Matrix2) (p u : E)
    (hA : ∀ v : F, A (φ p) v ∈ su2) : pullbackForm φ A p u ∈ su2 :=
  hA (fderiv ℝ φ p u)

end KnotHolonomy.Dots.Development.ManifoldConnections
