import P037DiffeomorphicNativeAtlas
import P037MetricGluing
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
open P037NativeAtlas

section Recoordinate
variable {M E H F : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (I : ModelWithCorners ℝ E H) {m : ℕ} (L : F ≃L[ℝ] NativeE m)
  (f g : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞)

theorem recoordinate_source_subset (z : NativeE m)
    (hz : z ∈ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)).source) :
    L.symm z ∈ (f.symm.trans g).source := by
  change (z ∈ univ ∧ L.symm z ∈ f.target) ∧
    (f.symm (L.symm z) ∈ g.source ∧ g (f.symm (L.symm z)) ∈ univ) at hz
  exact ⟨hz.1.2,hz.2.1⟩

theorem recoordinate_transition_derivative (z : NativeE m)
    (hz : z ∈ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)).source) :
    fderiv ℝ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)) z =
      L.toContinuousLinearMap.comp ((fderiv ℝ (f.symm.trans g) (L.symm z)).comp L.symm.toContinuousLinearMap) := by
  let T := f.symm.trans g
  have hd : DifferentiableAt ℝ T (L.symm z) :=
    (T.contMDiffOn_toFun.contDiffOn.contDiffAt
      (T.open_source.mem_nhds (recoordinate_source_subset I L f g z hz))).differentiableAt (by simp)
  exact (L.hasFDerivAt.comp z (hd.hasFDerivAt.comp z L.symm.hasFDerivAt)).fderiv

theorem recoordinate_transition_det (z : NativeE m)
    (hz : z ∈ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)).source) :
    (fderiv ℝ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)) z).det =
      (fderiv ℝ (f.symm.trans g) (L.symm z)).det := by
  rw [recoordinate_transition_derivative I L f g z hz]
  exact LinearMap.det_conj (fderiv ℝ (f.symm.trans g) (L.symm z)).toLinearMap L.toLinearEquiv

theorem recoordinate_positive (ε δ : F → ℝ)
    (h : ∀ z ∈ (f.symm.trans g).source,
      0 < δ ((f.symm.trans g) z) * (fderiv ℝ (f.symm.trans g) z).det * ε z)
    (z : NativeE m)
    (hz : z ∈ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)).source) :
    0 < δ (L.symm (((recoordinateChart I L f).symm.trans (recoordinateChart I L g)) z)) *
      (fderiv ℝ ((recoordinateChart I L f).symm.trans (recoordinateChart I L g)) z).det * ε (L.symm z) := by
  rw [recoordinate_transition_det I L f g z hz]
  change 0 < δ (L.symm (L ((f.symm.trans g) (L.symm z)))) * _ * _
  rw [L.symm_apply_apply]
  exact h _ (recoordinate_source_subset I L f g z hz)
end Recoordinate

section Restrict
variable {M N E F H G V : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] [ChartedSpace G N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  (P : PartialDiffeomorph I J M N ∞)
  (f g : PartialDiffeomorph J 𝓘(ℝ,V) N V ∞)

theorem precompose_source_subset (z : V)
    (hz : z ∈ ((P.trans f).symm.trans (P.trans g)).source) :
    z ∈ (f.symm.trans g).source := by
  change (z ∈ f.target ∧ f.symm z ∈ P.target) ∧
    (P.symm (f.symm z) ∈ P.source ∧ P (P.symm (f.symm z)) ∈ g.source) at hz
  refine ⟨hz.1.1,?_⟩
  exact (congrArg (fun p : N => p ∈ g.source) (P.right_inv hz.1.2)).mp hz.2.2

theorem precompose_transition_eqOn :
    EqOn ((P.trans f).symm.trans (P.trans g)) (f.symm.trans g)
      ((P.trans f).symm.trans (P.trans g)).source := by
  intro z hz
  have hp : f.symm z ∈ P.target := hz.1.2
  change g (P (P.symm (f.symm z))) = g (f.symm z)
  exact congrArg (fun p : N => g p) (P.right_inv hp)

theorem precompose_transition_derivative (z : V)
    (hz : z ∈ ((P.trans f).symm.trans (P.trans g)).source) :
    fderiv ℝ ((P.trans f).symm.trans (P.trans g)) z = fderiv ℝ (f.symm.trans g) z :=
  (Filter.eventuallyEq_of_mem (((P.trans f).symm.trans (P.trans g)).open_source.mem_nhds hz)
    (precompose_transition_eqOn I J P f g)).fderiv_eq

theorem precompose_positive (ε δ : V → ℝ)
    (h : ∀ z ∈ (f.symm.trans g).source,
      0 < δ ((f.symm.trans g) z) * (fderiv ℝ (f.symm.trans g) z).det * ε z)
    (z : V) (hz : z ∈ ((P.trans f).symm.trans (P.trans g)).source) :
    0 < δ (((P.trans f).symm.trans (P.trans g)) z) *
      (fderiv ℝ ((P.trans f).symm.trans (P.trans g)) z).det * ε z := by
  rw [precompose_transition_eqOn I J P f g hz,precompose_transition_derivative I J P f g z hz]
  exact h _ (precompose_source_subset I J P f g z hz)
end Restrict

section Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (e : OpenPartialHomeomorph E E)
  (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
  (ε δ : E → ℝ)
  (hε : ∀ z ∈ e.source, ε z ^ 2 = 1)
  (hδ : ∀ z ∈ e.target, δ z ^ 2 = 1)
  (hp : ∀ z ∈ e.source, 0 < δ (e z) * (fderiv ℝ e z).det * ε z)

include he he' hε hδ hp in
theorem inverse_positive (w : E) (hw : w ∈ e.target) :
    0 < ε (e.symm w) * (fderiv ℝ e.symm w).det * δ w := by
  let z := e.symm w
  have hz := e.map_target hw
  have hd := (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hd' := (he'.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hf : (e ∘ e.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [e.open_target.mem_nhds hw] with q hq
    exact e.right_inv hq
  have hc := fderiv_comp (𝕜 := ℝ) w hd hd'
  have hh := hf.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id] at hh
  have hcomp : (fderiv ℝ e z).comp (fderiv ℝ e.symm w) = ContinuousLinearMap.id ℝ E := hc.symm.trans hh
  have hdet : (fderiv ℝ e z).det * (fderiv ℝ e.symm w).det = 1 := by
    have h := congrArg (fun L : E →L[ℝ] E => L.toLinearMap.det) hcomp
    change LinearMap.det ((fderiv ℝ e z).toLinearMap.comp (fderiv ℝ e.symm w).toLinearMap) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at h
    rw [LinearMap.det_comp,LinearMap.det_id] at h
    exact h
  have hpositive := hp z hz
  rw [e.right_inv hw] at hpositive
  have hs := hε z hz
  have ht := hδ w hw
  have hprod : (δ w * (fderiv ℝ e z).det * ε z) *
      (ε z * (fderiv ℝ e.symm w).det * δ w) = 1 := by
    calc
      _ = (ε z)^2 * (δ w)^2 * ((fderiv ℝ e z).det * (fderiv ℝ e.symm w).det) := by ring
      _ = 1 := by rw [hs,ht,hdet];norm_num
  by_contra hn
  have hnQ := le_of_not_gt hn
  have hnon := mul_nonpos_of_nonneg_of_nonpos hpositive.le hnQ
  rw [hprod] at hnon
  norm_num at hnon
end Inverse
#print axioms recoordinate_transition_det
#print axioms precompose_positive
#print axioms inverse_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
