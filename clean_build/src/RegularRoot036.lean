import SurfaceSplit036

noncomputable section

open Set
open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def jacSign (f : Axis2 → Axis2) (p : Axis2) : ℝ :=
  if 0 < (fderiv ℝ f p).det then 1 else -1

private theorem determinant_sign_germ (f : Axis2 → Axis2) (z : Axis2)
    (hc : ContinuousAt (fun x => (fderiv ℝ f x).det) z)
    (h₀ : (fderiv ℝ f z).det ≠ 0) :
    ∀ᶠ x in 𝓝 z, (fderiv ℝ f x).det = jacSign f z * |(fderiv ℝ f x).det| := by
  let q := fun x : Axis2 => (fderiv ℝ f x).det
  by_cases hp : 0 < q z
  · have hPos : ∀ᶠ x in 𝓝 z, q x ∈ Ioi (0 : ℝ) :=
      hc.tendsto.eventually (isOpen_Ioi.eventually_mem (show q z ∈ Ioi (0 : ℝ) from hp))
    filter_upwards [hPos] with x hx
    change q x = (if 0 < q z then (1 : ℝ) else -1) * |q x|
    rw [if_pos hp, abs_of_pos (show 0 < q x from hx), one_mul]
  · have hn : q z < 0 := lt_of_le_of_ne (le_of_not_gt hp) h₀
    have hNeg : ∀ᶠ x in 𝓝 z, q x ∈ Iio (0 : ℝ) :=
      hc.tendsto.eventually (isOpen_Iio.eventually_mem (show q z ∈ Iio (0 : ℝ) from hn))
    filter_upwards [hNeg] with x hx
    change q x = (if 0 < q z then (1 : ℝ) else -1) * |q x|
    rw [if_neg hp, abs_of_neg (show q x < 0 from hx), neg_one_mul, neg_neg]

theorem regular_root_chart {U : Set Axis2} {f : Axis2 → Axis2} {z : Axis2}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (hd : Function.Bijective (fderiv ℝ f z)) :
    ∃ e : OpenPartialHomeomorph Axis2 Axis2, z ∈ e.source ∧ e.source ⊆ U ∧
      (∀ x ∈ e.source, e x = f x) ∧
      (∀ x ∈ e.source, (fderiv ℝ f x).det = jacSign f z * |(fderiv ℝ f x).det|) := by
  let L : Axis2 ≃L[ℝ] Axis2 :=
    (LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap hd).toContinuousLinearEquiv
  have hzDiff : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hu.mem_nhds hz)
  have hStrict : HasStrictFDerivAt f L.toContinuousLinearMap z := by
    change HasStrictFDerivAt f (fderiv ℝ f z) z
    exact hzDiff.hasStrictFDerivAt (by simp)
  have hNonzero : (fderiv ℝ f z).det ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have hDet : Continuous (fun A : Axis2 →L[ℝ] Axis2 => A.det) :=
    ContinuousLinearMap.continuous_det
  have hc : ContinuousAt (fun x => (fderiv ℝ f x).det) z :=
    hDet.continuousAt.comp (hzDiff.continuousAt_fderiv (by simp))
  let V := U ∩ {x | (fderiv ℝ f x).det = jacSign f z * |(fderiv ℝ f x).det|}
  have hV : V ∈ 𝓝 z := inter_mem (hu.mem_nhds hz) (determinant_sign_germ f z hc hNonzero)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hV
  let e₀ := hStrict.toOpenPartialHomeomorph f
  let e := e₀.restrOpen (Metric.ball z r) Metric.isOpen_ball
  have hSrc : e.source = e₀.source ∩ Metric.ball z r := rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [hSrc]
    exact ⟨hStrict.mem_toOpenPartialHomeomorph_source, Metric.mem_ball_self hr⟩
  · intro x hx
    rw [hSrc] at hx
    exact (hBall hx.2).1
  · intro x _
    change e₀ x = f x
    exact congrFun hStrict.toOpenPartialHomeomorph_coe x
  · intro x hx
    rw [hSrc] at hx
    exact (hBall hx.2).2

theorem localize_root {U : Set Axis2} {f : Axis2 → Axis2} {z : Axis2}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (hd : Function.Bijective (fderiv ℝ f z)) :
    ∃ χ : Axis2 → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 z] (fun _ => 1) ∧
      ∃ e : OpenPartialHomeomorph Axis2 Axis2, z ∈ e.source ∧ e.source ⊆ U ∧
        tsupport χ ⊆ e.source ∧ (∀ x ∈ e.source, e x = f x) ∧
        (∀ x ∈ e.source, (fderiv ℝ f x).det = jacSign f z * |(fderiv ℝ f x).det|) := by
  obtain ⟨e, hez, heU, hEq, hSign⟩ := regular_root_chart hu hf hz hd
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hez)
  let χ : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hSupport : tsupport (χ : Axis2 → ℝ) ⊆ e.source := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show χ.rOut < r by
      change r / 2 < r
      linarith)).trans hBall
  exact ⟨χ, χ.continuous, χ.hasCompactSupport, χ.eventuallyEq_one, e, hez, heU, hSupport, hEq, hSign⟩

#print axioms jacSign
#print axioms regular_root_chart
#print axioms localize_root

end Knot036.Chart

end

