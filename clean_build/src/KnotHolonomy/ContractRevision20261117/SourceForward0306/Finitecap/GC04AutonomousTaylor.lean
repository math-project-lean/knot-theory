import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04VariationalIntegral
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- On one convex ball both gradient and quadratic Taylor remainders are
bounded, uniformly in both base points. No a priori error bound is an input. -/
theorem local_quadratic_autonomous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (U : Set E) (hU : IsOpen U) (hs : ∀ p ∈ U, ContDiffAt ℝ ∞ f p)
    (z : E) (hz : z ∈ U) :
    ∃ r > 0, ∃ M > 0, ∃ L ≥ 0, ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      ‖fderiv ℝ f x‖ ≤ M ∧
      ‖f y - f x‖ ≤ M*‖y-x‖ ∧
      ‖f y - f x - (fderiv ℝ f x) (y-x)‖ ≤ L*‖y-x‖^2 := by
  let A := fderiv ℝ f
  have H := hs
  have H' := (H z hz).fderiv_right (m := ∞) (by simp)
  obtain ⟨L,V,hV,hL⟩ := (H'.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
  let M := ‖A z‖ + 1
  have hM : ‖A z‖ < M := by dsimp [M]; linarith
  have hg : {x | ‖A x‖ < M} ∈ 𝓝 z := H'.continuousAt.norm (Iio_mem_nhds hM)
  have hd : U ∈ 𝓝 z := hU.mem_nhds hz
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (inter_mem hg hV))
  have hder (a) (ha : a ∈ Metric.ball z r) := ((H a (hball ha).1).differentiableAt (by simp)).hasFDerivAt
  have hm (a) (ha : a ∈ Metric.ball z r) : ‖A a‖ ≤ M := (hball ha).2.1.le
  refine ⟨r,hr,M,(norm_nonneg _).trans_lt hM,(L : ℝ),L.coe_nonneg,?_⟩
  intro x hx y hy
  refine ⟨hm x hx,(convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun a ha => (hder a ha).hasFDerivWithinAt) hm hx hy,?_⟩
  let S := Metric.ball z r ∩ Metric.closedBall x (dist y x)
  have HC : Convex ℝ S := (convex_ball z r).inter (convex_closedBall _ _)
  have Hx : x ∈ S := ⟨hx,Metric.mem_closedBall_self dist_nonneg⟩
  have Hy : y ∈ S := ⟨hy,Metric.mem_closedBall.mpr le_rfl⟩
  let G := fun a => f a - A x a
  have Hder (a) (ha : a ∈ S) : HasFDerivWithinAt G (A a - A x) S a :=
    ((hder a ha.1).sub (A x).hasFDerivAt).hasFDerivWithinAt
  have bound (a) (ha : a ∈ S) : ‖A a - A x‖ ≤ L * dist y x := by
    have b := hL.dist_le_mul a (hball ha.1).2.2 x (hball hx).2.2
    exact (show ‖A a - A x‖ ≤ L * dist a x from by simpa only [dist_eq_norm] using b).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp ha.2) L.coe_nonneg)
  have t := HC.norm_image_sub_le_of_norm_hasFDerivWithin_le Hder bound Hx Hy
  change ‖f y - f x - A x (y-x)‖ ≤ _
  rw [map_sub,show f y - f x - (A x y - A x x) = G y - G x by dsimp [G]; abel]
  simpa only [dist_eq_norm,pow_two,mul_assoc] using t
#print axioms local_quadratic_autonomous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
