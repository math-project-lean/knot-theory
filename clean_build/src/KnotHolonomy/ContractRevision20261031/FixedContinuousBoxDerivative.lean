import KnotHolonomy.ContractRevision20261031.FixedContinuousBoxPotential
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
The exact coordinate increments of the preceding fixed-dimensional
potential imply its Frechet derivative by three elementary integral error
bounds. Only continuity of the one-form coefficients is used. This does
not impose C1 regularity on the original unknown. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261031.FixedContinuousBoxDerivative
open FixedContinuousBoxPotential

theorem coordinateBox_isOpen (lo hi : ThreeCoordinates) : IsOpen (coordinateBox lo hi) := by
  have he : coordinateBox lo hi =
      ⋂ i : Fin 3, (fun p : ThreeCoordinates => p i) ⁻¹' Ioo (lo i) (hi i) := by
    ext p
    simp [coordinateBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

def coordinateCovector (u : Fin 3 → ThreeCoordinates → ℝ) (p : ThreeCoordinates) :
    ThreeCoordinates →L[ℝ] ℝ :=
  ∑ i : Fin 3, u i p • ContinuousLinearMap.proj i

private def prefixPoint (p x : ThreeCoordinates) (n : ℕ) : ThreeCoordinates :=
  fun j => if j.val < n then x j else p j

private def segmentPoint (p x : ThreeCoordinates) (i : Fin 3) (t : ℝ) : ThreeCoordinates :=
  update (prefixPoint p x i.val) i t

private theorem segmentPoint_right (p x : ThreeCoordinates) (i : Fin 3) :
    segmentPoint p x i (x i) = prefixPoint p x (i.val+1) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [segmentPoint,prefixPoint]
  · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hiff : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [segmentPoint,prefixPoint,hji,hiff]

private theorem prefixPoint_dist_le (p x : ThreeCoordinates) (n : ℕ) :
    dist (prefixPoint p x n) p ≤ dist x p := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  by_cases h : j.val < n
  · simpa only [prefixPoint,if_pos h] using dist_le_pi_dist x p j
  · simp only [prefixPoint,if_neg h,dist_self]
    exact dist_nonneg

private theorem segmentPoint_dist_le (p x : ThreeCoordinates) (i : Fin 3) (t : ℝ)
    (ht : t ∈ uIcc (p i) (x i)) :
    dist (segmentPoint p x i t) p ≤ dist x p := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  by_cases hji : j = i
  · subst j
    simp only [segmentPoint,update_self]
    have h := Real.dist_left_le_of_mem_uIcc ht
    rw [dist_comm (p i) t,dist_comm (p i) (x i)] at h
    exact h.trans (dist_le_pi_dist x p i)
  · rw [segmentPoint,update_of_ne hji]
    exact (dist_le_pi_dist (prefixPoint p x i.val) p j).trans (prefixPoint_dist_le p x i.val)

/-- The derivative follows directly from three coordinate increments.
No separate partial-derivative regularity theorem is needed. -/
theorem coordinate_increment_hasFDerivAt
    (lo hi : ThreeCoordinates) (f : ThreeCoordinates → ℝ)
    (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi))
    (hinc : ∀ p ∈ coordinateBox lo hi, ∀ (i : Fin 3) (v : ℝ),
      v ∈ Ioo (lo i) (hi i) →
      f (update p i v)-f p = ∫ t in p i..v, u i (update p i t))
    (p : ThreeCoordinates) (hp : p ∈ coordinateBox lo hi) :
    HasFDerivAt f (coordinateCovector u p) p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro epsilon hepsilon
  have heps : 0 < epsilon/3 := div_pos hepsilon (by norm_num)
  have hnearU : ∀ᶠ y in 𝓝 p, y ∈ coordinateBox lo hi :=
    (coordinateBox_isOpen lo hi).mem_nhds hp
  have hnearC : ∀ᶠ y in 𝓝 p, ∀ i : Fin 3, ‖u i y-u i p‖ < epsilon/3 := by
    apply eventually_all.mpr
    intro i
    have hc := (hu i p hp).continuousAt ((coordinateBox_isOpen lo hi).mem_nhds hp)
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hc.eventually (Metric.ball_mem_nhds (u i p) heps)
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp (hnearU.and hnearC)
  filter_upwards [Metric.ball_mem_nhds p hdelta] with x hx
  have hxB : x ∈ coordinateBox lo hi := (hball hx).1
  have hpref (n : ℕ) : prefixPoint p x n ∈ Metric.ball p delta :=
    (prefixPoint_dist_le p x n).trans_lt hx
  have hseg (i : Fin 3) (t : ℝ) (ht : t ∈ uIcc (p i) (x i)) :
      segmentPoint p x i t ∈ Metric.ball p delta :=
    (segmentPoint_dist_le p x i t ht).trans_lt hx
  have hsegment_cont (i : Fin 3) : Continuous (segmentPoint p x i) :=
    continuous_const.update i continuous_id
  have hsegment_int (i : Fin 3) :
      IntervalIntegrable (fun t => u i (segmentPoint p x i t)) volume (p i) (x i) :=
    ((hu i).comp (hsegment_cont i).continuousOn
      (fun t ht => (hball (hseg i t ht)).1)).intervalIntegrable
  let I : Fin 3 → ℝ := fun i => ∫ t in p i..x i, u i (segmentPoint p x i t)
  have hstep (i : Fin 3) :
      f (prefixPoint p x (i.val+1))-f (prefixPoint p x i.val) = I i := by
    have h := hinc (prefixPoint p x i.val) (hball (hpref i.val)).1 i (x i) (hxB i)
    have he : prefixPoint p x i.val i = p i := by simp [prefixPoint]
    change f (segmentPoint p x i (x i))-f (prefixPoint p x i.val) =
      ∫ t in prefixPoint p x i.val i..x i, u i (segmentPoint p x i t) at h
    rw [segmentPoint_right,he] at h
    exact h
  have hzero : prefixPoint p x 0 = p := by ext j; simp [prefixPoint]
  have hthree : prefixPoint p x 3 = x := by
    ext j
    simp only [prefixPoint,if_pos j.isLt]
  have hsum : f x-f p = ∑ i : Fin 3, I i := by
    have h0 := hstep 0
    have h1 := hstep 1
    have h2 := hstep 2
    simp only [Fin.sum_univ_three]
    change f (prefixPoint p x 1)-f (prefixPoint p x 0) = I 0 at h0
    change f (prefixPoint p x 2)-f (prefixPoint p x 1) = I 1 at h1
    change f (prefixPoint p x 3)-f (prefixPoint p x 2) = I 2 at h2
    rw [hzero] at h0
    rw [hthree] at h2
    linarith
  let E : Fin 3 → ℝ := fun i => ∫ t in p i..x i, u i (segmentPoint p x i t)-u i p
  have herr (i : Fin 3) : I i-u i p*(x i-p i) = E i := by
    dsimp only [E]
    rw [intervalIntegral.integral_sub (hsegment_int i) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    dsimp only [I]
    ring
  have hdecomp : f x-f p-coordinateCovector u p (x-p) = ∑ i : Fin 3, E i := by
    rw [hsum]
    simp only [coordinateCovector,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,Pi.sub_apply,smul_eq_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => herr i
  have hbound (i : Fin 3) : ‖E i‖ ≤ (epsilon/3)*‖x-p‖ := by
    have hbi : ‖E i‖ ≤ (epsilon/3)*|x i-p i| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
        ((hball (hseg i t (uIoc_subset_uIcc ht))).2 i).le
    exact hbi.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x-p) i)
      heps.le)
  rw [hdecomp]
  calc
    ‖∑ i : Fin 3, E i‖ ≤ ∑ i : Fin 3, ‖E i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (epsilon/3)*‖x-p‖ := Finset.sum_le_sum fun i _ => hbound i
    _ = epsilon*‖x-p‖ := by simp only [Fin.sum_univ_three]; ring

theorem orderedPotential_hasFDerivAt
    (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi)) (hr : BoxRectangles lo hi u)
    (c : ThreeCoordinates) (hc : c ∈ coordinateBox lo hi)
    (p : ThreeCoordinates) (hp : p ∈ coordinateBox lo hi) :
    HasFDerivAt (orderedPotential u c) (coordinateCovector u p) p :=
  coordinate_increment_hasFDerivAt lo hi (orderedPotential u c) u hu
    (fun x hx i v hv => orderedPotential_coordinate_increment lo hi u hu hr c x hc hx i v hv) p hp

#print axioms coordinateBox_isOpen
#print axioms segmentPoint_right
#print axioms prefixPoint_dist_le
#print axioms segmentPoint_dist_le
#print axioms coordinate_increment_hasFDerivAt
#print axioms orderedPotential_hasFDerivAt
end KnotHolonomy.ContractRevision20261031.FixedContinuousBoxDerivative
end
