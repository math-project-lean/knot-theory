import GeometryDensity

/-! Uniform finite-dimensional control by a genuine positive quadratic
energy on a fixed compact set. The estimate is derived from positivity and
compactness, and is used only with the original physical jet energy. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology

namespace P053.CompactQuadraticControl
variable {X W V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

 theorem norm_sq_bound (K : Set X) (hK : IsCompact K) (Q : X → W → ℝ)
    (hQ : ContinuousOn (fun p : X × W => Q p.1 p.2) (K ×ˢ Metric.sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ w : W, w ≠ 0 → 0 < Q x w)
    (hscale : ∀ x ∈ K, ∀ r : ℝ, ∀ w : W, Q x (r • w) = r^2 * Q x w) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ w : W, ‖w‖^2 ≤ c * Q x w := by
  have hcomp : IsCompact (K ×ˢ Metric.sphere (0 : W) 1) := hK.prod (isCompact_sphere 0 1)
  obtain ⟨c,hc,hbound⟩ := hcomp.exists_forall_le' hQ (by
    intro p hp
    apply hpos p.1 hp.1 p.2
    intro hw
    have hh : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
    simp [hw] at hh)
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro x hx w
  by_cases hw : w = 0
  · subst w
    have hzero : Q x 0 = 0 := by simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] using hscale x hx 0 (0 : W)
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),hzero,mul_zero,le_refl]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hu : (‖w‖⁻¹ : ℝ) • w ∈ Metric.sphere (0 : W) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),inv_mul_cancel₀ hn]
    have hl := hbound (x,(‖w‖⁻¹ : ℝ) • w) ⟨hx,hu⟩
    rw [hscale x hx] at hl
    have hl' : c * ‖w‖^2 ≤ Q x w := by
      calc
        _ ≤ ((‖w‖⁻¹)^2 * Q x w) * ‖w‖^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
        _ = Q x w := by field_simp
    calc
      ‖w‖^2 = c⁻¹ * (c * ‖w‖^2) := by rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (inv_nonneg.mpr hc.le)

 theorem operator_energy_bound (K : Set X) (hK : IsCompact K) (Q : X → W → ℝ)
    (hQ : ContinuousOn (fun p : X × W => Q p.1 p.2) (K ×ˢ Metric.sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ w : W, w ≠ 0 → 0 < Q x w)
    (hscale : ∀ x ∈ K, ∀ r : ℝ, ∀ w : W, Q x (r • w) = r^2 * Q x w)
    (T : X → W →L[ℝ] V) (hT : ContinuousOn T K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ w : W, ‖T x w‖^2 ≤ c * Q x w := by
  obtain ⟨c,hc,hcQ⟩ := norm_sq_bound K hK Q hQ hpos hscale
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hT
  let D := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D^2*c,mul_pos (sq_pos_of_pos hD) hc,?_⟩
  intro x hx w
  have hnorm : ‖T x w‖ ≤ D * ‖w‖ :=
    (T x).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_right _ _)) (norm_nonneg _))
  have hQ0 : 0 ≤ Q x w := by
    by_cases hw : w = 0
    · subst w
      have hh := hscale x hx 0 (0 : W)
      simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
      rw [hh]
    · exact (hpos x hx w hw).le
  calc
    ‖T x w‖^2 ≤ (D * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = D^2 * ‖w‖^2 := mul_pow _ _ _
    _ ≤ D^2 * (c * Q x w) := mul_le_mul_of_nonneg_left (hcQ x hx w) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms norm_sq_bound
#print axioms operator_energy_bound
end P053.CompactQuadraticControl
end
