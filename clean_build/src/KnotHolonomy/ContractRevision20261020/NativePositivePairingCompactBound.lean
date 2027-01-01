import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A compact positive bilinear-family estimate in the literal standard
four-dimensional Euclidean space. It is independent of all original
metric, bundle, chart and cover definitions. -/
noncomputable section
open Set Function
open scoped Topology
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds

theorem continuousPositivePairing_compact_lower_bound
    (B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (hB : Continuous B)
    (hpos : ∀ z u, u ≠ 0 → 0 < B z u u)
    (C : Set (EuclideanSpace ℝ (Fin 4))) (hC : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ C, ∀ u : EuclideanSpace ℝ (Fin 4), c * ‖u‖ ^ 2 ≤ B z u u := by
  by_cases hne : C.Nonempty
  · let S : Set (EuclideanSpace ℝ (Fin 4)) := Metric.sphere 0 1
    have hS : IsCompact S := isCompact_sphere _ _
    have hprod : (C ×ˢ S).Nonempty := by
      obtain ⟨z,hz⟩ := hne
      refine ⟨(z,EuclideanSpace.basisFun (Fin 4) ℝ 0),hz,?_⟩
      simp [S, Metric.mem_sphere, dist_zero_right]
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => B p.1 p.2 p.2) (C ×ˢ S) :=
      (((hB.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).continuousOn
    obtain ⟨p,hp,hmin⟩ := (hC.prod hS).exists_isMinOn hprod hcont
    have hpNorm : ‖p.2‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hp.2
    have hpNe : p.2 ≠ 0 := by intro hp0; simp [hp0] at hpNorm
    refine ⟨B p.1 p.2 p.2,hpos p.1 p.2 hpNe,?_⟩
    intro z hz u
    by_cases hu : u = 0
    · subst u
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        map_zero, le_refl]
    · have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ (Fin 4) := ‖u‖⁻¹ • u
      have hv : v ∈ S := by
        simp [S, Metric.mem_sphere, dist_zero_right, v, norm_smul, hu]
      have hmin' : B p.1 p.2 p.2 ≤ B z v v :=
        (isMinOn_iff.mp hmin) (z,v) ⟨hz,hv⟩
      calc
        B p.1 p.2 p.2 * ‖u‖ ^ 2 ≤ B z v v * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin' (sq_nonneg _)
        _ = B z u u := by
          simp only [v, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          field_simp [hr.ne']
  · refine ⟨1,by norm_num,?_⟩
    intro z hz
    exact (hne ⟨z,hz⟩).elim

#print axioms continuousPositivePairing_compact_lower_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds
