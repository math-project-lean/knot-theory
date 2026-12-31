import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarCompactBoxEmbedding
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith

noncomputable section

open Set

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304UniformClosedBoxInOpenSeam

private theorem native_tail_dist
    (epsF epsS : ℝ) (hF : 0 ≤ epsF) (hS : 0 ≤ epsS)
    (u : ℝ) (tF : ↥(Set.Icc (0 : ℝ) epsF))
    (tS : ↥(Set.Icc (0 : ℝ) epsS)) :
    dist (u, (tF, tS))
      (0, ((⟨0, le_rfl, hF⟩ : ↥(Set.Icc (0 : ℝ) epsF)),
           (⟨0, le_rfl, hS⟩ : ↥(Set.Icc (0 : ℝ) epsS)))) =
      max |u| (max tF.val tS.val) := by
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg tF.property.1, abs_of_nonneg tS.property.1]

theorem uniform_closed_box_in_open_seam
    (epsF epsS eta : ℝ) (hF : 0 < epsF) (hS : 0 < epsS) (hEta : 0 < eta) :
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let zeroF : IF := ⟨0, le_rfl, hF.le⟩
  let zeroS : IS := ⟨0, le_rfl, hS.le⟩
  ∀ (V : Set (Circle × (ℝ × (IF × IS)))),
    IsOpen V →
    (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) →
    ∃ tau : ℝ, 0 < tau ∧ tau < eta ∧ tau < epsF ∧ tau < epsS ∧
      {a : Circle × (ℝ × (IF × IS)) |
        |a.2.1| ≤ tau ∧ a.2.2.1.val ≤ tau ∧ a.2.2.2.val ≤ tau} ⊆ V := by
  classical
  intro IF IS zeroF zeroS V hV hseam
  let y0 : ℝ × (IF × IS) := (0, (zeroF, zeroS))
  have hprod : (Set.univ : Set Circle) ×ˢ ({y0} : Set (ℝ × (IF × IS))) ⊆ V := by
    rintro ⟨z, y⟩ ⟨_, hy⟩
    have hy0 : y = y0 := Set.mem_singleton_iff.mp hy
    subst y
    exact hseam z
  obtain ⟨A, W, _hA, hW, hXA, hYW, hAW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hprod
  have hy0 : y0 ∈ W := hYW (Set.mem_singleton_iff.mpr rfl)
  obtain ⟨rho, hrho, hrhoW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hy0)
  let kappa : ℝ := min eta (min epsF epsS)
  have hkappa : 0 < kappa := lt_min hEta (lt_min hF hS)
  let tau : ℝ := min rho kappa / 2
  have hminpos : 0 < min rho kappa := lt_min hrho hkappa
  have htaupos : 0 < tau := by
    dsimp only [tau]
    linarith
  have htauR : tau < rho := by
    have hmin : min rho kappa ≤ rho := min_le_left rho kappa
    dsimp only [tau]
    linarith
  have htauK : tau < kappa := by
    have hmin : min rho kappa ≤ kappa := min_le_right rho kappa
    dsimp only [tau]
    linarith
  have hkappaEta : kappa ≤ eta := min_le_left eta (min epsF epsS)
  have hkappaF : kappa ≤ epsF :=
    le_trans (min_le_right eta (min epsF epsS)) (min_le_left epsF epsS)
  have hkappaS : kappa ≤ epsS :=
    le_trans (min_le_right eta (min epsF epsS)) (min_le_right epsF epsS)
  refine ⟨tau, htaupos, lt_of_lt_of_le htauK hkappaEta,
    lt_of_lt_of_le htauK hkappaF, lt_of_lt_of_le htauK hkappaS, ?_⟩
  rintro ⟨z, u, tF, tS⟩ ha
  have hd : dist (u, (tF, tS)) y0 = max |u| (max tF.val tS.val) := by
    exact native_tail_dist epsF epsS hF.le hS.le u tF tS
  have hclosed : (u, (tF, tS)) ∈ Metric.closedBall y0 tau := by
    rw [Metric.mem_closedBall, hd]
    exact max_le_iff.mpr ⟨ha.1, max_le_iff.mpr ⟨ha.2.1, ha.2.2⟩⟩
  exact hAW ⟨hXA (Set.mem_univ z),
    hrhoW (Metric.closedBall_subset_ball htauR hclosed)⟩

end KnotHolonomy.ProofExecution20261021.Task0304UniformClosedBoxInOpenSeam
