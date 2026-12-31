import KnotHolonomy.ProofExecution20261113.OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow
import KnotHolonomy.ProofExecution20261113.OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord
import KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord
open OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
open OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows

private theorem stable_identity_chord :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ H : Matrix2, H ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        ‖H - 1‖ < ε → ∀ t ∈ Icc (0 : ℝ) 1,
          δ ≤ ((1 - t) • (1 : Matrix2) + t • H).det.re := by
  have hne : ((1 : SU2) : Matrix2) ≠ -((1 : SU2) : Matrix2) := by
    change (1 : Matrix2) ≠ -1
    intro h
    have h00 := congrArg (fun A : Matrix2 => A 0 0) h
    norm_num at h00
  obtain ⟨δ, hd, hnear⟩ :=
    (two_given_physical_frames_have_their_exact_non_antipodal_chord 1 1).2.2.2.2.1 hne
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, ε, hd, he, ?_⟩
  intro H hu hh t ht
  have hmem : H ∈ Metric.ball ((1 : SU2) : Matrix2) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hh
  have hs : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have h := hε hmem (⟨H, hu⟩ : SU2) rfl (1 - t) hs
  change δ ≤ ((1 - (1 - t)) • H + (1 - t) • (1 : Matrix2)).det.re at h
  rw [sub_sub_cancel, add_comm] at h
  exact h

private theorem choose_frozen_index (O : Set V) (A : ℕ → V → Matrix2) (w : V → ℝ)
    (hu : ∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hw : ∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖A n z * star (A m z) - 1‖ < ε) :
    ∃ m : ℕ,
      let R := fun n z => A (m+n) z * star (A m z)
      let Q := fun n z => (1 - w z) • (1 : Matrix2) + w z • R n z
      (∀ n, ∀ z ∈ O, R n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re := by
  obtain ⟨δ, ε, hd, he, lower⟩ := stable_identity_chord
  obtain ⟨m, hm⟩ := hc ε he
  refine ⟨m, ?_⟩
  intro R Q
  have hr : ∀ n, ∀ z ∈ O, R n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro n z hz
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨A m z, hu m z hz⟩
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem (hu (m+n) z hz) (star U).property
  refine ⟨hr, δ, hd, ?_⟩
  intro n z hz
  exact lower (R n z) (hr n z hz)
    (hm m le_rfl (m+n) (Nat.le_add_right m n) z hz) (w z) (hw z hz)

private theorem relative_rows {x : V} (hx : x ∈ Metric.ball (0 : V) 1)
    (A : ℕ → V → Matrix2) (ha : StrongWithRowsAt 3 x A) (m : ℕ) :
    StrongWithRowsAt 3 x (fun n z => A (m+n) z * star (A m z)) := by
  obtain ⟨reindex, _⟩ :=
    the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
      3 x hx
  have ht : StrictMono (fun n : ℕ => m + n) :=
    fun _ _ h => Nat.add_lt_add_left h m
  have hmove := reindex A ha (fun n => m+n) (Or.inr ht.tendsto_atTop)
  have hfix := reindex A ha (fun _ => m) (Or.inl ⟨m, fun _ => rfl⟩)
  exact (the_same_local_weighted_unitary_comparisons_normalize_and_act_strongly_through_every_available_order
    3 x hx).1 _ _ hmove hfix

private theorem normalized_rows (O : Set V) (ho : IsOpen O)
    (x : V) (hx : x ∈ Metric.ball (0 : V) 1) (hxo : x ∈ O)
    (R : ℕ → V → Matrix2) (w : V → ℝ) (hr : StrongWithRowsAt 3 x R)
    (hw : ContDiffOn ℝ ∞ w O)
    (lower : ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ z ∈ O,
      δ ≤ ((1 - w z) • (1 : Matrix2) + w z • R n z).det.re) :
    let Q := fun n z => (1 - w z) • (1 : Matrix2) + w z • R n z
    StrongWithRowsAt 3 x (fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z) := by
  intro Q
  let W : Fin 2 → V → ℝ := ![fun z => 1 - w z, w]
  let H : Fin 2 → ℕ → V → Matrix2 := ![fun _ _ => 1, R]
  have hW : ∀ i, ContDiffOn ℝ ∞ (W i) O := by
    intro i
    fin_cases i
    · exact contDiffOn_const.sub hw
    · exact hw
  have hH : ∀ i, (∀ᶠ z in 𝓝 x, W i z = 0) ∨ StrongWithRowsAt 3 x (H i) := by
    intro i
    right
    fin_cases i
    · exact (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
        3 x hx).2.1 (fun _ => (1 : Matrix2)) O ho hxo contDiffOn_const
    · exact hr
  let T := fun (n : ℕ) (z : V) => ∑ i, W i z • H i n z
  have hT : T = Q := by
    funext n z
    exact Fin.sum_univ_two (fun i => W i z • H i n z)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ (T n z).det.re := by
    obtain ⟨δ, hd, hbound⟩ := lower
    refine ⟨δ, hd, ?_⟩
    filter_upwards [ho.mem_nhds hxo] with z hz
    intro n
    rw [hT]
    exact hbound n z hz
  obtain ⟨hs, _⟩ :=
    (the_same_local_weighted_unitary_comparisons_normalize_and_act_strongly_through_every_available_order
      3 x hx).2 W H O ho hxo hW hH hδ
  change StrongWithRowsAt 3 x (fun n z => (Real.sqrt (T n z).det.re)⁻¹ • T n z) at hs
  rw [hT] at hs
  exact hs

private theorem single_normalization (H : Matrix2) (hu : H ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (t : ℝ) :
    let Q := (1 - t) • (1 : Matrix2) + t • H
    let P := (Real.sqrt Q.det.re)⁻¹ • Q
    0 < Q.det.re →
    P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ (t = 0 → P = 1) ∧ (t = 1 → P = H) := by
  intro Q P hp
  let U : SU2 := ⟨H, hu⟩
  obtain ⟨_, _, h0, h1, hall⟩ :=
    (two_given_physical_frames_have_their_exact_non_antipodal_chord 1 U).2.2.2.1
  obtain ⟨_, _, hnorm⟩ := hall t
  refine ⟨(hnorm hp).1, ?_, ?_⟩
  · intro ht
    unfold P Q
    rw [ht]
    exact h0
  · intro ht
    unfold P Q
    rw [ht]
    exact h1

private theorem plateau_rows (O : Set V) (ho : IsOpen O) (w : V → ℝ)
    (P R Y : ℕ → V → Matrix2)
    (hend : ∀ n, ∀ z ∈ O, (w z = 0 → P n z = 1) ∧ (w z = 1 → P n z = R n z)) :
    let U := fun n z => P n z * Y n z
    ∀ n, ∀ z ∈ O,
      ((∀ᶠ x in 𝓝 z, w x = 0) →
        U n =ᶠ[𝓝 z] Y n ∧ fderiv ℝ (U n) z = fderiv ℝ (Y n) z) ∧
      ((∀ᶠ x in 𝓝 z, w x = 1) →
        U n =ᶠ[𝓝 z] (fun x => R n x * Y n x) ∧
          fderiv ℝ (U n) z = fderiv ℝ (fun x => R n x * Y n x) z) := by
  intro U n z hz
  constructor
  · intro h
    have he : U n =ᶠ[𝓝 z] Y n := by
      filter_upwards [ho.mem_nhds hz, h] with x hx hw
      change P n x * Y n x = Y n x
      rw [(hend n x hx).1 hw, one_mul]
    exact ⟨he, he.fderiv_eq⟩
  · intro h
    have he : U n =ᶠ[𝓝 z] (fun x => R n x * Y n x) := by
      filter_upwards [ho.mem_nhds hz, h] with x hx hw
      exact congrArg (fun T : Matrix2 => T * Y n x) ((hend n x hx).2 hw)
    exact ⟨he, he.fderiv_eq⟩

theorem one_frozen_transition_controls_the_moving_normalized_seam_and_all_its_rows :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ z ∈ O, StrongWithRowsAt 3 z A) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖A n z * star (A m z) - 1‖ < ε) →
    ∃ m : ℕ,
      let R := fun n z => A (m+n) z * star (A m z)
      let Q := fun n z => (1 - w z) • (1 : Matrix2) + w z • R n z
      let P := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      (∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z P) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → P n z = 1) ∧
        (w z = 1 → P n z * A m z = A (m+n) z)) ∧
      ∀ (Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
      (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
      (∀ z ∈ O, ∀ i, StrongReadAt 3 z (c i)) →
      (∀ n, ∀ z ∈ O, ∀ i,
        fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
          Y n z * f i n z) →
      let U := fun n z => P n z * Y n z
      let b := fun (i : Fin 4) n z =>
        (P n z * c i n z - fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ))) *
          star (P n z)
      (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => U n)) ∧
      (∀ z ∈ O, ∀ i, StrongReadAt 3 z (b i)) ∧
      (∀ n, ∀ z ∈ O, ∀ i,
        fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
          U n z * f i n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z (fun n x => star (P n x))) ∧
      (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ n, ∀ z ∈ O,
        ((∀ᶠ x in 𝓝 z, w x = 0) →
          U n =ᶠ[𝓝 z] Y n ∧ fderiv ℝ (U n) z = fderiv ℝ (Y n) z) ∧
        ((∀ᶠ x in 𝓝 z, w x = 1) →
          U n =ᶠ[𝓝 z] (fun x => R n x * Y n x) ∧
            fderiv ℝ (U n) z = fderiv ℝ (fun x => R n x * Y n x) z) := by
  intro O ho hball A w hu ha hw hi hc
  obtain ⟨m, hm⟩ := choose_frozen_index O A w hu hi hc
  refine ⟨m, ?_⟩
  intro R Q P
  obtain ⟨hr, lower⟩ := hm
  have hp : ∀ n, ∀ z ∈ O, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (w z = 0 → P n z = 1) ∧ (w z = 1 → P n z = R n z) := by
    obtain ⟨δ, hd, hl⟩ := lower
    intro n z hz
    exact single_normalization (R n z) (hr n z hz) (w z) (hd.trans_le (hl n z hz))
  have hs : ∀ z ∈ O, StrongWithRowsAt 3 z P := by
    intro z hz
    exact normalized_rows O ho z (hball hz) hz R w
      (relative_rows (hball hz) A (ha z hz) m) hw lower
  refine ⟨lower, fun n z hz => (hp n z hz).1, hs, ?_, ?_⟩
  · intro n z hz
    refine ⟨(hp n z hz).2.1, ?_⟩
    intro h
    rw [(hp n z hz).2.2 h]
    change A (m+n) z * star (A m z) * A m z = A (m+n) z
    rw [mul_assoc, Unitary.star_mul_self_of_mem (hu m z hz).1, mul_one]
  · intro Y c f hy hread he U b
    obtain ⟨hU, hb, hrow, hstar, hunit⟩ :=
      a_strong_left_alignment_preserves_every_local_connection_row
        3 O ho hball P Y c f hs (fun n z hz => (hp n z hz).1) hy hread he
    exact ⟨hU, hb, hrow, hstar, hunit,
      plateau_rows O ho w P R Y (fun n z hz => (hp n z hz).2)⟩

private theorem checkedExpected :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ z ∈ O, StrongWithRowsAt 3 z A) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖A n z * star (A m z) - 1‖ < ε) →
    ∃ m : ℕ,
      let R := fun n z => A (m+n) z * star (A m z)
      let Q := fun n z => (1 - w z) • (1 : Matrix2) + w z • R n z
      let P := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      (∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z P) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → P n z = 1) ∧
        (w z = 1 → P n z * A m z = A (m+n) z)) ∧
      ∀ (Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
      (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
      (∀ z ∈ O, ∀ i, StrongReadAt 3 z (c i)) →
      (∀ n, ∀ z ∈ O, ∀ i,
        fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
          Y n z * f i n z) →
      let U := fun n z => P n z * Y n z
      let b := fun (i : Fin 4) n z =>
        (P n z * c i n z - fderiv ℝ (P n) z (EuclideanSpace.single i (1 : ℝ))) *
          star (P n z)
      (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => U n)) ∧
      (∀ z ∈ O, ∀ i, StrongReadAt 3 z (b i)) ∧
      (∀ n, ∀ z ∈ O, ∀ i,
        fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
          U n z * f i n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z (fun n x => star (P n x))) ∧
      (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ n, ∀ z ∈ O,
        ((∀ᶠ x in 𝓝 z, w x = 0) →
          U n =ᶠ[𝓝 z] Y n ∧ fderiv ℝ (U n) z = fderiv ℝ (Y n) z) ∧
        ((∀ᶠ x in 𝓝 z, w x = 1) →
          U n =ᶠ[𝓝 z] (fun x => R n x * Y n x) ∧
            fderiv ℝ (U n) z = fderiv ℝ (fun x => R n x * Y n x) z) := one_frozen_transition_controls_the_moving_normalized_seam_and_all_its_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows
