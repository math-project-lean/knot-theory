import KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows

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
open OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows
open private stable_identity_chord relative_rows normalized_rows single_normalization from
  KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows
open private matrixProduct linearRows from
  KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow

namespace KnotHolonomy.ProofExecution20261113.OriginalAllLateFrozenPairsGiveOneStrongRatioSeamWithoutExtendingAnEndGauge

private theorem adjoint_mem {X : Matrix2}
    (hx : X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  (star (⟨X, hx⟩ : SU2)).property

private theorem transition_mem {Y Z : Matrix2}
    (hy : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hz : Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Z * star Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hz (adjoint_mem hy)

/- Move the two ratios into the identity chord by the same left and right
   factors. The right factor includes the moving frame only at this stage. -/
private theorem transport_chord (Y Z y z : Matrix2)
    (hy : y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hY : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (t : ℝ) :
    let T := Z * star Y
    let S := z * star y
    let R := S * star T
    let U := (1 - t) • (1 : Matrix2) + t • R
    let Q := (1 - t) • (star Y * y) + t • (star Z * z)
    Q = star Z * U * T * y ∧ Q.det = U.det := by
  intro T S R U Q
  have ht : T ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := transition_mem hY hZ
  have hleft : star Z * (1 : Matrix2) * T * y = star Y * y := by
    unfold T
    rw [mul_one, ← mul_assoc, Unitary.star_mul_self_of_mem hZ.1, one_mul]
  have hright : star Z * R * T * y = star Z * z := by
    have hc : R * T = S := by
      unfold R
      rw [mul_assoc, Unitary.star_mul_self_of_mem ht.1, mul_one]
    have hs : S * y = z := by
      unfold S
      rw [mul_assoc, Unitary.star_mul_self_of_mem hy.1, mul_one]
    rw [mul_assoc (star Z) R T, hc, mul_assoc, hs]
  have hq : Q = star Z * U * T * y := by
    unfold U Q
    rw [mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hleft, hright]
  refine ⟨hq, ?_⟩
  rw [hq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    (Matrix.mem_specialUnitaryGroup_iff.mp (adjoint_mem hZ)).2,
    (Matrix.mem_specialUnitaryGroup_iff.mp ht).2,
    (Matrix.mem_specialUnitaryGroup_iff.mp hy).2, one_mul, mul_one, mul_one]

private theorem transport_normalization (Y Z y z : Matrix2)
    (hY : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hy : y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hz : z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (t : ℝ) :
    let T := Z * star Y
    let S := z * star y
    let R := S * star T
    let U := (1 - t) • (1 : Matrix2) + t • R
    let P := (Real.sqrt U.det.re)⁻¹ • U
    let Q := (1 - t) • (star Y * y) + t • (star Z * z)
    let G := (Real.sqrt Q.det.re)⁻¹ • Q
    let B := G * star y
    0 < U.det.re →
    B = star Z * P * T ∧
    G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B * y = G ∧
    (t = 0 → G = star Y * y) ∧ (t = 1 → G = star Z * z) := by
  intro T S R U P Q G B hp
  have ht : T ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := transition_mem hY hZ
  have hs : S ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := transition_mem hy hz
  have hr : R ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := transition_mem ht hs
  have hq : Q = star Z * U * T * y ∧ Q.det = U.det :=
    transport_chord Y Z y z hy hY hZ t
  have hP : P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (t = 0 → P = 1) ∧ (t = 1 → P = R) :=
    single_normalization R hr t hp
  have hg : G = star Z * P * T * y := by
    unfold G P
    rw [hq.2, hq.1, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have hb : B = star Z * P * T := by
    unfold B
    rw [hg, mul_assoc _ y, Unitary.mul_star_self_of_mem hy.1, mul_one]
  have hbu : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [hb]
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem
      ((Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem (adjoint_mem hZ) hP.1) ht
  have hby : B * y = G := by rw [hb, hg]
  refine ⟨hb, ?_, hbu, hby, ?_, ?_⟩
  · rw [← hby]
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hbu hy
  · intro h
    rw [hg, hP.2.1 h, mul_one]
    unfold T
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hZ.1, one_mul]
  · intro h
    have hc : R * T = S := by
      unfold R
      rw [mul_assoc, Unitary.star_mul_self_of_mem ht.1, mul_one]
    rw [hg, hP.2.2 h, mul_assoc (star Z) R T, hc, mul_assoc]
    unfold S
    rw [mul_assoc z, Unitary.star_mul_self_of_mem hy.1, mul_one]

/- The fixed Z is recovered only locally. Neither its extension nor
   strong estimates on the moving sequence of individual Z's enter here. -/
private theorem frozen_multiplier_rows (O : Set V) (ho : IsOpen O)
    (x : V) (hx : x ∈ Metric.ball (0 : V) 1) (hxo : x ∈ O)
    (Y Z : V → Matrix2) (T P B : ℕ → V → Matrix2) (m : ℕ)
    (hu : ∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (ht : ∀ z ∈ O, T m z = Z z * star (Y z))
    (hy : StrongWithRowsAt 3 x (fun _ => Y))
    (hs : StrongWithRowsAt 3 x T)
    (hp : StrongWithRowsAt 3 x P)
    (he : ∀ n, ∀ z ∈ O, B n z = star (Z z) * P n z * T m z) :
    StrongWithRowsAt 3 x B := by
  obtain ⟨congrRows, _, _, product, _⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 x hx
  have htm : StrongWithRowsAt 3 x (fun _ => T m) :=
    (the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition
      3 x hx).1 T hs (fun _ => m) (Or.inl ⟨m, fun _ => rfl⟩)
  have hz : StrongWithRowsAt 3 x (fun _ => Z) := by
    refine congrRows (fun _ z => T m z * Y z) (fun _ => Z)
      (product _ _ matrixProduct htm hy) ?_
    filter_upwards [ho.mem_nhds hxo] with z hzo
    intro _
    rw [ht z hzo, mul_assoc, Unitary.star_mul_self_of_mem (hu z hzo).1, mul_one]
  have hstar : StrongWithRowsAt 3 x (fun _ z => star (Z z)) :=
    linearRows hx (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap hz
  have hleft : StrongWithRowsAt 3 x (fun n z => star (Z z) * P n z) :=
    product _ _ matrixProduct hstar hp
  refine congrRows (fun n z => star (Z z) * P n z * T m z) B
    (product _ _ matrixProduct hleft htm) ?_
  filter_upwards [ho.mem_nhds hxo] with z hzo
  exact fun n => (he n z hzo).symm

theorem all_late_frozen_pairs_give_one_strong_ratio_seam_without_extending_an_end_gauge :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
    let T := fun n z => Z n z * star (Y n z)
    (∀ z ∈ O, StrongWithRowsAt 3 z T) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖T n z * star (T m z) - 1‖ < ε) →
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m ≥ N,
      let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
        w z • (star (Z m z) * Z (m+n) z)
      let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      let B := fun n z => G n z * star (Y (m+n) z)
      (∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B n z * Y (m+n) z = G n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → G n z = star (Y m z) * Y (m+n) z) ∧
        (w z = 1 → G n z = star (Z m z) * Z (m+n) z)) := by
  intro O ho hball Y Z w hu hy T hs hw hi hc
  obtain ⟨δ, ε, hd, he, lower⟩ := stable_identity_chord
  obtain ⟨N, hN⟩ := hc ε he
  refine ⟨N, δ, hd, ?_⟩
  intro m hm Q G B
  let R := fun n z => T (m+n) z * star (T m z)
  let U := fun n z => (1 - w z) • (1 : Matrix2) + w z • R n z
  let P := fun n z => (Real.sqrt (U n z).det.re)⁻¹ • U n z
  have ht : ∀ n, ∀ z ∈ O, T n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun n z hz => transition_mem (hu n z hz).1 (hu n z hz).2
  have hbound : ∀ n, ∀ z ∈ O, δ ≤ (U n z).det.re := by
    intro n z hz
    have hr : R n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      transition_mem (ht m z hz) (ht (m+n) z hz)
    exact lower (R n z) hr
      (hN m hm (m+n) (hm.trans (Nat.le_add_right m n)) z hz) (w z) (hi z hz)
  have hQ : ∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re := by
    intro n z hz
    have hdet : (Q n z).det = (U n z).det :=
      (transport_chord (Y m z) (Z m z) (Y (m+n) z) (Z (m+n) z)
        (hu (m+n) z hz).1 (hu m z hz).1 (hu m z hz).2 (w z)).2
    rw [hdet]
    exact hbound n z hz
  have hP : ∀ z ∈ O, StrongWithRowsAt 3 z P := by
    intro z hz
    have hR : StrongWithRowsAt 3 z R :=
      relative_rows (hball hz) T (hs z hz) m
    exact normalized_rows O ho z (hball hz) hz R w hR hw ⟨δ, hd, hbound⟩
  have hpoint : ∀ n, ∀ z ∈ O,
      B n z = star (Z m z) * P n z * T m z ∧
      G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B n z * Y (m+n) z = G n z ∧
      (w z = 0 → G n z = star (Y m z) * Y (m+n) z) ∧
      (w z = 1 → G n z = star (Z m z) * Z (m+n) z) := by
    intro n z hz
    exact transport_normalization (Y m z) (Z m z) (Y (m+n) z) (Z (m+n) z)
      (hu m z hz).1 (hu m z hz).2 (hu (m+n) z hz).1 (hu (m+n) z hz).2 (w z)
      (hd.trans_le (hbound n z hz))
  refine ⟨hQ, ?_, ?_, ?_⟩
  · intro n z hz
    obtain ⟨_, hg, hb, hby, _⟩ := hpoint n z hz
    exact ⟨hg, hb, hby⟩
  · intro z hz
    exact frozen_multiplier_rows O ho z (hball hz) hz (Y m) (Z m) T P B m
      (fun x hx => (hu m x hx).1) (fun _ _ => rfl) (hy m z hz) (hs z hz) (hP z hz)
      (fun n x hx => (hpoint n x hx).1)
  · intro n z hz
    exact (hpoint n z hz).2.2.2.2

private theorem checkedExpected :
  ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
    let T := fun n z => Z n z * star (Y n z)
    (∀ z ∈ O, StrongWithRowsAt 3 z T) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖T n z * star (T m z) - 1‖ < ε) →
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m ≥ N,
      let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
        w z • (star (Z m z) * Z (m+n) z)
      let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      let B := fun n z => G n z * star (Y (m+n) z)
      (∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B n z * Y (m+n) z = G n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → G n z = star (Y m z) * Y (m+n) z) ∧
        (w z = 1 → G n z = star (Z m z) * Z (m+n) z)) := all_late_frozen_pairs_give_one_strong_ratio_seam_without_extending_an_end_gauge

end KnotHolonomy.ProofExecution20261113.OriginalAllLateFrozenPairsGiveOneStrongRatioSeamWithoutExtendingAnEndGauge
