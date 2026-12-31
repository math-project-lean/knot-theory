import KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports

noncomputable section
open Set Metric _root_.Topology unitInterval Matrix
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u v

def ExpectedActualAtlasRadialTransportGivesItsSameGlobalSU2Frame : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type v) (U : ι → Set E) (A : ι → E → E →L[ℝ] Matrix2)
    (h : ι → ι → E → Matrix2) (i₀ : ι),
    (∀ i, IsOpen (U i)) → (∀ x : E, ∃ i, x ∈ U i) → (0 : E) ∈ U i₀ →
    (∀ i, ContDiffOn ℝ ∞ (A i) (U i)) →
    (∀ i x, x ∈ U i → ∀ v : E, A i x v ∈ su2) →
    (∀ i j, ContDiffOn ℝ ∞ (h i j) (U i ∩ U j)) →
    (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ SU2) →
    (∀ i x, x ∈ U i → h i i x = 1) →
    (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x) →
    (∀ i j x, x ∈ U i → x ∈ U j → ∀ v : E,
      (fderiv ℝ (h i j) x) v = h i j x * A j x v - A i x v * h i j x) →
    let D := fun (i : ι) (x : E) => {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ t • x ∈ U i}
    let solves := fun (x : E) (P : ι → ℝ → Matrix2) =>
      P i₀ 0 = 1 ∧
      (∀ i t, t ∈ D i x → P i t ∈ SU2 ∧
        HasDerivWithinAt (P i) (-(A i (t • x) x * P i t)) (D i x) t) ∧
      (∀ i j t, t ∈ D i x → t ∈ D j x → P i t = h i j (t • x) * P j t)
    ∃ P : ι → E → ℝ → Matrix2,
      (∀ x, solves x (fun i t => P i x t)) ∧
      (∀ x Q, solves x Q → ∀ i t, t ∈ D i x → Q i t = P i x t) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => P i x 1) (U i)) ∧
      (∀ i x, x ∈ U i → P i x 1 ∈ SU2) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → P i x 1 = h i j x * P j x 1)


open Filter
open KnotHolonomy.Dots.Development.FlatCorrespondence

private def gridStart (N j : ℕ) : ℝ := (j : ℝ) * (N : ℝ)⁻¹

private def gridPiece (N j : ℕ) : Set ℝ := Icc (gridStart N j) (gridStart N (j + 1))

private def gridPhase (N j : ℕ) (t : ℝ) : ℝ := (t - gridStart N j) / (N : ℝ)⁻¹

private theorem grid_step_pos {N : ℕ} (hN : 0 < N) : 0 < (N : ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast hN)

private theorem grid_succ (N j : ℕ) :
    gridStart N (j + 1) = gridStart N j + (N : ℝ)⁻¹ := by
  simp [gridStart, add_mul]

private theorem grid_mono (N : ℕ) : Monotone (gridStart N) := by
  intro j k h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (inv_nonneg.mpr (Nat.cast_nonneg N))

private theorem grid_strict {N : ℕ} (hN : 0 < N) : StrictMono (gridStart N) := by
  intro j k h
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (grid_step_pos hN)

private theorem grid_zero (N : ℕ) : gridStart N 0 = 0 := by simp [gridStart]

private theorem grid_last {N : ℕ} (hN : 0 < N) : gridStart N N = 1 := by
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hN))

private theorem grid_subset {N : ℕ} (hN : 0 < N) (j : Fin N) :
    gridPiece N j ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  exact ⟨(grid_zero N ▸ grid_mono N (Nat.zero_le j.val)).trans ht.1,
    ht.2.trans (grid_last hN ▸ grid_mono N (Nat.succ_le_of_lt j.isLt))⟩

private theorem grid_cover {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin N, t ∈ gridPiece N j := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : (N : ℝ) ≠ 0 := hp.ne'
  by_cases hEnd : t = 1
  · let j : Fin N := ⟨N - 1, by omega⟩
    have hj : j.val + 1 = N := by dsimp [j]; omega
    refine ⟨j, ?_⟩
    rw [hEnd]
    exact ⟨grid_last hN ▸ grid_mono N j.isLt.le, by rw [hj, grid_last hN]⟩
  · let k := ⌊t * (N : ℝ)⌋₊
    have hkn : (k : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (mul_nonneg ht.1 hp.le)
    have hku : t * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : k < N := by
      exact_mod_cast hkn.trans_lt ((mul_lt_mul_of_pos_right (lt_of_le_of_ne ht.2 hEnd) hp).trans_eq (one_mul _))
    refine ⟨⟨k, hk⟩, ?_⟩
    change gridStart N k ≤ t ∧ t ≤ gridStart N (k + 1)
    unfold gridStart
    simp only [← div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
    exact ⟨(div_le_iff₀ hp).mpr hkn, (le_div_iff₀ hp).mpr hku.le⟩

private theorem grid_phase_mem {N j : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ gridPiece N j) : gridPhase N j t ∈ Icc (0 : ℝ) 1 := by
  have hup := ht.2
  rw [grid_succ] at hup
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (grid_step_pos hN).le,
    (div_le_iff₀ (grid_step_pos hN)).2 (by linarith)⟩

private theorem grid_phase_eval {N : ℕ} (hN : 0 < N) (j : ℕ) (t : ℝ) :
    gridStart N j + (N : ℝ)⁻¹ * gridPhase N j t = t := by
  have hp := (grid_step_pos hN).ne'
  dsimp only [gridPhase]
  rw [mul_comm ((N : ℝ)⁻¹), div_mul_cancel₀ _ hp]
  ring

private theorem grid_phase_zero {N : ℕ} (j : ℕ) : gridPhase N j (gridStart N j) = 0 := by
  simp [gridPhase]

private theorem grid_phase_one {N : ℕ} (hN : 0 < N) (j : ℕ) :
    gridPhase N j (gridStart N (j + 1)) = 1 := by
  rw [gridPhase, grid_succ, add_sub_cancel_left, div_self (grid_step_pos hN).ne']

private theorem grid_adjacent {N : ℕ} (hN : 0 < N) {j k : ℕ} {t : ℝ}
    (hj : t ∈ gridPiece N j) (hk : t ∈ gridPiece N k) (hjk : j < k) :
    k = j + 1 ∧ t = gridStart N k := by
  have h₁ : gridStart N k ≤ gridStart N (j + 1) := hk.1.trans hj.2
  have h₂ := (grid_strict hN).le_iff_le.mp h₁
  have he : k = j + 1 := by omega
  refine ⟨he, le_antisymm ?_ hk.1⟩
  simpa only [he] using hj.2

private theorem hasDerivWithinAt_finite_grid {N : ℕ} (hN : 0 < N)
    {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1) {P : ℝ → Matrix2} {d : Matrix2} {t : ℝ}
    (_ht : t ∈ S)
    (h : ∀ j : Fin N, t ∈ gridPiece N j →
      HasDerivWithinAt P d (S ∩ gridPiece N j) t) :
    HasDerivWithinAt P d S t := by
  classical
  have hOn (j : Fin N) : HasDerivWithinAt P d (S ∩ gridPiece N j) t := by
    by_cases hj : t ∈ gridPiece N j
    · exact h j hj
    · apply HasFDerivWithinAt.of_notMem_closure
      have hClosed : IsClosed (gridPiece N j) := isClosed_Icc
      exact fun hc => hj ((closure_minimal inter_subset_right hClosed) hc)
  have hFinite (F : Finset (Fin N)) :
      HasDerivWithinAt P d (⋃ j ∈ F, S ∩ gridPiece N j) t := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
      exact HasFDerivWithinAt.empty
    | @insert j F hj ih =>
      simpa only [Finset.set_biUnion_insert] using (hOn j).union ih
  apply (hFinite Finset.univ).mono
  intro s hs
  obtain ⟨j, hj⟩ := grid_cover hN (hS hs)
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hs, hj⟩


private def radialDomain {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type v} (U : ι → Set E) (i : ι) (x : E) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ t • x ∈ U i}

private def radialSolves {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type v} (U : ι → Set E) (A : ι → E → E →L[ℝ] Matrix2)
    (h : ι → ι → E → Matrix2) (i₀ : ι) (x : E) (P : ι → ℝ → Matrix2) : Prop :=
  P i₀ 0 = 1 ∧
    (∀ i t, t ∈ radialDomain U i x → P i t ∈ SU2 ∧
      HasDerivWithinAt (P i) (-(A i (t • x) x * P i t)) (radialDomain U i x) t) ∧
    (∀ i j t, t ∈ radialDomain U i x → t ∈ radialDomain U j x →
      P i t = h i j (t • x) * P j t)

private def radialCarry {E : Type u} (seed : E → Matrix2)
    (advance : ℕ → E → Matrix2 → Matrix2) (n : ℕ) : E → Matrix2 :=
  Nat.rec seed (fun k previous x => advance k x (previous x)) n

private theorem fin_radial_induction {N : ℕ} (p : Fin N → Prop)
    (h0 : ∀ j, j.val = 0 → p j)
    (hs : ∀ j k, j.val + 1 = k.val → p j → p k) :
    ∀ j, p j := by
  have ht : ∀ n (hn : n < N), p ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => exact fun hn => h0 ⟨0, hn⟩ rfl
    | succ n ih =>
      intro hn
      have hprev : n < N := by omega
      exact hs ⟨n, hprev⟩ ⟨n + 1, hn⟩ rfl (ih hprev)
  exact fun j => ht j.val j.isLt

private theorem radial_matrix_contDiffOn_mul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → Matrix2} {S : Set E}
    (hf : ContDiffOn ℝ ∞ F S) (hg : ContDiffOn ℝ ∞ G S) :
    ContDiffOn ℝ ∞ (fun x => F x * G x) S := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h0 := ((contDiffOn_pi.mp (contDiffOn_pi.mp hf i)) 0).mul
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hg 0)) j)
  have h1 := ((contDiffOn_pi.mp (contDiffOn_pi.mp hf i)) 1).mul
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hg 1)) j)
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply] using h0.add h1

private theorem radial_segment_deriv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N j : ℕ) (hN : 0 < N) (x : E) (A : E → E →L[ℝ] Matrix2) (V : ℝ → Matrix2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V
        (-(A ((gridStart N j + (N : ℝ)⁻¹ * t) • x) ((N : ℝ)⁻¹ • x) * V t))
        (Icc (0 : ℝ) 1) t)
    (C : Matrix2) {t : ℝ} (ht : t ∈ gridPiece N j) :
    HasDerivWithinAt (fun s => V (gridPhase N j s) * C)
      (-(A (t • x) x * (V (gridPhase N j t) * C))) (gridPiece N j) t := by
  have hp : HasDerivAt (gridPhase N j) ((N : ℝ)⁻¹)⁻¹ t := by
    have hf : gridPhase N j = (fun s : ℝ => (s - gridStart N j) * (((N : ℝ)⁻¹)⁻¹)) := by
      funext s
      exact div_eq_mul_inv _ _
    rw [hf]
    simpa only [one_mul] using
      (((hasDerivAt_id' t).sub_const (gridStart N j)).mul_const (((N : ℝ)⁻¹)⁻¹))
  have hd := (hV _ (grid_phase_mem hN ht)).scomp t (hp.hasDerivWithinAt (s := gridPiece N j))
    (fun _ hs => grid_phase_mem hN hs)
  have he := matrix_hasDerivWithinAt_mul hd (hasDerivWithinAt_const t (gridPiece N j) C)
  apply he.congr_deriv
  rw [grid_phase_eval hN]
  simp only [map_smul, smul_mul_assoc, smul_neg, smul_smul, inv_mul_cancel₀ (grid_step_pos hN).ne',
    one_smul, mul_zero, add_zero, neg_mul, mul_assoc]

private theorem radial_gauge_deriv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : Set E) (A B : E → E →L[ℝ] Matrix2) (h : E → Matrix2)
    (hU : IsOpen U) (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h (U ∩ V))
    (hrow : ∀ p, p ∈ U → p ∈ V → ∀ x : E,
      fderiv ℝ h p x = h p * B p x - A p x * h p)
    (x : E) (Q : ℝ → Matrix2) {S : Set ℝ} {t : ℝ}
    (htU : t • x ∈ U) (htV : t • x ∈ V)
    (hQ : HasDerivWithinAt Q (-(B (t • x) x * Q t)) S t) :
    HasDerivWithinAt (fun s => h (s • x) * Q s)
      (-(A (t • x) x * (h (t • x) * Q t))) S t := by
  have hh' := (hh.differentiableOn (by simp)).differentiableAt
    ((hU.inter hV).mem_nhds ⟨htU, htV⟩)
  have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
  have hg := (hh'.hasFDerivAt.comp_hasDerivAt t ht).hasDerivWithinAt (s := S)
  have hd := matrix_hasDerivWithinAt_mul hg hQ
  apply hd.congr_deriv
  simp only [Function.comp_apply]
  rw [hrow _ htU htV x]
  noncomm_ring


open OriginalAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports
  (the_actual_atlas_radial_path_has_its_same_finite_smooth_matrix_transports)

private theorem atlas_radial_solution_near
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type v) (U : ι → Set E) (A : ι → E → E →L[ℝ] Matrix2)
    (h : ι → ι → E → Matrix2) (i₀ : ι) (x₀ : E)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : E, ∃ i, x ∈ U i) (hOrigin : (0 : E) ∈ U i₀)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (U i))
    (hSu : ∀ i x, x ∈ U i → ∀ v : E, A i x v ∈ su2)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (h i j) (U i ∩ U j))
    (hUnit : ∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ SU2)
    (hSelf : ∀ i x, x ∈ U i → h i i x = 1)
    (hCycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x)
    (hRow : ∀ i j x, x ∈ U i → x ∈ U j → ∀ v : E,
      fderiv ℝ (h i j) x v = h i j x * A j x v - A i x v * h i j x) :
    ∃ (ε : ℝ) (P : ι → E → ℝ → Matrix2), 0 < ε ∧
      (∀ x ∈ ball x₀ ε, radialSolves U A h i₀ x (fun i t => P i x t)) ∧
      (∀ x ∈ ball x₀ ε, ∀ Q, radialSolves U A h i₀ x Q →
        ∀ i t, t ∈ radialDomain U i x → Q i t = P i x t) ∧
      ∀ i, ContDiffOn ℝ ∞ (fun x => P i x 1) (ball x₀ ε ∩ U i) := by
  classical
  obtain ⟨N, chart, ε, W, coeff, hN, hε, hW, hWChart, _, _, _, _, _, _, _, hSolSmooth,
    hSol, _⟩ :=
    the_actual_atlas_radial_path_has_its_same_finite_smooth_matrix_transports
      E ι U A x₀ hOpen hCover hA hSu
  let X := ball x₀ ε
  let first : Fin N := ⟨0, hN⟩
  let sol (j : Fin N) (x : E) := matrixTimeExtend (matrixVolterraSolution (coeff j x))
  have hChart (j : Fin N) (x : E) (hx : x ∈ X) (t : ℝ) (ht : t ∈ gridPiece N j) :
      t • x ∈ U (chart j) := by
    have hm := hWChart j (x, gridPhase N j t)
      ((hW j).2 ⟨hx, grid_phase_mem hN ht⟩)
    change (gridStart N j + (N : ℝ)⁻¹ * gridPhase N j t) • x ∈ U (chart j) at hm
    rwa [grid_phase_eval hN] at hm
  have hBoth (j k : Fin N) (hjk : j.val + 1 = k.val) (x : E) (hx : x ∈ X) :
      gridStart N k • x ∈ U (chart k) ∩ U (chart j) := by
    refine ⟨hChart k x hx _ ⟨le_rfl, grid_mono N (Nat.le_succ _)⟩,
      hChart j x hx _ ?_⟩
    rw [← hjk]
    exact ⟨grid_mono N (Nat.le_succ _), le_rfl⟩
  have hFirstChart : (0 : E) ∈ U (chart first) := by
    have hBase : gridStart N first ∈ gridPiece N first := ⟨le_rfl, grid_mono N (Nat.le_succ _)⟩
    have hc := hChart first x₀ (Metric.mem_ball_self hε) _ hBase
    change gridStart N 0 • x₀ ∈ U (chart first) at hc
    simpa only [grid_zero, zero_smul] using hc
  let seed : E → Matrix2 := fun _ => h (chart first) i₀ 0
  let advance (n : ℕ) (x : E) (C : Matrix2) :=
    if hn : n + 1 < N then
      let j : Fin N := ⟨n, by omega⟩
      let k : Fin N := ⟨n + 1, hn⟩
      h (chart k) (chart j) (gridStart N k • x) * (sol j x 1 * C)
    else C
  let carry (j : Fin N) (x : E) := radialCarry seed advance j.val x
  have hCarryFirst (j : Fin N) (hj : j.val = 0) (x : E) : carry j x = seed x := by
    calc
      carry j x = radialCarry seed advance 0 x :=
        congrArg (fun n => radialCarry seed advance n x) hj
      _ = seed x := rfl
  have hCarryStep (j k : Fin N) (hjk : j.val + 1 = k.val) (x : E) :
      carry k x = h (chart k) (chart j) (gridStart N k • x) * (sol j x 1 * carry j x) := by
    have hp : j.val + 1 < N := hjk ▸ k.isLt
    have hEq : k = (⟨j.val + 1, hp⟩ : Fin N) := Fin.ext hjk.symm
    subst k
    dsimp only [carry, radialCarry, advance]
    rw [dite_eq_left hp]
  have hCarrySU (j : Fin N) (x : E) (hx : x ∈ X) : carry j x ∈ SU2 := by
    induction j using fin_radial_induction with
    | h0 j hj => rw [hCarryFirst j hj]; exact hUnit _ _ _ hFirstChart hOrigin
    | hs j k hjk ih =>
      rw [hCarryStep j k hjk]
      have hp := hBoth j k hjk x hx
      exact mul_mem (hUnit _ _ _ hp.1 hp.2)
        (mul_mem ((hSol j x hx).2 1 (by norm_num)).1 ih)
  have hSolEndSmooth (j : Fin N) : ContDiffOn ℝ ∞ (fun x => sol j x 1) X := by
    change ContDiffOn ℝ ∞ (fun x => matrixTimeExtend (matrixVolterraSolution (coeff j x))
      ((1 : I) : ℝ)) X
    simpa only [matrixTimeExtend_coe] using (hSolSmooth j).2.2
  have hCarrySmooth (j : Fin N) : ContDiffOn ℝ ∞ (carry j) X := by
    induction j using fin_radial_induction with
    | h0 j hj =>
      exact contDiffOn_const.congr (fun x _ => hCarryFirst j hj x)
    | hs j k hjk ih =>
      have hSmul : ContDiff ℝ ∞ (fun x : E => gridStart N k • x) :=
        contDiff_const.smul contDiff_id
      have hH := (hSmooth (chart k) (chart j)).comp hSmul.contDiffOn
        (fun x hx => hBoth j k hjk x hx)
      exact (radial_matrix_contDiffOn_mul hH
        (radial_matrix_contDiffOn_mul (hSolEndSmooth j) ih)).congr
          (fun x _ => hCarryStep j k hjk x)
  let piece (j : Fin N) (x : E) (t : ℝ) := sol j x (gridPhase N j t) * carry j x
  have hPieceStart (j : Fin N) (x : E) (hx : x ∈ X) :
      piece j x (gridStart N j) = carry j x := by
    have hz : sol j x 0 = 1 := (hSol j x hx).1
    simp only [piece, grid_phase_zero, hz, one_mul]
  have hPieceSU (j : Fin N) (x : E) (hx : x ∈ X) (t : ℝ) (ht : t ∈ gridPiece N j) :
      piece j x t ∈ SU2 :=
    mul_mem ((hSol j x hx).2 _ (grid_phase_mem hN ht)).1 (hCarrySU j x hx)
  have hPieceODE (j : Fin N) (x : E) (hx : x ∈ X) (t : ℝ) (ht : t ∈ gridPiece N j) :
      HasDerivWithinAt (piece j x) (-(A (chart j) (t • x) x * piece j x t)) (gridPiece N j) t :=
    radial_segment_deriv N j hN x (A (chart j)) (sol j x)
      (fun s hs => ((hSol j x hx).2 s hs).2) (carry j x) ht
  have hSeam (j k : Fin N) (hjk : j.val + 1 = k.val) (x : E) (hx : x ∈ X) :
      piece k x (gridStart N k) =
        h (chart k) (chart j) (gridStart N k • x) * piece j x (gridStart N k) := by
    have hPhase : gridPhase N j (gridStart N k) = 1 := by
      rw [← hjk]
      exact grid_phase_one hN _
    rw [hPieceStart k x hx, hCarryStep j k hjk x]
    dsimp only [piece]
    rw [hPhase]
  have hAgree (j k : Fin N) (x : E) (hx : x ∈ X) (l : ι) (t : ℝ)
      (hj : t ∈ gridPiece N j) (hk : t ∈ gridPiece N k) (hl : t • x ∈ U l) :
      h l (chart j) (t • x) * piece j x t = h l (chart k) (t • x) * piece k x t := by
    have hUp (a b : Fin N) (hab : a.val < b.val)
        (ha : t ∈ gridPiece N a) (hb : t ∈ gridPiece N b) :
        h l (chart a) (t • x) * piece a x t = h l (chart b) (t • x) * piece b x t := by
      obtain ⟨hIdx, hT⟩ := grid_adjacent hN ha hb hab
      have hc := hCycle l (chart b) (chart a) (t • x) hl
        (hChart b x hx t hb) (hChart a x hx t ha)
      rw [hT] at hc ⊢
      rw [hSeam a b hIdx.symm x hx]
      exact (congrArg (fun M : Matrix2 => M * piece a x (gridStart N b)) hc.symm).trans
        (mul_assoc _ _ _)
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · exact hUp j k hlt hj hk
    · rw [Fin.ext heq]
    · exact (hUp k j hgt hk hj).symm
  let P (l : ι) (x : E) (t : ℝ) :=
    if H : ∃ j : Fin N, t ∈ gridPiece N j then
      h l (chart (Classical.choose H)) (t • x) * piece (Classical.choose H) x t
    else 1
  have hAt (l : ι) (x : E) (hx : x ∈ X) (t : ℝ)
      (hl : t • x ∈ U l) (j : Fin N) (hj : t ∈ gridPiece N j) :
      P l x t = h l (chart j) (t • x) * piece j x t := by
    have H : ∃ k : Fin N, t ∈ gridPiece N k := ⟨j, hj⟩
    dsimp only [P]
    rw [dite_eq_left H]
    exact hAgree _ _ x hx l t (Classical.choose_spec H) hj hl
  have hZeroGrid : (0 : ℝ) ∈ gridPiece N first := by
    change gridStart N 0 ≤ 0 ∧ 0 ≤ gridStart N (0 + 1)
    exact ⟨(grid_zero N).le, (grid_zero N ▸ grid_mono N (Nat.le_succ 0))⟩
  refine ⟨ε, P, hε, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · have h0x : (0 : ℝ) • x ∈ U i₀ := by simpa only [zero_smul] using hOrigin
      have hz : gridStart N first = 0 := grid_zero N
      have hp0 : piece first x 0 = seed x :=
        (congrArg (piece first x) hz.symm).trans
          ((hPieceStart first x hx).trans (hCarryFirst first rfl x))
      change P i₀ x 0 = 1
      rw [hAt i₀ x hx 0 h0x first hZeroGrid, zero_smul, hp0]
      exact (hCycle i₀ (chart first) i₀ 0 hOrigin hFirstChart hOrigin).trans (hSelf i₀ 0 hOrigin)
    · intro l t ht
      obtain ⟨j, hj⟩ := grid_cover hN ht.1
      refine ⟨?_, ?_⟩
      · change P l x t ∈ SU2
        rw [hAt l x hx t ht.2 j hj]
        exact mul_mem (hUnit l (chart j) _ ht.2 (hChart j x hx t hj)) (hPieceSU j x hx t hj)
      · apply hasDerivWithinAt_finite_grid hN (fun _ hu => hu.1) ht
        intro j hj
        change HasDerivWithinAt (P l x) (-(A l (t • x) x * P l x t))
          (radialDomain U l x ∩ gridPiece N j) t
        rw [hAt l x hx t ht.2 j hj]
        have hd := radial_gauge_deriv (U l) (U (chart j)) (A l) (A (chart j))
          (h l (chart j)) (hOpen l) (hOpen (chart j)) (hSmooth l (chart j))
          (hRow l (chart j)) x (piece j x) (S := radialDomain U l x ∩ gridPiece N j)
          ht.2 (hChart j x hx t hj)
          ((hPieceODE j x hx t hj).mono (inter_subset_right))
        exact hd.congr_of_mem (fun t' ht' => hAt l x hx t' ht'.1.2 j ht'.2) ⟨ht, hj⟩
    · intro l l' t ht ht'
      obtain ⟨j, hj⟩ := grid_cover hN ht.1
      change P l x t = h l l' (t • x) * P l' x t
      rw [hAt l x hx t ht.2 j hj, hAt l' x hx t ht'.2 j hj]
      exact (congrArg (fun M : Matrix2 => M * piece j x t)
        (hCycle l l' (chart j) _ ht.2 ht'.2 (hChart j x hx t hj)).symm).trans
          (mul_assoc _ _ _)
  · intro x hx Q hQ
    have hChartDomain (j : Fin N) : gridPiece N j ⊆ radialDomain U (chart j) x :=
      fun t ht => ⟨grid_subset hN j ht, hChart j x hx t ht⟩
    have hUnique (j : Fin N) (hInit : Q (chart j) (gridStart N j) = piece j x (gridStart N j)) :
        ∀ t ∈ gridPiece N j, Q (chart j) t = piece j x t := by
      intro t ht
      exact matrixODE_solution_unique (convex_Icc _ _) (fun t => A (chart j) (t • x) x)
        (piece j x) (Q (chart j)) (fun s hs => hSu (chart j) _ (hChart j x hx s hs) x)
        (hPieceODE j x hx) (hPieceSU j x hx)
        (fun s hs => ((hQ.2.1 (chart j) s (hChartDomain j hs)).2).mono (hChartDomain j))
        ⟨le_rfl, grid_mono N (Nat.le_succ _)⟩ hInit ht
    have hIdent (j : Fin N) :
        ∀ t ∈ gridPiece N j, Q (chart j) t = piece j x t := by
      induction j using fin_radial_induction with
      | h0 j hj =>
        apply hUnique j
        rw [hPieceStart j x hx, hCarryFirst j hj x]
        have he : j = first := Fin.ext hj
        subst j
        change Q (chart first) (gridStart N 0) = seed x
        rw [grid_zero]
        have h0b : (0 : ℝ) ∈ radialDomain U i₀ x :=
          ⟨by norm_num, by simpa only [zero_smul] using hOrigin⟩
        rw [hQ.2.2 (chart first) i₀ 0 (hChartDomain first hZeroGrid) h0b, hQ.1,
          mul_one, zero_smul]
      | hs j k hjk ih =>
        apply hUnique k
        have hk : gridStart N k ∈ gridPiece N k := ⟨le_rfl, grid_mono N (Nat.le_succ _)⟩
        have hj : gridStart N k ∈ gridPiece N j := by
          rw [← hjk]
          exact ⟨grid_mono N (Nat.le_succ _), le_rfl⟩
        rw [hQ.2.2 (chart k) (chart j) _ (hChartDomain k hk) (hChartDomain j hj),
          ih _ hj, hSeam j k hjk x hx]
    intro l t ht
    obtain ⟨j, hj⟩ := grid_cover hN ht.1
    rw [hAt l x hx t ht.2 j hj, hQ.2.2 l (chart j) t ht (hChartDomain j hj), hIdent j t hj]
  · intro l
    let last : Fin N := ⟨N - 1, by omega⟩
    have hLast : last.val + 1 = N := by dsimp only [last]; omega
    have hOne : (1 : ℝ) ∈ gridPiece N last := by
      change gridStart N last ≤ 1 ∧ 1 ≤ gridStart N (last.val + 1)
      rw [hLast, grid_last hN]
      exact ⟨grid_last hN ▸ grid_mono N last.isLt.le, le_rfl⟩
    have hEnd (x : E) (hx : x ∈ X) : x ∈ U (chart last) := by
      simpa only [one_smul] using hChart last x hx 1 hOne
    have hh := (hSmooth l (chart last)).mono
      (fun x (hx : x ∈ X ∩ U l) => ⟨hx.2, hEnd x hx.1⟩)
    have hpEnd := radial_matrix_contDiffOn_mul (hSolEndSmooth last) (hCarrySmooth last)
    apply (radial_matrix_contDiffOn_mul hh (hpEnd.mono inter_subset_left)).congr
    intro x hx
    have hPhase : gridPhase N last 1 = 1 := by
      have hTime : gridStart N (last.val + 1) = 1 := by rw [hLast, grid_last hN]
      exact hTime ▸ grid_phase_one hN last.val
    rw [hAt l x hx.1 1 (by simpa only [one_smul] using hx.2) last hOne, one_smul]
    simp only [piece, hPhase]

theorem the_actual_atlas_radial_transport_gives_its_same_global_su2_frame :
    ExpectedActualAtlasRadialTransportGivesItsSameGlobalSU2Frame.{u,v} := by
  classical
  intro E _ _ ι U A h i₀ hOpen hCover hOrigin hA hSu hSmooth hUnit hSelf hCycle hRow D solves
  have hLocal (x₀ : E) :=
    atlas_radial_solution_near E ι U A h i₀ x₀ hOpen hCover hOrigin hA hSu hSmooth hUnit hSelf hCycle hRow
  choose ε paths hε hSol hUnique hSmoothEnd using hLocal
  let P (i : ι) (x : E) (t : ℝ) := paths x i x t
  have hSolP (x : E) : radialSolves U A h i₀ x (fun i t => P i x t) :=
    hSol x x (Metric.mem_ball_self (hε x))
  have hUniqueP (x : E) (Q : ι → ℝ → Matrix2) (hQ : radialSolves U A h i₀ x Q)
      (i : ι) (t : ℝ) (ht : t ∈ radialDomain U i x) : Q i t = P i x t :=
    hUnique x x (Metric.mem_ball_self (hε x)) Q hQ i t ht
  refine ⟨P, hSolP, hUniqueP, ?_, ?_, ?_⟩
  · intro i
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    refine ⟨ball x (ε x), Metric.isOpen_ball, Metric.mem_ball_self (hε x), ?_⟩
    have hc := hSmoothEnd x i
    have hEq : EqOn (fun y => P i y 1) (fun y => paths x i y 1) (ball x (ε x) ∩ U i) := by
      intro y hy
      exact hUnique x y hy.1 _ (hSolP y) i 1
        ⟨by norm_num, by simpa only [one_smul] using hy.2⟩
    exact (hc.congr hEq).mono (fun y hy => ⟨hy.2, hy.1⟩)
  · intro i x hx
    exact (hSolP x).2.1 i 1 ⟨by norm_num, by simpa only [one_smul] using hx⟩ |>.1
  · intro i j x hi hj
    simpa only [one_smul] using (hSolP x).2.2 i j 1
      ⟨by norm_num, by simpa only [one_smul] using hi⟩
      ⟨by norm_num, by simpa only [one_smul] using hj⟩



end KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame
