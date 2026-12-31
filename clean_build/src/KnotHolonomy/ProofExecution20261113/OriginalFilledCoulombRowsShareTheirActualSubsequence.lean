import KnotHolonomy.ProofExecution20261113.OriginalL2JetRowsHaveTheirActualCommonWeakLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombRowsShareTheirActualSubsequence

universe u v w z

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev UnitL2 (W : Type u) [NormedAddCommGroup W] := Lp W 2 μ

abbrev UnitL3 (W : Type u) [NormedAddCommGroup W] := Lp W 3 μ

abbrev HilbertRows (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ W))

abbrev FirstRows (W : Type u) [NormedAddCommGroup W] := Fin 4 × Fin 4 → UnitL2 W

abbrev ForcingRows (Z : Type v) [NormedAddCommGroup Z] := Fin 6 → UnitL2 Z

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private def fiberCoordinates (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : W ≃L[ℝ] HilbertRows W :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

private theorem fiberIsSeparable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : TopologicalSpace.SeparableSpace W := by
  let e := fiberCoordinates W
  let _ : SecondCountableTopology W := e.toHomeomorph.secondCountableTopology
  infer_instance

private theorem unitL2SecondCountable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : SecondCountableTopology (UnitL2 W) := by
  let _ : TopologicalSpace.SeparableSpace W := fiberIsSeparable W
  exact MeasureTheory.Lp.SecondCountableTopology

theorem the_actual_unit_ball_has_its_dense_l2_tests :
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    ∃ d : ℕ → UnitL2 W, DenseRange d := by
  intro W _ _ _
  let _ : SecondCountableTopology (UnitL2 W) := unitL2SecondCountable W
  exact TopologicalSpace.exists_dense_seq (UnitL2 W)

theorem the_original_countable_tests_admit_one_strict_subsequence :
  ∀ (l : Filter ℕ) (P : ℕ → ℕ → Prop) (rate : ℕ → ℕ),
    l.NeBot → l ≤ atTop → (∀ j, ∀ᶠ n in l, P j n) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ k, rate k ≤ s k) ∧
      ∀ j k, j ≤ k → P j (s k) := by
  classical
  intro l P rate hNeBot hTop hP
  let _ : l.NeBot := hNeBot
  have hChoose (k B : ℕ) : ∃ n, B ≤ n ∧ ∀ j ≤ k, P j n := by
    have hFinite : ∀ᶠ n in l, ∀ j ∈ Finset.range (k + 1), P j n :=
      (eventually_all_finset _).mpr (fun j _ => hP j)
    have hAbove : ∀ᶠ n in l, B ≤ n := (eventually_ge_atTop B).filter_mono hTop
    exact (hAbove.and hFinite).exists.imp fun n hn => ⟨hn.1, fun j hj =>
      hn.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose next hNext using hChoose
  let s : ℕ → ℕ :=
    Nat.rec (next 0 (rate 0)) (fun k prev => next (k + 1) (max (prev + 1) (rate (k + 1))))
  refine ⟨s, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro k
    have hStep := (hNext (k + 1) (max (s k + 1) (rate (k + 1)))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (s k))
      ((le_max_left _ _).trans hStep)
  · intro k
    cases k with
    | zero => exact (hNext 0 (rate 0)).1
    | succ k =>
      exact (le_max_right _ _).trans (hNext (k + 1) (max (s k + 1) (rate (k + 1)))).1
  · intro j k hj
    cases k with
    | zero => exact (hNext 0 (rate 0)).2 j hj
    | succ k =>
      exact (hNext (k + 1) (max (s k + 1) (rate (k + 1)))).2 j hj

private theorem pairingGap {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : H →L[ℝ] ℝ) (M : ℝ) (hL : ‖L‖ ≤ M) (x y : H) :
    |L x - L y| ≤ M * dist x y := by
  rw [← map_sub, ← Real.norm_eq_abs, dist_eq_norm]
  exact L.le_of_opNorm_le hL (x - y)

theorem the_same_bounded_pairings_are_determined_by_dense_tests :
  ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (l : Filter ℕ) (d : ℕ → H) (L : ℕ → H →L[ℝ] ℝ) (L₀ : H →L[ℝ] ℝ) (M : ℝ),
    DenseRange d → (∀ n, ‖L n‖ ≤ M) → ‖L₀‖ ≤ M →
    (∀ j, Tendsto (fun n => L n (d j)) l (nhds (L₀ (d j)))) →
    ∀ ψ, Tendsto (fun n => L n ψ) l (nhds (L₀ ψ)) := by
  intro H _ _ l d L L₀ M hDense hL hL₀ hTests ψ
  have hM : 0 ≤ M := (norm_nonneg L₀).trans hL₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ : ℝ := ε / (4 * (M + 1))
  have hDen : 0 < 4 * (M + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hDense ψ δ hδ
  have hBudget : M * δ ≤ ε / 4 := by
    have heq : δ * (4 * (M + 1)) = ε := (div_mul_cancel₀ ε (ne_of_gt hDen))
    nlinarith only [heq, hδ]
  have hApprox : M * dist ψ (d j) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left hj.le hM).trans hBudget
  have hLimit : |L₀ ψ - L₀ (d j)| ≤ ε / 4 :=
    (pairingGap L₀ M hL₀ ψ (d j)).trans hApprox
  have hNear := Metric.tendsto_nhds.mp (hTests j) (ε / 2) (by linarith)
  filter_upwards [hNear] with n hn
  have hApproxN : |L n ψ - L n (d j)| ≤ ε / 4 :=
    (pairingGap (L n) M (hL n) ψ (d j)).trans hApprox
  rw [Real.dist_eq] at hn ⊢
  have hLeft := abs_sub_le (L n ψ) (L n (d j)) (L₀ ψ)
  have hMid := abs_sub_le (L n (d j)) (L₀ (d j)) (L₀ ψ)
  rw [abs_sub_comm (L₀ (d j)) (L₀ ψ)] at hMid
  linarith only [hLeft, hMid, hLimit, hApproxN, hn]

private def hilbertTest {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H x

private theorem hilbertTestApply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : H) : hilbertTest x y = inner ℝ y x := by
  exact InnerProductSpace.toDual_apply_apply.trans (real_inner_comm _ _)

private theorem hilbertTestNorm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : ‖hilbertTest x‖ = ‖x‖ :=
  (InnerProductSpace.toDual ℝ H).norm_map x

theorem the_actual_hilbert_rows_keep_all_tests_on_one_subsequence :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (l : Filter ℕ) (x : ℕ → H) (y : H) (M : ℝ)
    (rate : ℕ → ℕ),
      l.NeBot → l ≤ atTop → (∀ n, ‖x n‖ ≤ M) → ‖y‖ ≤ M →
      (∀ ψ, Tendsto (fun n => inner ℝ ψ (x n)) l (nhds (inner ℝ ψ y))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ k, rate k ≤ s k) ∧
        ∀ ψ, Tendsto (fun k => inner ℝ ψ (x (s k))) atTop (nhds (inner ℝ ψ y)) := by
  intro H _ _ _ _ l x y M rate hNeBot hTop hx hy hWeak
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  let P (cap n : ℕ) : Prop :=
    ∀ j ∈ Finset.range (cap + 1),
      dist (hilbertTest (x n) (d j)) (hilbertTest y (d j)) < 1 / ((cap : ℝ) + 1)
  have hP (cap : ℕ) : ∀ᶠ n in l, P cap n := by
    apply (eventually_all_finset _).mpr
    intro j _
    have hRadius : 0 < (1 : ℝ) / ((cap : ℝ) + 1) := by positivity
    have hTest : Tendsto (fun n => hilbertTest (x n) (d j)) l (𝓝 (hilbertTest y (d j))) := by
      simpa only [hilbertTestApply] using hWeak (d j)
    exact Metric.tendsto_nhds.mp hTest _ hRadius
  obtain ⟨s, hs, hRate, hHit⟩ := the_original_countable_tests_admit_one_strict_subsequence l P rate hNeBot hTop hP
  have hDenseTest (j : ℕ) :
      Tendsto (fun k => hilbertTest (x (s k)) (d j)) atTop (𝓝 (hilbertTest y (d j))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hDecay := Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
    filter_upwards [eventually_ge_atTop j, hDecay] with k hj hk
    have hSmall := hHit k k le_rfl j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hRadius : 1 / ((k : ℝ) + 1) < ε :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hk)
    exact hSmall.trans hRadius
  have hAll := the_same_bounded_pairings_are_determined_by_dense_tests H atTop d
    (fun k => hilbertTest (x (s k))) (hilbertTest y) M hd
    (fun k => (hilbertTestNorm (x (s k))).trans_le (hx (s k)))
    ((hilbertTestNorm y).trans_le hy) hDenseTest
  exact ⟨s, hs, hRate, fun ψ => by simpa only [hilbertTestApply] using hAll ψ⟩

private theorem coordinateInverse {W : Type u} {Y : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : W ≃L[ℝ] Y) (f : UnitL2 W) :
    e.symm.toContinuousLinearMap.compLpL 2 μ (e.toContinuousLinearMap.compLpL 2 μ f) = f := by
  apply Lp.ext
  filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL
      (e.toContinuousLinearMap.compLpL 2 μ f), e.toContinuousLinearMap.coeFn_compLpL f] with x hx hy
  exact hx.trans ((congrArg e.symm hy).trans (e.symm_apply_apply (f x)))

private def l2Coordinates {W : Type u} {Y : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : W ≃L[ℝ] Y) : UnitL2 W ≃L[ℝ] UnitL2 Y :=
  ContinuousLinearEquiv.equivOfInverse
    (e.toContinuousLinearMap.compLpL 2 μ) (e.symm.toContinuousLinearMap.compLpL 2 μ)
    (coordinateInverse e) (coordinateInverse e.symm)

theorem the_actual_unit_ball_rows_have_their_exact_hilbert_coordinates :
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    ∃ (e : W ≃L[ℝ] HilbertRows W) (T : UnitL2 W ≃L[ℝ] UnitL2 (HilbertRows W)),
      (∀ f : UnitL2 W, (fun x => T f x) =ᵐ[μ] fun x => e (f x)) ∧
      ∀ g : UnitL2 (HilbertRows W), (fun x => T.symm g x) =ᵐ[μ] fun x => e.symm (g x) := by
  intro W _ _ _
  let e := fiberCoordinates W
  let T := l2Coordinates e
  refine ⟨e, T, ?_, ?_⟩
  · exact fun f => e.toContinuousLinearMap.coeFn_compLpL f
  · exact fun f => e.symm.toContinuousLinearMap.coeFn_compLpL f

theorem the_actual_paired_rows_have_one_same_index_read :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ι : Type w) (κ : Type z) [Fintype ι] [Fintype κ],
    ∃ T : ((ι → UnitL2 W) × (κ → UnitL2 Z)) ≃L[ℝ]
          WithLp 2 (PiLp 2 (fun _ : ι => UnitL2 (HilbertRows W)) ×
                  PiLp 2 (fun _ : κ => UnitL2 (HilbertRows Z))),
      ∃ (a : W ≃L[ℝ] HilbertRows W) (b : Z ≃L[ℝ] HilbertRows Z),
        (∀ A i, (fun x => (WithLp.ofLp (T A)).1 i x) =ᵐ[μ] fun x => a (A.1 i x)) ∧
         ∀ A j, (fun x => (WithLp.ofLp (T A)).2 j x) =ᵐ[μ] fun x => b (A.2 j x) := by
  intro W Z _ _ _ _ _ _ ι κ _ _
  obtain ⟨a, A, hA, _⟩ := the_actual_unit_ball_rows_have_their_exact_hilbert_coordinates W
  obtain ⟨b, B, hB, _⟩ := the_actual_unit_ball_rows_have_their_exact_hilbert_coordinates Z
  let U := UnitL2 (HilbertRows W)
  let V := UnitL2 (HilbertRows Z)
  let X := PiLp 2 (fun _ : ι => U)
  let Y := PiLp 2 (fun _ : κ => V)
  let eA : (ι → UnitL2 W) ≃L[ℝ] X :=
    (ContinuousLinearEquiv.piCongrRight (fun _ : ι => A)).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => U)).symm
  let eB : (κ → UnitL2 Z) ≃L[ℝ] Y :=
    (ContinuousLinearEquiv.piCongrRight (fun _ : κ => B)).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => V)).symm
  let T := (eA.prodCongr eB).trans (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm
  exact ⟨T, a, b, fun x i => hA (x.1 i), fun x j => hB (x.2 j)⟩

private theorem coordinateWeakSubsequence
    (P : Type u) (H : Type v) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : P ≃L[ℝ] H)
    (a : ℕ → P) (a₀ : P) (M : ℝ) (l : Filter ℕ) (rate : ℕ → ℕ)
    (hNeBot : l.NeBot) (hTop : l ≤ atTop) (hBound : ∀ n, ‖a n‖ ≤ M) (hBound₀ : ‖a₀‖ ≤ M)
    (hWeak : ∀ ψ : P →L[ℝ] ℝ, Tendsto (fun n => ψ (a n)) l (𝓝 (ψ a₀))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ k, rate k ≤ s k) ∧
      ∀ ψ : P →L[ℝ] ℝ, Tendsto (fun k => ψ (a (s k))) atTop (𝓝 (ψ a₀)) := by
  let A : P →L[ℝ] H := T.toContinuousLinearMap
  let R : H →L[ℝ] P := T.symm.toContinuousLinearMap
  let x : ℕ → H := fun n => A (a n)
  let y : H := A a₀
  let N : ℝ := ‖A‖ * M
  have hNorm (p : P) (hp : ‖p‖ ≤ M) : ‖A p‖ ≤ N :=
    (A.le_opNorm p).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg A))
  have hPair (ψ : H) : Tendsto (fun n => inner ℝ ψ (x n)) l (𝓝 (inner ℝ ψ y)) := by
    let φ := (InnerProductSpace.toDual ℝ H ψ).comp A
    simpa only [φ, x, y, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] using hWeak φ
  obtain ⟨s, hs, hRate, hTest⟩ := the_actual_hilbert_rows_keep_all_tests_on_one_subsequence
    H l x y N rate hNeBot hTop (fun n => hNorm _ (hBound n)) (hNorm a₀ hBound₀) hPair
  refine ⟨s, hs, hRate, fun ψ => ?_⟩
  let φ : H →L[ℝ] ℝ := ψ.comp R
  have hRecover (p : P) : R (A p) = p := T.symm_apply_apply p
  simpa only [InnerProductSpace.toDual_symm_apply, φ, x, y, ContinuousLinearMap.comp_apply,
    hRecover] using hTest ((InnerProductSpace.toDual ℝ H).symm φ)

private theorem normPairLeSum {P : Type u} {Q : Type v}
    [NormedAddCommGroup P] [NormedAddCommGroup Q] (p : P) (q : Q) :
    ‖(p, q)‖ ≤ ‖p‖ + ‖q‖ := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg q)) (le_add_of_nonneg_left (norm_nonneg p))

theorem the_same_physical_weak_filter_has_one_original_subsequence :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ι : Type w) (κ : Type z) [Fintype ι] [Fintype κ]
    (a : ℕ → ι → UnitL2 W) (b : ℕ → κ → UnitL2 Z)
    (a₀ : ι → UnitL2 W) (b₀ : κ → UnitL2 Z) (M : ℝ) (l : Filter ℕ) (rate : ℕ → ℕ),
    l.NeBot → l ≤ atTop → (∀ n, ‖a n‖ + ‖b n‖ ≤ M) → ‖a₀‖ + ‖b₀‖ ≤ M →
    (∀ ψ : ((ι → UnitL2 W) × (κ → UnitL2 Z)) →L[ℝ] ℝ,
      Tendsto (fun n => ψ (a n,b n)) l (nhds (ψ (a₀,b₀)))) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ k, rate k ≤ s k) ∧
      ∀ ψ : ((ι → UnitL2 W) × (κ → UnitL2 Z)) →L[ℝ] ℝ,
        Tendsto (fun k => ψ (a (s k),b (s k))) atTop (nhds (ψ (a₀,b₀))) := by
  intro W Z _ _ _ _ _ _ ι κ _ _ a b a₀ b₀ M l rate hNeBot hTop hBound hBound₀ hWeak
  obtain ⟨T, _, _, _, _⟩ := the_actual_paired_rows_have_one_same_index_read W Z ι κ
  let P := (ι → UnitL2 W) × (κ → UnitL2 Z)
  let U := UnitL2 (HilbertRows W)
  let V := UnitL2 (HilbertRows Z)
  let H := WithLp 2 (PiLp 2 (fun _ : ι => U) × PiLp 2 (fun _ : κ => V))
  let _ : SecondCountableTopology (UnitL2 W) := unitL2SecondCountable W
  let _ : SecondCountableTopology (UnitL2 Z) := unitL2SecondCountable Z
  let _ : SecondCountableTopology H := T.symm.toHomeomorph.secondCountableTopology
  let x : ℕ → P := fun n => (a n, b n)
  have hX (n : ℕ) : ‖x n‖ ≤ M := (normPairLeSum (a n) (b n)).trans (hBound n)
  exact coordinateWeakSubsequence P H T x (a₀, b₀) M l rate hNeBot hTop hX
    ((normPairLeSum a₀ b₀).trans hBound₀) hWeak

theorem the_actual_l2_rows_supply_their_common_subsequence :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ι : Type w) (κ : Type z) [Fintype ι] [Fintype κ]
    (a : ℕ → ι → UnitL2 W) (b : ℕ → κ → UnitL2 Z) (M : ℝ) (rate : ℕ → ℕ),
    0 ≤ M → (∀ n, ‖a n‖ + ‖b n‖ ≤ M) →
    ∃ (s : ℕ → ℕ) (a₀ : ι → UnitL2 W) (b₀ : κ → UnitL2 Z),
      StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖a₀‖ + ‖b₀‖ ≤ M ∧
      ∀ ψ : ((ι → UnitL2 W) × (κ → UnitL2 Z)) →L[ℝ] ℝ,
        Tendsto (fun k => ψ (a (s k),b (s k))) atTop (nhds (ψ (a₀,b₀))) := by
  intro W Z _ _ _ _ _ _ ι κ _ _ a b M rate hM hBound
  obtain ⟨l, a₀, b₀, hNeBot, hTop, hWeak, hBound₀, _⟩ :=
    OriginalL2JetRowsHaveTheirActualCommonWeakLimit.the_same_l2_jet_rows_have_their_actual_common_weak_limit
      W Z ι κ a b M hM hBound
  obtain ⟨s, hs, hRate, hTests⟩ := the_same_physical_weak_filter_has_one_original_subsequence
    W Z ι κ a b a₀ b₀ M l rate hNeBot hTop hBound hBound₀ hWeak
  exact ⟨s, a₀, b₀, hs, hRate, hBound₀, hTests⟩

private theorem alongStrictSubsequence {Y : Type u} [TopologicalSpace Y]
    (a : ℕ → Y) (a₀ : Y) (s : ℕ → ℕ) (hs : StrictMono s) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (a ∘ s) atTop (𝓝 a₀) :=
  ha.comp hs.tendsto_atTop

theorem the_same_strict_subsequence_keeps_strong_coulomb_and_error :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedAddCommGroup Z]
    (a : ℕ → Fin 4 → UnitL3 W) (a₀ : Fin 4 → UnitL3 W)
    (e : ℕ → ForcingRows Z) (s : ℕ → ℕ),
    StrictMono s → Tendsto a atTop (nhds a₀) → Tendsto e atTop (nhds 0) →
    Tendsto (a ∘ s) atTop (nhds a₀) ∧ Tendsto (e ∘ s) atTop (nhds 0) := by
  intro W Z _ _ a a₀ e s hs ha he
  exact ⟨alongStrictSubsequence a a₀ s hs ha, alongStrictSubsequence e 0 s hs he⟩

private theorem testsWithVanishingSecondSlot
    (P : Type u) (Q : Type v) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (a : ℕ → P) (b e : ℕ → Q) (a₀ : P) (b₀ : Q)
    (he : Tendsto e atTop (𝓝 0))
    (hWeak : ∀ ψ : (P × Q) →L[ℝ] ℝ,
      Tendsto (fun k => ψ (a k, b k)) atTop (𝓝 (ψ (a₀, b₀)))) (ψ : (P × Q) →L[ℝ] ℝ) :
    Tendsto (fun k => ψ (a k, b k + e k)) atTop (𝓝 (ψ (a₀, b₀))) := by
  let test : Q →L[ℝ] ℝ := ψ.comp (ContinuousLinearMap.inr ℝ P Q)
  have hAt : Tendsto test (𝓝 (0 : Q)) (𝓝 (test 0)) := test.continuous.tendsto 0
  have hError : Tendsto (fun k => test (e k)) atTop (𝓝 (test 0)) := hAt.comp he
  rw [map_zero] at hError
  have hAdd : Tendsto (fun k => ψ (a k, b k) + test (e k)) atTop (𝓝 (ψ (a₀, b₀))) := by
    simpa only [add_zero] using (hWeak ψ).add hError
  refine hAdd.congr fun k => ?_
  change ψ (a k, b k) + ψ (0, e k) = ψ (a k, b k + e k)
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero]

theorem the_actual_vanishing_seam_errors_preserve_the_same_weak_tests :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : ℕ → FirstRows W) (b e : ℕ → ForcingRows Z)
    (a₀ : FirstRows W) (b₀ : ForcingRows Z) (s : ℕ → ℕ),
    Tendsto (e ∘ s) atTop (nhds 0) →
    (∀ ψ : (FirstRows W × ForcingRows Z) →L[ℝ] ℝ,
      Tendsto (fun k => ψ (a (s k),b (s k))) atTop (nhds (ψ (a₀,b₀)))) →
    ∀ ψ : (FirstRows W × ForcingRows Z) →L[ℝ] ℝ,
      Tendsto (fun k => ψ (a (s k),b (s k)+e (s k))) atTop (nhds (ψ (a₀,b₀))) := by
  intro W Z _ _ _ _ a b e a₀ b₀ s he hWeak ψ
  exact testsWithVanishingSecondSlot (FirstRows W) (ForcingRows Z)
    (a ∘ s) (b ∘ s) (e ∘ s) a₀ b₀ he hWeak ψ

private theorem dualEvaluationLe {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ψ : P →L[ℝ] ℝ) (hψ : ‖ψ‖ ≤ 1) (p : P) : ψ p ≤ ‖p‖ := by
  calc
    ψ p ≤ ‖ψ p‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (ψ p)
    _ ≤ 1 * ‖p‖ := ψ.le_of_opNorm_le hψ p
    _ = ‖p‖ := one_mul _

private theorem lowerNormSumOfTests
    (P : Type u) (Q : Type v) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (a : ℕ → P) (b : ℕ → Q) (a₀ : P) (b₀ : Q) (R : ℕ → ℝ) (r : ℝ)
    (hWeak : ∀ ψ : (P × Q) →L[ℝ] ℝ,
      Tendsto (fun k => ψ (a k, b k)) atTop (𝓝 (ψ (a₀, b₀))))
    (hR : Tendsto R atTop (𝓝 r))
    (hBound : ∀ᶠ k in atTop, ‖a k‖ + ‖b k‖ ≤ R k) :
    ‖a₀‖ + ‖b₀‖ ≤ r := by
  obtain ⟨φ, hφ, hA⟩ := exists_dual_vector'' ℝ a₀
  obtain ⟨χ, hχ, hB⟩ := exists_dual_vector'' ℝ b₀
  let ψ : (P × Q) →L[ℝ] ℝ :=
    φ.comp (ContinuousLinearMap.fst ℝ P Q) + χ.comp (ContinuousLinearMap.snd ℝ P Q)
  have hψ (p : P) (q : Q) : ψ (p, q) = φ p + χ q := rfl
  have hLim := hWeak ψ
  change φ a₀ = ‖a₀‖ at hA
  change χ b₀ = ‖b₀‖ at hB
  rw [hψ, hA, hB] at hLim
  apply le_of_tendsto_of_tendsto hLim hR
  filter_upwards [hBound] with k hk
  rw [hψ]
  exact (add_le_add (dualEvaluationLe φ hφ (a k)) (dualEvaluationLe χ hχ (b k))).trans hk

theorem the_actual_physical_rows_keep_the_original_lower_norm_bound :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : ℕ → FirstRows W) (b : ℕ → ForcingRows Z) (a₀ : FirstRows W)
    (b₀ : ForcingRows Z) (s : ℕ → ℕ) (B : ℕ → ℝ) (B₀ : ℝ),
    (∀ ψ : (FirstRows W × ForcingRows Z) →L[ℝ] ℝ,
      Tendsto (fun k => ψ (a (s k),b (s k))) atTop (nhds (ψ (a₀,b₀)))) →
    Tendsto (B ∘ s) atTop (nhds B₀) →
    (∀ᶠ k in atTop, ‖a (s k)‖ + ‖b (s k)‖ ≤ B (s k)) →
    ‖a₀‖ + ‖b₀‖ ≤ B₀ := by
  intro W Z _ _ _ _ a b a₀ b₀ s B B₀ hWeak hLim hBound
  exact lowerNormSumOfTests (FirstRows W) (ForcingRows Z)
    (a ∘ s) (b ∘ s) a₀ b₀ (B ∘ s) B₀ hWeak hLim hBound

theorem the_same_filled_coulomb_rows_use_one_original_physical_subsequence :
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (a : ℕ → Fin 4 → UnitL3 W) (a₀ : Fin 4 → UnitL3 W) (J : ℕ → FirstRows W)
    (b e : ℕ → ForcingRows Z) (M : ℝ) (rate : ℕ → ℕ),
    Tendsto a atTop (nhds a₀) → Tendsto e atTop (nhds 0) →
    0 ≤ M → (∀ n, ‖J n‖ + ‖b n‖ ≤ M) →
    ∃ (s : ℕ → ℕ) (J₀ : FirstRows W) (b₀ : ForcingRows Z),
      StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖J₀‖ + ‖b₀‖ ≤ M ∧
      Tendsto (a ∘ s) atTop (nhds a₀) ∧ Tendsto (e ∘ s) atTop (nhds 0) ∧
      (∀ ψ : (FirstRows W × ForcingRows Z) →L[ℝ] ℝ,
        Tendsto (fun k => ψ (J (s k),b (s k))) atTop (nhds (ψ (J₀,b₀)))) ∧
      ∀ ψ : (FirstRows W × ForcingRows Z) →L[ℝ] ℝ,
        Tendsto (fun k => ψ (J (s k),b (s k)+e (s k))) atTop (nhds (ψ (J₀,b₀))) := by
  intro W Z _ _ _ _ _ _ a a₀ J b e M rate ha he hM hBound
  obtain ⟨s, J₀, b₀, hs, hRate, hLimit, hTests⟩ :=
    the_actual_l2_rows_supply_their_common_subsequence W Z (Fin 4 × Fin 4) (Fin 6) J b M rate hM hBound
  obtain ⟨hStrong, hSeam⟩ := the_same_strict_subsequence_keeps_strong_coulomb_and_error W Z a a₀ e s hs ha he
  exact ⟨s, J₀, b₀, hs, hRate, hLimit, hStrong, hSeam, hTests,
    the_actual_vanishing_seam_errors_preserve_the_same_weak_tests W Z J b e J₀ b₀ s hSeam hTests⟩

end KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombRowsShareTheirActualSubsequence
