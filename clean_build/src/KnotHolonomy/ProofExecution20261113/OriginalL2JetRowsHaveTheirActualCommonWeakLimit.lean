import KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4200000

namespace KnotHolonomy.ProofExecution20261113.OriginalL2JetRowsHaveTheirActualCommonWeakLimit

universe u v w z

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ)

def ExpectedActualL2JetRowsHaveTheirCommonWeakLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) (Z : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ι : Type w) (κ : Type z) [Fintype ι] [Fintype κ]
    (a : ℕ → ι → Lp W 2 μ) (b : ℕ → κ → Lp Z 2 μ) (M : ℝ),
    0 ≤ M → (∀ n, ‖a n‖ + ‖b n‖ ≤ M) →
    ∃ (l : Filter ℕ) (a₀ : ι → Lp W 2 μ) (b₀ : κ → Lp Z 2 μ),
      l.NeBot ∧ l ≤ atTop ∧
      (∀ φ : ((ι → Lp W 2 μ) × (κ → Lp Z 2 μ)) →L[ℝ] ℝ,
        Tendsto (fun n => φ (a n, b n)) l (nhds (φ (a₀, b₀)))) ∧
      ‖a₀‖ + ‖b₀‖ ≤ M ∧
      ∀ (R : ℕ → ℝ) (r : ℝ), Tendsto R l (nhds r) →
        (∀ᶠ n in l, ‖a n‖ + ‖b n‖ ≤ R n) → ‖a₀‖ + ‖b₀‖ ≤ r

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
  (HilbertCoordinates the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads)
open OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits
  (the_same_finite_hilbert_ball_has_its_actual_common_weak_cluster)

open private leftInclusion rightInclusion from
  KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev L₂ (U : Type*) [NormedAddCommGroup U] := Lp U 2 μ

private abbrev transportL2 {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V) : L₂ U →L[ℝ] L₂ V :=
  L.compLpL 2 μ

private theorem transport_back {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : U ≃L[ℝ] V) (a : L₂ U) :
    transportL2 e.symm.toContinuousLinearMap (transportL2 e.toContinuousLinearMap a) = a := by
  apply Lp.ext
  filter_upwards
      [e.symm.toContinuousLinearMap.coeFn_compLpL (transportL2 e.toContinuousLinearMap a),
        e.toContinuousLinearMap.coeFn_compLpL a] with x hx hy
  exact (hx.trans (congrArg e.symm hy)).trans (e.symm_apply_apply (a x))

private theorem all_tests_of_finite_hilbert_family {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    (l : Filter ℕ) (u : ℕ → ι → H) (v : ι → H)
    (hWeak : ∀ i (ψ : H), Tendsto (fun n => inner ℝ ψ (u n i)) l (𝓝 (inner ℝ ψ (v i))))
    (φ : (ι → H) →L[ℝ] ℝ) :
    Tendsto (fun n => φ (u n)) l (𝓝 (φ v)) := by
  classical
  let tests (i : ι) := φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => H) i)
  have hSlot (i : ι) : Tendsto (fun n => tests i (u n i)) l (𝓝 (tests i (v i))) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using
      hWeak i ((InnerProductSpace.toDual ℝ H).symm (tests i))
  have hSum : Tendsto (fun n => ∑ i : ι, tests i (u n i)) l (𝓝 (∑ i : ι, tests i (v i))) :=
    tendsto_finsetSum Finset.univ fun i _ => hSlot i
  simpa only [tests, ContinuousLinearMap.sum_comp_single] using hSum

private theorem dual_unit_le_norm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (φ : P →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (x : P) : φ x ≤ ‖x‖ := by
  calc
    φ x ≤ ‖φ x‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (φ x)
    _ ≤ 1 * ‖x‖ := φ.le_of_opNorm_le hφ x
    _ = ‖x‖ := one_mul _

private theorem original_norm_sum_lower_bound {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (l : Filter ℕ) (hl : l.NeBot) (a : ℕ → P) (b : ℕ → Q) (a₀ : P) (b₀ : Q)
    (hWeak : ∀ φ : (P × Q) →L[ℝ] ℝ,
      Tendsto (fun n => φ (a n, b n)) l (𝓝 (φ (a₀, b₀)))) :
    ∀ (R : ℕ → ℝ) (r : ℝ), Tendsto R l (𝓝 r) →
      (∀ᶠ n in l, ‖a n‖ + ‖b n‖ ≤ R n) → ‖a₀‖ + ‖b₀‖ ≤ r := by
  obtain ⟨φ₁, h₁, ha₀⟩ := exists_dual_vector'' ℝ a₀
  obtain ⟨φ₂, h₂, hb₀⟩ := exists_dual_vector'' ℝ b₀
  change φ₁ a₀ = ‖a₀‖ at ha₀
  change φ₂ b₀ = ‖b₀‖ at hb₀
  let φ : (P × Q) →L[ℝ] ℝ :=
    φ₁.comp (ContinuousLinearMap.fst ℝ P Q) + φ₂.comp (ContinuousLinearMap.snd ℝ P Q)
  have hφ (x : P) (y : Q) : φ (x, y) = φ₁ x + φ₂ y := rfl
  have hLimit := hWeak φ
  rw [hφ, ha₀, hb₀] at hLimit
  let _ : l.NeBot := hl
  intro R r hR hBound
  apply le_of_tendsto_of_tendsto hLimit hR
  filter_upwards [hBound] with n hn
  rw [hφ]
  exact (add_le_add (dual_unit_le_norm φ₁ h₁ (a n)) (dual_unit_le_norm φ₂ h₂ (b n))).trans hn

theorem the_same_l2_jet_rows_have_their_actual_common_weak_limit :
    ExpectedActualL2JetRowsHaveTheirCommonWeakLimit.{u,v,w,z} := by
  intro W Z _ _ _ _ _ _ ι κ _ _ a b M hM hBound
  obtain ⟨e, _, _, _⟩ := the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads W
  obtain ⟨f, _, _, _⟩ := the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads Z
  let H := L₂ (HilbertCoordinates W)
  let I := L₂ (HilbertCoordinates Z)
  let J := WithLp 2 (H × I)
  let putA : L₂ W →L[ℝ] J := (leftInclusion H I).comp (transportL2 e.toContinuousLinearMap)
  let putB : L₂ Z →L[ℝ] J := (rightInclusion H I).comp (transportL2 f.toContinuousLinearMap)
  let takeA : J →L[ℝ] L₂ W := (transportL2 e.symm.toContinuousLinearMap).comp (WithLp.fstL 2 ℝ H I)
  let takeB : J →L[ℝ] L₂ Z := (transportL2 f.symm.toContinuousLinearMap).comp (WithLp.sndL 2 ℝ H I)
  let S := max ‖putA‖ ‖putB‖
  have hS : 0 ≤ S := (norm_nonneg putA).trans (le_max_left _ _)
  let samples (n : ℕ) : ι ⊕ κ → J :=
    Sum.elim (fun i => putA (a n i)) (fun i => putB (b n i))
  have hSample (n : ℕ) (i : ι ⊕ κ) : ‖samples n i‖ ≤ S * M := by
    cases i with
    | inl i =>
      have hRow : ‖a n i‖ ≤ M := (norm_le_pi_norm (a n) i).trans
        ((le_add_of_nonneg_right (norm_nonneg (b n))).trans (hBound n))
      exact (putA.le_of_opNorm_le (le_max_left _ _) (a n i)).trans
        (mul_le_mul_of_nonneg_left hRow hS)
    | inr i =>
      have hRow : ‖b n i‖ ≤ M := (norm_le_pi_norm (b n) i).trans
        ((le_add_of_nonneg_left (norm_nonneg (a n))).trans (hBound n))
      exact (putB.le_of_opNorm_le (le_max_right _ _) (b n i)).trans
        (mul_le_mul_of_nonneg_left hRow hS)
  obtain ⟨l, values, hl, hTop, _, hWeak⟩ :=
    the_same_finite_hilbert_ball_has_its_actual_common_weak_cluster J (ι ⊕ κ) samples
      (S * M) (mul_nonneg hS hM) hSample
  let recover : (ι ⊕ κ → J) →L[ℝ] ((ι → L₂ W) × (κ → L₂ Z)) :=
    (ContinuousLinearMap.pi (fun i : ι => takeA.comp (ContinuousLinearMap.proj (Sum.inl i)))).prod
      (ContinuousLinearMap.pi (fun i : κ => takeB.comp (ContinuousLinearMap.proj (Sum.inr i))))
  let a₀ : ι → L₂ W := (recover values).1
  let b₀ : κ → L₂ Z := (recover values).2
  have hRecover (n : ℕ) : recover (samples n) = (a n, b n) := by
    apply Prod.ext
    · funext i
      exact transport_back e (a n i)
    · funext i
      exact transport_back f (b n i)
  have hTests (φ : ((ι → L₂ W) × (κ → L₂ Z)) →L[ℝ] ℝ) :
      Tendsto (fun n => φ (a n, b n)) l (𝓝 (φ (a₀, b₀))) := by
    simpa only [ContinuousLinearMap.comp_apply, hRecover] using
      all_tests_of_finite_hilbert_family l samples values hWeak (φ.comp recover)
  have hNormLimit := original_norm_sum_lower_bound l hl a b a₀ b₀ hTests
  exact ⟨l, a₀, b₀, hl, hTop, hTests,
    hNormLimit (fun _ => M) M tendsto_const_nhds (Eventually.of_forall hBound), hNormLimit⟩


end KnotHolonomy.ProofExecution20261113.OriginalL2JetRowsHaveTheirActualCommonWeakLimit
