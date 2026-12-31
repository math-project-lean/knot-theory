import KnotHolonomy.ProofExecution20261113.OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped _root_.Topology ContDiff BigOperators Classical Matrix Matrix.Norms.Elementwise
open scoped BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (the_actual_special_unitary_chart_matrices_have_their_uniform_bounds)

namespace KnotHolonomy.ProofExecution20261113.OriginalAllRelativeSeamMatricesHaveOneUniformCompactSelection

private def extractReal : C →L[ℝ] ℝ := EuclideanSpace.proj (0, 0)

private def testCoordinate {ι : Type} (d : Module.Basis ι ℝ Matrix2) (i : ι) :
    Matrix2 →L[ℝ] C :=
  (d.coord i).toContinuousLinearMap.smulRight (EuclideanSpace.single (0, 0) 1)

private theorem recoverCoordinate {ι : Type} (d : Module.Basis ι ℝ Matrix2)
    (i : ι) (u : Matrix2) :
    extractReal (testCoordinate d i u) = d.repr u i := by
  have h : extractReal (EuclideanSpace.single (0, 0) 1) = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  rw [testCoordinate, ContinuousLinearMap.smulRight_apply, map_smul, h, smul_eq_mul, mul_one]
  rfl

private theorem coordinateBound {ι : Type} (d : Module.Basis ι ℝ Matrix2)
    (i : ι) (x : E4) (f : ℕ → E4 → Matrix2) (hf : StrongReadAt 3 x f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 x, ∀ n, ‖d.repr (f n z) i‖ ≤ B := by
  obtain ⟨R, hR, _, hdata⟩ := hf (testCoordinate d i)
  obtain ⟨B, hB, hval⟩ := hdata.2.1
  refine ⟨‖extractReal‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hR] with z hz
  intro n
  rw [← recoverCoordinate]
  exact (extractReal.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hval n z hz) (norm_nonneg _))

private theorem matrixBound (x : E4) (f : ℕ → E4 → Matrix2)
    (hf : StrongReadAt 3 x f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 x, ∀ n, ‖f n z‖ ≤ B := by
  let d := Module.finBasis ℝ Matrix2
  choose B hB he using fun i => coordinateBound d i x f hf
  refine ⟨∑ i, B i * ‖d i‖,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hB i) (norm_nonneg _)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with z hz
  intro n
  calc
    ‖f n z‖ = ‖∑ i, d.repr (f n z) i • d i‖ := by rw [d.sum_repr]
    _ ≤ ∑ i, ‖d.repr (f n z) i • d i‖ := norm_sum_le _ _
    _ ≤ ∑ i, B i * ‖d i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hz i n) (norm_nonneg _)

private theorem compactMatrixBound (K : Set E4) (hK : IsCompact K)
    (f : ℕ → E4 → Matrix2) (hf : ∀ x ∈ K, StrongReadAt 3 x f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ K, ‖f n z‖ ≤ B := by
  apply hK.induction_on
    (p := fun S => ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ B)
  · exact ⟨0, le_rfl, fun _ _ hz => False.elim hz⟩
  · rintro s t hst ⟨B, hB, hb⟩
    exact ⟨B, hB, fun n z hz => hb n z (hst hz)⟩
  · rintro s t ⟨B, hB, hb⟩ ⟨D, _, hd⟩
    refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
    rintro n z (hz | hz)
    · exact (hb n z hz).trans (le_max_left _ _)
    · exact (hd n z hz).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨B, hB, he⟩ := matrixBound x f (hf x hx)
    exact ⟨{z | ∀ n, ‖f n z‖ ≤ B}, mem_nhdsWithin_of_mem_nhds he,
      B, hB, fun n _ hz => hz n⟩

private theorem compactAllRows (K : Set E4) (hK : IsCompact K)
    (b : Fin 4 → ℕ → E4 → Matrix2)
    (hb : ∀ x ∈ K, ∀ j, StrongReadAt 3 x (b j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j, ∀ z ∈ K, ‖b j n z‖ ≤ B := by
  choose D hD hd using fun j =>
    compactMatrixBound K hK (b j) (fun x hx => hb x hx j)
  refine ⟨∑ j, D j, Finset.sum_nonneg (fun j _ => hD j), ?_⟩
  intro n j z hz
  exact (hd j n z hz).trans
    (Finset.single_le_sum (f := D) (fun k _ => hD k) (Finset.mem_univ j))

private theorem unitBound {X : Matrix2}
    (hx : X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ‖X‖ ≤ 1 ∧ ‖star X‖ ≤ 1 := by
  let U : SU2 := ⟨X, hx⟩
  exact the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.1 U

private theorem derivativeBound (K : Set E4) (hK : IsCompact K)
    (A : ℕ → E4 → Matrix2) (b c : Fin 4 → ℕ → E4 → Matrix2)
    (hu : ∀ n, ∀ z ∈ K, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hr : ∀ z ∈ K, ∀ j, StrongReadAt 3 z (b j) ∧ StrongReadAt 3 z (c j))
    (he : ∀ n, ∀ z ∈ K, ∀ j, fderiv ℝ (A n) z (S4StereographicMetric.basis j) =
      A n z * b j n z - c j n z * A n z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n j, ∀ z ∈ K,
      ‖fderiv ℝ (A n) z (S4StereographicMetric.basis j)‖ ≤ D := by
  obtain ⟨B, hB, hb⟩ := compactAllRows K hK b (fun z hz j => (hr z hz j).1)
  obtain ⟨D, hD, hd⟩ := compactAllRows K hK c (fun z hz j => (hr z hz j).2)
  obtain ⟨_, L, hL, _, hm⟩ :=
    the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  refine ⟨L * 1 * B + L * D * 1, by positivity, ?_⟩
  intro n j z hz
  have ha := (unitBound (hu n z hz)).1
  rw [he n z hz j]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (hm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha hL.le)
      (hb n j z hz) (norm_nonneg _) (by positivity))
  · exact (hm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hd n j z hz) hL.le)
      ha (norm_nonneg _) (by positivity))

private theorem compactWindow (O K : Set E4)
    (A : ℕ → E4 → Matrix2) (b c : Fin 4 → ℕ → E4 → Matrix2)
    (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (ha : ∀ n, ContDiffOn ℝ 1 (A n) O)
    (hu : ∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hr : ∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j) ∧ StrongReadAt 3 z (c j))
    (he : ∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (A n) z (S4StereographicMetric.basis j) =
      A n z * b j n z - c j n z * A n z) :
    ∃ h : ℕ → (↥K →ᵇ Matrix2), (∀ n z, h n z = A n z) ∧
      IsCompact (closure (range h)) := by
  refine the_actual_first_rows_and_uniform_value_bound_give_compactness_on_every_smaller_set
    O A ho ha (fun n z hz => (unitBound (hu n z hz)).1) ?_ K hk hs
  intro S hS hsub
  exact derivativeBound S hS A b c (fun n z hz => hu n z (hsub hz))
    (fun z hz => hr z (hsub hz)) (fun n z hz => he n z (hsub hz))

private theorem selectWindows {I : Type} [Fintype I] (K : I → Set E4)
    (w : ∀ i, ℕ → (↥(K i) →ᵇ Matrix2))
    (hc : ∀ i, IsCompact (closure (range (w i)))) (s : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z : ↥(K i),
        dist (w i (s (r m)) z) (w i (s (r n)) z) < ε := by
  let B : ∀ i, Set (↥(K i) →ᵇ Matrix2) := fun i => closure (range (w i))
  have hprod : IsCompact (Set.pi univ B) := isCompact_univ_pi (s := B) hc
  let F : ℕ → ∀ i, (↥(K i) →ᵇ Matrix2) := fun n i => w i (s n)
  have hmem (n : ℕ) : F n ∈ Set.pi univ B := by
    intro i _
    exact subset_closure (show F n i ∈ range (w i) from ⟨s n, rfl⟩)
  obtain ⟨p, _, r, hr, hp⟩ := hprod.tendsto_subseq (x := F) hmem
  have hseq : CauchySeq (F ∘ r) := hp.cauchySeq
  refine ⟨r, hr, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn i z
  have hi : dist (F (r m) i) (F (r n) i) < ε :=
    lt_of_le_of_lt (dist_le_pi_dist (F (r m)) (F (r n)) i) (hN m hm n hn)
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := F (r m) i) (g := F (r n) i) z) hi

private theorem selectActualValues {I : Type} [Fintype I] (K : I → Set E4)
    (A : I → ℕ → E4 → Matrix2)
    (hw : ∀ i, ∃ h : ℕ → (↥(K i) →ᵇ Matrix2), (∀ n z, h n z = A i n z) ∧
      IsCompact (closure (range h))) (s : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
        dist (A i (s (r m)) z) (A i (s (r n)) z) < ε := by
  choose w hval hc using hw
  obtain ⟨r, hr, hdist⟩ := selectWindows K w hc s
  refine ⟨r, hr, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hdist ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn i z hz
  have h := hN m hm n hn i ⟨z, hz⟩
  rw [hval, hval] at h
  exact h

private theorem relativeError (L : ℝ) (hL : 0 < L)
    (hm : ∀ X Y : Matrix2, ‖X * Y‖ ≤ L * ‖X‖ * ‖Y‖)
    (X Y : Matrix2) (hy : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖X * star Y - 1‖ ≤ L * dist X Y := by
  have he : X * star Y - 1 = (X - Y) * star Y := by
    rw [sub_mul, Unitary.mul_star_self_of_mem hy.1]
  rw [he, dist_eq_norm]
  calc
    ‖(X - Y) * star Y‖ ≤ L * ‖X - Y‖ * ‖star Y‖ := hm _ _
    _ ≤ L * ‖X - Y‖ * 1 :=
      mul_le_mul_of_nonneg_left (unitBound hy).2 (mul_nonneg hL.le (norm_nonneg _))
    _ = L * ‖X - Y‖ := mul_one _

private theorem bothErrors {I : Type} (K : I → Set E4)
    (A : I → ℕ → E4 → Matrix2)
    (hu : ∀ i n, ∀ z ∈ K i, A i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
      dist (A i m z) (A i n z) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
      ‖A i m z - A i n z‖ < ε ∧ ‖A i m z * star (A i n z) - 1‖ < ε := by
  obtain ⟨_, L, hL, _, hm⟩ :=
    the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  intro ε hε
  obtain ⟨N, hN⟩ := hd (min ε (ε / L)) (lt_min hε (div_pos hε hL))
  refine ⟨N, ?_⟩
  intro m hmn n hnn i z hz
  have h := lt_min_iff.mp (hN m hmn n hnn i z hz)
  constructor
  · rw [← dist_eq_norm]
    exact h.1
  · refine lt_of_le_of_lt (relativeError L hL hm _ _ (hu i n z hz)) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp h.2

theorem all_relative_seam_matrices_have_one_uniform_compact_selection :
  ∀ {I : Type} [Fintype I] (O K : I → Set E4) (A : I → ℕ → E4 → Matrix2)
    (b c : I → Fin 4 → ℕ → E4 → Matrix2),
    (∀ i, IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i n, ContDiffOn ℝ 1 (A i n) (O i)) →
    (∀ i n, ∀ z ∈ O i, A i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, ∀ j, fderiv ℝ (A i n) z (S4StereographicMetric.basis j) =
      A i n z * b i j n z - c i j n z * A i n z) →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ i, ∀ z ∈ K i, CauchySeq (fun n => A i (s (r n)) z)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
        ‖A i (s (r m)) z - A i (s (r n)) z‖ < ε ∧
        ‖A i (s (r m)) z * star (A i (s (r n)) z) - 1‖ < ε := by
  intro I _ O K A b c hwin ha hu hr he s _
  have hw : ∀ i, ∃ h : ℕ → (↥(K i) →ᵇ Matrix2), (∀ n z, h n z = A i n z) ∧
      IsCompact (closure (range h)) := by
    intro i
    obtain ⟨ho, hk, hs⟩ := hwin i
    exact compactWindow (O i) (K i) (A i) (b i) (c i) ho hk hs
      (ha i) (hu i) (hr i) (he i)
  obtain ⟨r, hmono, hd⟩ := selectActualValues K A hw s
  refine ⟨r, hmono, ?_, ?_⟩
  · intro i z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hd ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn i z hz⟩
  · exact bothErrors K (fun i n => A i (s (r n)))
      (fun i n z hz => hu i (s (r n)) z ((hwin i).2.2 hz)) hd

private theorem checkedExpected :
  ∀ {I : Type} [Fintype I] (O K : I → Set E4) (A : I → ℕ → E4 → Matrix2)
    (b c : I → Fin 4 → ℕ → E4 → Matrix2),
    (∀ i, IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i n, ContDiffOn ℝ 1 (A i n) (O i)) →
    (∀ i n, ∀ z ∈ O i, A i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, ∀ j, fderiv ℝ (A i n) z (S4StereographicMetric.basis j) =
      A i n z * b i j n z - c i j n z * A i n z) →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ i, ∀ z ∈ K i, CauchySeq (fun n => A i (s (r n)) z)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
        ‖A i (s (r m)) z - A i (s (r n)) z‖ < ε ∧
        ‖A i (s (r m)) z * star (A i (s (r n)) z) - 1‖ < ε := all_relative_seam_matrices_have_one_uniform_compact_selection

end KnotHolonomy.ProofExecution20261113.OriginalAllRelativeSeamMatricesHaveOneUniformCompactSelection
