import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6FiniteHolderExtraction

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)

abbrev innerBall : Set E4 := Metric.ball 0 (1 / 4)

def SameGraph6 (v : Graph6) (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) : Prop :=
  let μ : Measure E4 := volume.restrict innerBall
  (∀ i, (fun x : E4 => (WithLp.ofLp v.1).1 i x) =ᵐ[μ] u i) ∧
  ∀ j i, (fun x : E4 => (WithLp.ofLp v.1).2 j i x) =ᵐ[μ] J j i

def WholeWeakRow (O : Set E4) (i : Fin 4) (u J : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x => J x * φ x) volume ∧
    Integrable (fun x => u x * fderiv ℝ φ x (S4StereographicMetric.basis i)) volume ∧
    (∫ x, J x * φ x) = -(∫ x, u x * fderiv ℝ φ x (S4StereographicMetric.basis i))

def SameHolderTransfer {m : ℕ} {K : Set E4} (H : ℝ)
    (u : ℕ → Fin m → Fin 4 → E4 → ℝ)
    (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) : Prop :=
  StrictMono s ∧
  (∀ n c i, ∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ hx : x ∈ K, w n c i ⟨x,hx⟩ = u n c i x) ∧
  (∀ n c i (x : K), ‖w n c i x‖ ≤ H) ∧
  (∀ n c i (x y : K), ‖w n c i x - w n c i y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)) ∧
  (∀ c i, Tendsto (fun n => w (s n) c i) atTop (nhds (l c i))) ∧
  (∀ c i (x : K), ‖l c i x‖ ≤ H) ∧
  (∀ c i (x y : K), ‖l c i x - l c i y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)) ∧
  ∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
    ∀ᶠ n in atTop, ∀ c i (x y : K),
      ‖(w (s n) c i x - l c i x) - (w (s n) c i y - l c i y)‖ ≤ ε * (dist x y) ^ β

def ExpectedActualLocalTestsAreTheSameWholeSupportedTests : Prop :=
  ∀ (O : Set E4), IsOpen O → ∀ (i : Fin 4) (u J : E4 → ℝ),
    lebesgueWeakJet O u J i ↔ WholeWeakRow O i u J

def ExpectedActualSameGraphSixKeepsItsLocalOrderedRows : Prop :=
  ∀ (v : Graph6) (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
    SameGraph6 v u J →
    ∀ i j, MemLp (u i) 6 ((volume : Measure E4).restrict innerBall) ∧
      MemLp (J j i) 6 ((volume : Measure E4).restrict innerBall) ∧
      WholeWeakRow innerBall j (u i) (J j i)

def ExpectedActualSixthNormBoundsGiveTheSameFiniteRowBudget : Prop :=
  ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) (a b : ℝ),
    let μ : Measure E4 := volume.restrict innerBall
    (∀ i, (eLpNorm (u i) 6 μ).toReal ≤ a) →
    (∀ i j, (eLpNorm (J j i) 6 μ).toReal ≤ b) →
    ∀ i, (eLpNorm (u i) 6 μ).toReal + ∑ j : Fin 4, (eLpNorm (J j i) 6 μ).toReal ≤ a + 4 * b

def ExpectedActualCompactGoodBallHasItsInteriorCutoff : Prop :=
  ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ innerBall ∧
      ∀ x ∈ K, χ x = 1

def ExpectedActualSameColorRowsHaveOneHolderSubsequence : Prop :=
  ∀ (K : Set E4), IsCompact K → K ⊆ innerBall →
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (u : ℕ → Fin m → Fin 4 → E4 → ℝ)
      (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ) (M₀ M₁ : ℝ),
      0 ≤ M₀ → 0 ≤ M₁ →
      (∀ n c, ∃ v : Graph6, SameGraph6 v (u n c) (J n c)) →
      (∀ n c i, (eLpNorm (u n c i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ M₀) →
      (∀ n c j i, (eLpNorm (J n c j i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ M₁) →
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)),
        SameHolderTransfer (C * (M₀ + 4 * M₁)) u w s l

def ExpectedActualHolderReadsKeepAnyPreviouslySelectedSamples : Prop :=
  ∀ (m : ℕ) (K : Set E4) (H : ℝ)
    (u : ℕ → Fin m → Fin 4 → E4 → ℝ)
    (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s t : ℕ → ℕ)
    (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)),
    SameHolderTransfer H u w s l → StrictMono t →
    SameHolderTransfer H u w (s ∘ t) l

def ExpectedActualHolderReadsKeepTheSamePhysicalBasisTests : Prop :=
  ∀ (K : Set E4) (ρ : E4 → ℝ) (m : ℕ) (H : ℝ)
    (u : ℕ → Fin m → Fin 4 → E4 → ℝ)
    (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ)
    (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)),
    SameHolderTransfer H u w s l →
    ∀ n c i, ∀ᵐ x ∂physicalVolume K ρ, ∀ hx : x ∈ K, w n c i ⟨x,hx⟩ = u n c i x

def ExpectedActualFiniteColorSumsReturnOnePhysicalField : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (K : Set E4), IsCompact K →
    ∀ v : Fin m → (BoundedContinuousFunction K ℝ), ∃ W : BoundedContinuousFunction K V,
      ∀ x, W x = ∑ c : Fin m, v c x • b c

def ExpectedActualOriginalColorSumsKeepTheSameUniformLimit : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (K : Set E4)
    (v : ℕ → Fin m → (BoundedContinuousFunction K ℝ)) (l : Fin m → (BoundedContinuousFunction K ℝ))
    (W : ℕ → (BoundedContinuousFunction K V)) (A : BoundedContinuousFunction K V),
    (∀ n x, W n x = ∑ c : Fin m, v n c x • b c) →
    (∀ x, A x = ∑ c : Fin m, l c x • b c) →
    (∀ c, Tendsto (fun n => v n c) atTop (nhds (l c))) →
    Tendsto W atTop (nhds A)

def ExpectedActualOriginalCurvatureQuadraticKeepsTheSameUniformLimit : Prop :=
  ∀ (K : Set E4) (B : V →L[ℝ] V →L[ℝ] V)
    (u w : ℕ → (BoundedContinuousFunction K V)) (A C : BoundedContinuousFunction K V),
    Tendsto u atTop (nhds A) → Tendsto w atTop (nhds C) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : K,
      ‖B (u n x) (w n x) - B (A x) (C x)‖ ≤ ε

def ExpectedActualCoulombColorSumIsTheSamePhysicalWeakField : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (K : Set E4) (ρ : E4 → ℝ)
    (X : Submodule ℝ (Jet 2)) (a : ℕ → Fin 4 → X) (H : ℝ)
    (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
    (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)),
    SameHolderTransfer H (fun n => fieldColor b (a n)) w s l →
    (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • b c) →
    ∀ n i, ∀ᵐ x ∂physicalVolume K ρ, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (a n i).val.1 x

def ExpectedActualGoodBallCoulombReturnsItsSamePhysicalHolderFields : Prop :=
  ∀ (K : Set E4), IsCompact K → K ⊆ innerBall →
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (ρ : E4 → ℝ)
      (X : Submodule ℝ (Jet 2)) (a : ℕ → Fin 4 → X) (M₀ M₁ : ℝ),
      0 ≤ M₀ → 0 ≤ M₁ →
      (∀ n c, ∃ v : Graph6, SameGraph6 v (fieldColor b (a n) c) (derivativeColor b (a n) c)) →
      (∀ n c i, (eLpNorm (fieldColor b (a n) c i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ M₀) →
      (∀ n c j i, (eLpNorm (derivativeColor b (a n) c j i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ M₁) →
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (C * (M₀ + 4 * M₁)) (fun n => fieldColor b (a n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • b c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • b c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K ρ, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (a n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))


set_option Elab.async false

private theorem indicator_eq_of_zero_outside {O : Set E4} {f : E4 → ℝ}
    (h : ∀ x ∉ O, f x = 0) : O.indicator f = f := by
  classical
  funext x
  by_cases hx : x ∈ O
  · exact Set.indicator_of_mem hx f
  · rw [Set.indicator_of_notMem hx, h x hx]

private theorem integral_and_integrability_on_support {O : Set E4} (hO : MeasurableSet O)
    {f : E4 → ℝ} (hf : ∀ x ∉ O, f x = 0) :
    (Integrable f ((volume : Measure E4).restrict O) ↔ Integrable f volume) ∧
      (∫ x, f x ∂((volume : Measure E4).restrict O)) = ∫ x, f x := by
  refine ⟨?_, setIntegral_eq_integral_of_forall_compl_eq_zero hf⟩
  have h := integrable_indicator_iff (f := f) (μ := (volume : Measure E4)) hO
  rw [indicator_eq_of_zero_outside hf] at h
  exact h.symm

theorem the_actual_local_tests_are_the_same_whole_supported_tests :
    ExpectedActualLocalTestsAreTheSameWholeSupportedTests := by
  intro O hO i u J
  unfold lebesgueWeakJet WholeWeakRow OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative
  dsimp only
  constructor <;> intro h φ hφ hφc hφO
  all_goals
    have hjZero : ∀ x ∉ O, J x * φ x = 0 := by
      intro x hx
      have hfx : φ x = 0 := by
        by_contra hn
        exact hx (hφO (subset_tsupport _ hn))
      rw [hfx, mul_zero]
    have huZero : ∀ x ∉ O, u x * fderiv ℝ φ x (S4StereographicMetric.basis i) = 0 := by
      intro x hx
      have hdx : fderiv ℝ φ x (S4StereographicMetric.basis i) = 0 := by
        by_contra hn
        exact hx (hφO (tsupport_fderiv_apply_subset ℝ (f := φ) (S4StereographicMetric.basis i)
          (subset_tsupport _ hn)))
      rw [hdx, mul_zero]
    obtain ⟨hjI, hjEq⟩ := integral_and_integrability_on_support hO.measurableSet hjZero
    obtain ⟨huI, huEq⟩ := integral_and_integrability_on_support hO.measurableSet huZero
    obtain ⟨hj, hu, hEq⟩ := h φ hφ hφc hφO
  · exact ⟨hjI.mp hj, huI.mp hu, hjEq.symm.trans (hEq.trans (congrArg Neg.neg huEq))⟩
  · exact ⟨hjI.mpr hj, huI.mpr hu, hjEq.trans (hEq.trans (congrArg Neg.neg huEq.symm))⟩

open OriginalCoulombGaugeSuppliesItsActualLocalW16 (sixDual)

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ sixDual) := ⟨by
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 6 / 5)⟩
local instance : ENNReal.HolderConjugate 6 sixDual := by
  have h : Real.HolderConjugate 6 (6 / 5) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal

theorem the_same_actual_graph_six_keeps_its_local_ordered_rows :
    ExpectedActualSameGraphSixKeepsItsLocalOrderedRows := by
  intro v u J h vIndex j
  let μ : Measure E4 := volume.restrict innerBall
  let u₀ : E4 → ℝ := fun x => (WithLp.ofLp v.1).1 vIndex x
  let J₀ : E4 → ℝ := fun x => (WithLp.ofLp v.1).2 j vIndex x
  have hu : u₀ =ᵐ[μ] u vIndex := h.1 vIndex
  have hJ : J₀ =ᵐ[μ] J j vIndex := h.2 j vIndex
  have hu₀ : MemLp u₀ 6 (volume : Measure E4) := Lp.memLp _
  have hJ₀ : MemLp J₀ 6 (volume : Measure E4) := Lp.memLp _
  refine ⟨MemLp.ae_eq hu (hu₀.mono_measure Measure.restrict_le_self),
    MemLp.ae_eq hJ (hJ₀.mono_measure Measure.restrict_le_self), ?_⟩
  have hWeak : WholeWeakRow innerBall j u₀ J₀ := by
    intro φ hφ hφc _
    exact (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      6 sixDual 6 sixDual v.1).mp v.2
        vIndex j φ hφ hφc
  have hTests := the_actual_local_tests_are_the_same_whole_supported_tests
    innerBall Metric.isOpen_ball j
  apply (hTests (u vIndex) (J j vIndex)).mp
  intro φ hφ hφc hφO
  obtain ⟨hJi, hui, hEq⟩ := (hTests u₀ J₀).mpr hWeak φ hφ hφc hφO
  have hLeft : (fun x => J₀ x * φ x) =ᵐ[μ] fun x => J j vIndex x * φ x :=
    hJ.mul (Filter.EventuallyEq.rfl)
  have hRight :
      (fun x => u₀ x * OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative φ j x)
        =ᵐ[μ] fun x => u vIndex x *
          OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative φ j x :=
    hu.mul (Filter.EventuallyEq.rfl)
  exact ⟨hJi.congr hLeft, hui.congr hRight, (integral_congr_ae hLeft).symm.trans
    (hEq.trans (congrArg Neg.neg (integral_congr_ae hRight)))⟩

theorem the_actual_sixth_norm_bounds_give_the_same_finite_row_budget :
    ExpectedActualSixthNormBoundsGiveTheSameFiniteRowBudget := by
  intro u J a b μ hu hJ i
  have hsum : (∑ j : Fin 4, (eLpNorm (J j i) 6 μ).toReal) ≤ ∑ _j : Fin 4, b :=
    Finset.sum_le_sum fun j _ => hJ i j
  have hb : (∑ _j : Fin 4, b) = 4 * b := by simp
  exact add_le_add (hu i) (hsum.trans_eq hb)

theorem the_actual_compact_good_ball_has_its_interior_cutoff :
    ExpectedActualCompactGoodBallHasItsInteriorCutoff := by
  intro K hK hSub
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport], by simp, by simp⟩
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hsmall : ‖y‖ < (1 / 4 : ℝ) := by
    simpa [innerBall, Metric.mem_ball, dist_zero_right] using hSub hy
  let r : ℝ := (‖y‖ + 1 / 4) / 2
  let R : ℝ := (r + 1 / 4) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg y]
  have hrR : r < R := by dsimp [R, r]; linarith
  have hR : R < (1 / 4 : ℝ) := by dsimp [R, r]; linarith
  let χ : ContDiffBump (0 : E4) := ⟨r, R, hr, hrR⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hR
  · intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ r
    exact (hmax hx).trans (by dsimp [r]; linarith)

theorem the_same_actual_color_rows_have_one_holder_subsequence :
    ExpectedActualSameColorRowsHaveOneHolderSubsequence := by
  intro K hK hKsmall
  obtain ⟨χ, hχ, hχc, hχO, hone⟩ := the_actual_compact_good_ball_has_its_interior_cutoff K hK hKsmall
  obtain ⟨C, hC, hextract⟩ :=
    FourCoordinateLocalWeakL6FiniteHolderExtraction.original_local_w16_finite_collection_common_holder_subsequence
      innerBall Metric.isOpen_ball χ hχ hχc hχO
  refine ⟨C, hC, ?_⟩
  intro m u J M₀ M₁ hM₀ hM₁ hGraph hu hJ
  -- B434 uses one finite index for all colors and coordinate components.
  let e : Fin m × Fin 4 ≃ Fin (m * 4) := finProdFinEquiv
  let f (n : ℕ) (k : Fin (m * 4)) := u n (e.symm k).1 (e.symm k).2
  let g (n : ℕ) (k : Fin (m * 4)) (j : Fin 4) := J n (e.symm k).1 j (e.symm k).2
  have hRows (n : ℕ) (c : Fin m) (i j : Fin 4) :
      MemLp (u n c i) 6 ((volume : Measure E4).restrict innerBall) ∧
      MemLp (J n c j i) 6 ((volume : Measure E4).restrict innerBall) ∧
      WholeWeakRow innerBall j (u n c i) (J n c j i) := by
    obtain ⟨v, hv⟩ := hGraph n c
    exact the_same_actual_graph_six_keeps_its_local_ordered_rows v (u n c) (J n c) hv i j
  have hf (n : ℕ) (k : Fin (m * 4)) :
      MemLp (f n k) 6 ((volume : Measure E4).restrict innerBall) :=
    (hRows n (e.symm k).1 (e.symm k).2 0).1
  have hg (n : ℕ) (k : Fin (m * 4)) (j : Fin 4) :
      MemLp (g n k j) 6 ((volume : Measure E4).restrict innerBall) ∧
      WholeWeakRow innerBall j (f n k) (g n k j) :=
    (hRows n (e.symm k).1 (e.symm k).2 j).2
  have hBudget (n : ℕ) (k : Fin (m * 4)) :
      (eLpNorm (f n k) 6 ((volume : Measure E4).restrict innerBall)).toReal +
        ∑ j : Fin 4, (eLpNorm (g n k j) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤
      M₀ + 4 * M₁ :=
    the_actual_sixth_norm_bounds_give_the_same_finite_row_budget
      (u n (e.symm k).1) (J n (e.symm k).1) M₀ M₁ (hu n (e.symm k).1)
      (fun i j => hJ n (e.symm k).1 j i) (e.symm k).2
  have hM : 0 ≤ M₀ + 4 * M₁ := by positivity
  obtain ⟨w, s, l, hs, hAE, hwNorm, hwHolder, hlimit, hlNorm, hlHolder, hDiff⟩ :=
    hextract K hK hone (m * 4) f g (M₀ + 4 * M₁) hM hf hg hBudget
  refine ⟨fun n c i => w n (e (c, i)), s, fun c i => l (e (c, i)), ?_⟩
  refine ⟨hs, ?_, fun n c i => hwNorm n (e (c, i)), fun n c i => hwHolder n (e (c, i)),
    fun c i => hlimit (e (c, i)), fun c i => hlNorm (e (c, i)),
    fun c i => hlHolder (e (c, i)), ?_⟩
  · intro n c i
    simpa only [f, Equiv.symm_apply_apply] using hAE n (e (c, i))
  · intro β ε hβ hβ' hε
    filter_upwards [hDiff β ε hβ hβ' hε] with n hn c i x y
    exact hn (e (c, i)) x y

theorem the_actual_holder_reads_keep_any_previously_selected_samples :
    ExpectedActualHolderReadsKeepAnyPreviouslySelectedSamples := by
  intro m K H u w s t l h ht
  obtain ⟨hs, hAE, hwNorm, hwHolder, hlim, hlNorm, hlHolder, hDiff⟩ := h
  exact ⟨hs.comp ht, hAE, hwNorm, hwHolder,
    fun c i => (hlim c i).comp ht.tendsto_atTop, hlNorm, hlHolder,
    fun β ε hβ hβ' hε => ht.tendsto_atTop.eventually (hDiff β ε hβ hβ' hε)⟩

theorem the_actual_holder_reads_keep_the_same_physical_basis_tests :
    ExpectedActualHolderReadsKeepTheSamePhysicalBasisTests := by
  intro K ρ m H u w s l h n c i
  have hAc : physicalVolume K ρ ≪ (volume : Measure E4).restrict K :=
    withDensity_absolutelyContinuous _ _
  exact hAc.ae_le (h.2.1 n c i)


theorem the_actual_finite_color_sums_return_one_physical_field :
    ExpectedActualFiniteColorSumsReturnOnePhysicalField := by
  intro m b K hK v
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun x : K => ∑ c : Fin m, v c x • b c) :=
    continuous_finsetSum _ fun c _ => (v c).continuous.smul continuous_const
  exact ⟨BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩, fun _ => rfl⟩

theorem the_actual_original_color_sums_keep_the_same_uniform_limit :
    ExpectedActualOriginalColorSumsKeepTheSameUniformLimit := by
  intro m b K v l W A hW hA hlim
  have hsumLimit : Tendsto (fun n => ∑ c : Fin m, dist (v n c) (l c)) atTop (nhds 0) := by
    have h := tendsto_finsetSum (s := Finset.univ) fun c (_ : c ∈ (Finset.univ : Finset (Fin m))) =>
      (hlim c).dist (tendsto_const_nhds (x := l c))
    simpa only [dist_self, Finset.sum_const_zero] using h
  have hbound (n : ℕ) : dist (W n) A ≤ ∑ c : Fin m, dist (v n c) (l c) := by
    rw [dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr
    intro x
    change ‖W n x - A x‖ ≤ _
    rw [hW, hA, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ c : Fin m, ‖v n c x • b c - l c x • b c‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        rw [← sub_smul, norm_smul, b.norm_eq_one, mul_one, dist_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (v n c - l c) x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 hsumLimit).2 ε hε] with n hn
  exact (hbound n).trans_lt hn

private theorem norm_bilinear_apply_le (B : V →L[ℝ] V →L[ℝ] V) (a b : V) :
    ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
  ((B a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b))

theorem the_actual_original_curvature_quadratic_keeps_the_same_uniform_limit :
    ExpectedActualOriginalCurvatureQuadraticKeepsTheSameUniformLimit := by
  intro K B u w A C hu hw ε hε
  have hu₀ : Tendsto (fun n => ‖u n - A‖) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := A))).norm
  have hw₀ : Tendsto (fun n => ‖w n - C‖) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero] using (hw.sub (tendsto_const_nhds (x := C))).norm
  have hBound : Tendsto (fun n => ‖B‖ * ‖u n - A‖ * ‖w n‖ +
      ‖B‖ * ‖A‖ * ‖w n - C‖) atTop (nhds 0) := by
    have h₁ := ((tendsto_const_nhds (x := ‖B‖)).mul hu₀).mul hw.norm
    have h₂ := (tendsto_const_nhds (x := ‖B‖ * ‖A‖)).mul hw₀
    simpa only [mul_zero, zero_mul, add_zero] using h₁.add h₂
  filter_upwards [(tendsto_order.1 hBound).2 ε hε] with n hn
  intro x
  have hExpand :
      B (u n x) (w n x) - B (A x) (C x) =
        B (u n x - A x) (w n x) + B (A x) (w n x - C x) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hExpand]
  refine ((norm_add_le _ _).trans (add_le_add
    (norm_bilinear_apply_le B _ _) (norm_bilinear_apply_le B _ _))).trans ?_
  refine le_of_lt (lt_of_le_of_lt ?_ hn)
  have huPoint : ‖u n x - A x‖ ≤ ‖u n - A‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (u n - A) x
  have hwPoint : ‖w n x - C x‖ ≤ ‖w n - C‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (w n - C) x
  have hApoint := BoundedContinuousFunction.norm_coe_le_norm A x
  have hwBound := BoundedContinuousFunction.norm_coe_le_norm (w n) x
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left huPoint (norm_nonneg B)) hwBound
      (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg _)))
    (mul_le_mul (mul_le_mul_of_nonneg_left hApoint (norm_nonneg B)) hwPoint
      (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg _)))

theorem the_actual_coulomb_color_sum_is_the_same_physical_weak_field :
    ExpectedActualCoulombColorSumIsTheSamePhysicalWeakField := by
  intro m b K ρ X a H w s l W hTransfer hW n i
  have hColors (c : Fin m) :
      ∀ᵐ x ∂physicalVolume K ρ, ∀ hx : x ∈ K, w n c i ⟨x,hx⟩ = fieldColor b (a n) c i x :=
    the_actual_holder_reads_keep_the_same_physical_basis_tests
      K ρ m H (fun n => fieldColor b (a n)) w s l hTransfer n c i
  have hSimultaneous : ∀ᵐ x ∂physicalVolume K ρ,
      ∀ (c : Fin m) (hx : x ∈ K), w n c i ⟨x,hx⟩ = fieldColor b (a n) c i x :=
    Filter.eventually_all.mpr hColors
  have hBasis := (OriginalCoulombGraphKeepsItsActualPhysicalColorJets.the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  filter_upwards [hSimultaneous] with x hx hxK
  rw [hW]
  calc
    _ = ∑ c : Fin m, fieldColor b (a n) c i x • b c := by
      exact Finset.sum_congr rfl fun c _ => congrArg (fun r : ℝ => r • b c) (hx c hxK)
    _ = (a n i).val.1 x := hBasis _

theorem the_same_actual_good_ball_coulomb_returns_its_physical_holder_fields :
    ExpectedActualGoodBallCoulombReturnsItsSamePhysicalHolderFields := by
  intro K hK hsmall
  obtain ⟨C, hC, hHolder⟩ := the_same_actual_color_rows_have_one_holder_subsequence K hK hsmall
  refine ⟨C, hC, ?_⟩
  intro m b ρ X a M₀ M₁ hM₀ hM₁ hGraph hU hJ
  obtain ⟨w, s, l, hTransfer⟩ := hHolder m
    (fun n => fieldColor b (a n)) (fun n => derivativeColor b (a n))
    M₀ M₁ hM₀ hM₁ hGraph hU hJ
  have hFields (n : ℕ) (i : Fin 4) :
      ∃ W : BoundedContinuousFunction K V, ∀ x, W x = ∑ c : Fin m, w n c i x • b c :=
    the_actual_finite_color_sums_return_one_physical_field m b K hK (fun c => w n c i)
  have hLimits (i : Fin 4) :
      ∃ A : BoundedContinuousFunction K V, ∀ x, A x = ∑ c : Fin m, l c i x • b c :=
    the_actual_finite_color_sums_return_one_physical_field m b K hK (fun c => l c i)
  choose W hW using hFields
  choose A hA using hLimits
  refine ⟨w, s, l, W, A, hTransfer, hW, hA,
    the_actual_coulomb_color_sum_is_the_same_physical_weak_field
      m b K ρ X a (C * (M₀ + 4 * M₁)) w s l W hTransfer hW, ?_⟩
  intro i
  exact the_actual_original_color_sums_keep_the_same_uniform_limit m b K
    (fun n c => w (s n) c i) (fun c => l c i) (fun n => W (s n) i) (A i)
    (fun n => hW (s n) i) (hA i) (fun c => hTransfer.2.2.2.2.1 c i)

end KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
