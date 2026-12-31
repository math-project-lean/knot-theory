import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombChartsKeepTheirActualCommonStages
import KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall μ)
open OriginalSmallAxisChartsDetectTheirActualPlateauMass
open private affine_image_centered_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

/-- Directly split a set difference before adding chart energies; disjoint charts are not assumed. -/
private theorem actual_nonnegative_finite_chart_union_le_sum
    {ι : Type*} (C : Finset ι) (U : ι → Set E4)
    (hU : ∀ i, MeasurableSet (U i)) (d : E4 → ℝ)
    (hI : Integrable d (volume : Measure E4)) (hn : ∀ x, 0 ≤ d x) :
    (∫ x in ⋃ i ∈ C, U i, d x) ≤ ∑ i ∈ C, ∫ x in U i, d x := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    let B := ⋃ j ∈ C, U j
    have hB : MeasurableSet B :=
      MeasurableSet.biUnion C.countable_toSet fun j _ => hU j
    have hsplit : (U i \ B) ∪ B = U i ∪ B := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    have hs : (∫ x in U i \ B, d x) ≤ ∫ x in U i, d x :=
      setIntegral_mono_set hI.integrableOn (Eventually.of_forall hn)
        (Eventually.of_forall Set.sdiff_subset)
    calc
      (∫ x in U i ∪ B, d x) = (∫ x in U i \ B, d x) + ∫ x in B, d x := by
        rw [← hsplit]
        exact setIntegral_union Set.disjoint_sdiff_left hB hI.integrableOn hI.integrableOn
      _ ≤ (∫ x in U i, d x) + ∑ j ∈ C, ∫ x in U j, d x := add_le_add hs ih

/-- A fixed finite subset of the original countable indices covers the true protected child.
The exact quartic transition is used separately; this theorem supplies the inequality on child rows. -/
theorem the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover
    {ι : Type} (z : ι → E4) (a : ℝ) (ha : 0 < a)
    (hCover : ∀ x : E4, ∃ i : ι, x ∈ Metric.ball (z i) (a/8))
    (d : ℕ → E4 → ℝ) (α : ℝ) (hα : 0 < α)
    (hI : ∀ n, Integrable (d n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ d n x)
    (hMass : ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8), d n x) = α) :
    ∃ C : Finset ι, C.Nonempty ∧
      Metric.closedBall (0 : E4) (1/8) ⊆ ⋃ i ∈ C, Metric.ball (z i) (a/8) ∧
      ∀ n, α ≤ ∑ i ∈ C,
        ∫ x in (fun x : E4 => z i + a • x) '' Metric.closedBall (0 : E4) (1/8), d n x := by
  classical
  let P : Set E4 := Metric.closedBall 0 (1/8)
  let B (i : ι) : Set E4 := Metric.ball (z i) (a/8)
  let D (i : ι) : Set E4 := (fun x : E4 => z i + a • x) '' P
  have hCoverAll : P ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨i, hi⟩ := hCover x
    exact mem_iUnion.2 ⟨i,hi⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) (1/8)).elim_finite_subcover
    B (fun _ => Metric.isOpen_ball) hCoverAll
  have hSmall : ∀ i, B i ⊆ D i := by
    intro i
    change Metric.ball (z i) (a/8) ⊆ (fun x : E4 => z i + a • x) '' Metric.closedBall 0 (1/8)
    rw [affine_image_centered_closedBall (z i) a (1/8) ha]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ((show a / 8 = a * (1 / 8) by ring).le))
  have hBound (n : ℕ) : α ≤ ∑ i ∈ C, ∫ x in D i, d n x := by
    calc
      α = (∫ x in P, d n x) := (hMass n).symm
      _ ≤ ∫ x in ⋃ i ∈ C, B i, d n x :=
        setIntegral_mono_set (hI n).integrableOn (Eventually.of_forall (hNN n))
          (Eventually.of_forall hC)
      _ ≤ ∑ i ∈ C, ∫ x in B i, d n x :=
        actual_nonnegative_finite_chart_union_le_sum C B
          (fun _ => Metric.isOpen_ball.measurableSet) (d n) (hI n) (hNN n)
      _ ≤ ∑ i ∈ C, ∫ x in D i, d n x :=
        Finset.sum_le_sum fun i _ => setIntegral_mono_set (hI n).integrableOn
          (Eventually.of_forall (hNN n)) (Eventually.of_forall (hSmall i))
  refine ⟨C, ?_, hC, hBound⟩
  by_contra hEmpty
  have h0 := hBound 0
  rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at h0
  exact (not_le_of_gt hα) h0

/-- One common limit suffices: a finite sum is continuous, and the same chart has
an eventual positive half-bound along that sequence. The selected chart need not be fixed at each row. -/
theorem the_actual_finite_common_mass_limit_keeps_one_fixed_positive_chart
    {ι : Type} (C : Finset ι) (hC : C.Nonempty)
    (α : ℝ) (hα : 0 < α) (M : ι → ℕ → ℝ) (L : ι → ℝ)
    (hMass : ∀ n, α ≤ ∑ i ∈ C, M i n)
    (hL : ∀ i ∈ C, Tendsto (M i) atTop (𝓝 (L i))) :
    α ≤ ∑ i ∈ C, L i ∧
    ∃ i ∈ C, α / (C.card : ℝ) ≤ L i ∧ 0 < L i ∧
      ∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤ M i n := by
  classical
  have hs : Tendsto (fun n : ℕ => ∑ i ∈ C, M i n) atTop (𝓝 (∑ i ∈ C, L i)) :=
    tendsto_finsetSum C hL
  have hbound : α ≤ ∑ i ∈ C, L i :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hs (Eventually.of_forall hMass)
  refine ⟨hbound, ?_⟩
  have hCard : 0 < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hPos : 0 < α / (C.card : ℝ) := div_pos hα hCard
  have hpick : ∃ i ∈ C, α / (C.card : ℝ) ≤ L i := by
    by_contra! hSmall
    have hStrict := Finset.sum_lt_sum_of_nonempty hC hSmall
    have hTotal : (∑ _i ∈ C, α / (C.card : ℝ)) = α := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hCard.ne'
    exact (not_lt_of_ge hbound) (hStrict.trans_eq hTotal)
  obtain ⟨i, hi, hLi⟩ := hpick
  have hs₂ : α / (2 * (C.card : ℝ)) < α / (C.card : ℝ) := by
    apply div_lt_div_of_pos_left hα hCard
    linarith
  refine ⟨i,hi,hLi,hPos.trans_le hLi,?_⟩
  exact ((tendsto_order.1 (hL i hi)).1 _ (hs₂.trans_le hLi)).mono fun _ h => h.le

/-- This is the actual Bochner L¹-to-scalar-mass implication on a single fixed restricted measure. -/
theorem the_same_native_absolute_energy_error_controls_its_integral
    (P : Set E4) (d : ℕ → E4 → ℝ) (l : E4 → ℝ)
    (hI : ∀ n, Integrable (d n) ((volume : Measure E4).restrict P))
    (hl : Integrable l ((volume : Measure E4).restrict P))
    (hAbs : Tendsto (fun n => ∫ x in P, ‖d n x - l x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in P, d n x) atTop (𝓝 (∫ x in P, l x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAbs
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [← integral_sub (hI n) hl]
  exact norm_integral_le_integral_norm _

example : ∀ {ι : Type} (z : ι → E4) (a : ℝ) (ha : 0 < a)
    (hCover : ∀ x : E4, ∃ i : ι, x ∈ Metric.ball (z i) (a/8))
    (d : ℕ → E4 → ℝ) (α : ℝ) (hα : 0 < α)
    (hI : ∀ n, Integrable (d n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ d n x)
    (hMass : ∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8), d n x) = α),
    ∃ C : Finset ι, C.Nonempty ∧
      Metric.closedBall (0 : E4) (1/8) ⊆ ⋃ i ∈ C, Metric.ball (z i) (a/8) ∧
      ∀ n, α ≤ ∑ i ∈ C,
        ∫ x in (fun x : E4 => z i + a • x) '' Metric.closedBall (0 : E4) (1/8), d n x :=
  @the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover

#print axioms the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover

example : ∀ {ι : Type} (C : Finset ι) (hC : C.Nonempty)
    (α : ℝ) (hα : 0 < α) (M : ι → ℕ → ℝ) (L : ι → ℝ)
    (hMass : ∀ n, α ≤ ∑ i ∈ C, M i n)
    (hL : ∀ i ∈ C, Tendsto (M i) atTop (𝓝 (L i))),
    α ≤ ∑ i ∈ C, L i ∧
    ∃ i ∈ C, α / (C.card : ℝ) ≤ L i ∧ 0 < L i ∧
      ∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤ M i n :=
  @the_actual_finite_common_mass_limit_keeps_one_fixed_positive_chart

#print axioms the_actual_finite_common_mass_limit_keeps_one_fixed_positive_chart

example : ∀ (P : Set E4) (d : ℕ → E4 → ℝ) (l : E4 → ℝ)
    (hI : ∀ n, Integrable (d n) ((volume : Measure E4).restrict P))
    (hl : Integrable l ((volume : Measure E4).restrict P))
    (hAbs : Tendsto (fun n => ∫ x in P, ‖d n x - l x‖) atTop (𝓝 0)),
    Tendsto (fun n => ∫ x in P, d n x) atTop (𝓝 (∫ x in P, l x)) :=
  @the_same_native_absolute_energy_error_controls_its_integral

#print axioms the_same_native_absolute_energy_error_controls_its_integral

end KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf stageEnergy
    the_same_actual_finite_coulomb_atlas_has_its_common_native_limit)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
  (B2903ActualCountableChildStages)
open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : NeZero (1 : ℕ) := ⟨by decide⟩

abbrev B2904Index := ℕ × DeckGroup 1
abbrev B2904K : Set E4 := Metric.closedBall 0 (3/16)
abbrev B2904O : Set E4 := Metric.ball 0 (3/16)
abbrev B2904P : Set E4 := Metric.closedBall 0 (1/8)
abbrev B2904Scale (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ρ n * (1/8)

def B2904PhysicalChart (y : ℕ → E4) (ρ : ℕ → ℝ) (z : E4) (n : ℕ) (x : E4) : E4 :=
  (y n + ρ n • z) + B2904Scale ρ n • x

def B2904BaseEnergy (e : ℕ → E4 → ℝ) (row : ℕ → ℕ)
    (y : ℕ → E4) (ρ : ℕ → ℝ) (n : ℕ) (x : E4) : ℝ :=
  (ρ n)^4 * e (row n) (y n + ρ n • x)

def B2904SamePhysicalChartRow
    {X : Submodule ℝ (Jet 2)} (U : Set E4) (g : MetricField) (z : E4)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (e : ℕ → E4 → ℝ)
    (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) (n : ℕ)
    (s : NativeCoulombStage X) (ain : Fin 4 → X) : Prop :=
  let l := B2904Scale ρ n
  let ψ := B2904PhysicalChart y ρ z n
  let F₀ := fun x => curvatureRow (fun i => A (row n) i x) (fun i j => J (row n) i j x)
  (s.scale = l ∧ s.e = fun x => l^4 * e (row n) (ψ x)) ∧
  (0 < l ∧ l ≤ 1 ∧ ψ '' ClosedBall ⊆ U) ∧
  (∀ x ∈ ClosedBall, s.q x = g (ψ x)) ∧
  (∀ i, (fun x => (ain i).val.1 x) =ᵐ[μ] fun x => l • A (row n) i (ψ x)) ∧
  (∀ j i, (fun x => (ain i).val.2 j x) =ᵐ[μ] fun x => l^2 • J (row n) j i (ψ x)) ∧
  (∀ i j, s.rawCurvature i j =ᵐ[μ] fun x => l^2 • F₀ (ψ x) i j) ∧
  Integrable s.e (volume : Measure E4) ∧
  (∫ x in B2904P, stageEnergy s x) = (∫ x in B2904P, s.e x) ∧
  (∀ D : Set E4, MeasurableSet D →
    (∫ x in D, s.e x) = (∫ x in ψ '' D, e (row n) x))

set_option maxHeartbeats 8000000 in
/-- The original countable windows are not resampled. At chart index i the literal delay is
peeled off and re-added at one common absolute child row, retaining its original A/J/q/F. -/
theorem the_original_fixed_finite_cover_reads_the_same_aligned_native_child
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (e : ℕ → E4 → ℝ)
    (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hAtlas : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M
      x₀ U g A J e row y ρ)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α) :
    ∃ (C : Finset B2904Index) (z : B2904Index → E4) (N : B2904Index → ℕ)
      (s : B2904Index → ℕ → NativeCoulombStage X) (ain : B2904Index → ℕ → Fin 4 → X),
      let T := C.sup N
      let take := fun (i : B2904Index) (n : ℕ) => n + (T - N i)
      C.Nonempty ∧ B2904P ⊆ ⋃ i ∈ C, Metric.ball (z i) (1/64) ∧
      (∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i)) ∧
      (∀ i n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+N i) (s i n) (ain i n)) ∧
      (∀ i ∈ C, ∀ n, take i n + N i = n+T) ∧
      (∀ i ∈ C, ∀ n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+T)
        (s i (take i n)) (ain i (take i n))) ∧
      ∀ n, α ≤ ∑ i ∈ C, ∫ x in B2904P, (s i (take i n)).e x := by
  classical
  have ha : 0 < (1/8 : ℝ) := by norm_num
  obtain ⟨_,z,N,_,_,s,_,ain,f,_,_,_,_,hCover,hStage⟩ := hAtlas (1/8) ha le_rfl
  have hBaseI (n : ℕ) : Integrable (B2904BaseEnergy e row y ρ n) (volume : Measure E4) :=
    (OriginalPositivePlateauFitsTheActualInnerGoodBall.the_actual_affine_quartic_mass_uses_its_own_image
      (e (row n)) (y n) (ρ n) (hρ n) (hI n)).1
  have hBaseNN (n : ℕ) (x : E4) : 0 ≤ B2904BaseEnergy e row y ρ n x :=
    mul_nonneg (pow_nonneg (hρ n).le 4) (hNN n (y n + ρ n • x))
  obtain ⟨C,hC,hCoverC,hRowBound⟩ :=
    the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover
      z (1/8) ha hCover (B2904BaseEnergy e row y ρ) α hα hBaseI hBaseNN hMass
  have hRadius : (1/8 : ℝ) / 8 = 1/64 := by norm_num
  rw [hRadius] at hCoverC
  let T := C.sup N
  let take := fun (i : B2904Index) (n : ℕ) => n + (T - N i)
  have hAlign (i : B2904Index) (hi : i ∈ C) (n : ℕ) : take i n + N i = n+T := by
    change (n + (T - N i)) + N i = n+T
    rw [Nat.add_assoc, Nat.sub_add_cancel (Finset.le_sup hi)]
  have hNative (i : B2904Index) (n : ℕ) :
      B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+N i) (s i n) (ain i n) := by
    obtain ⟨_,_,_,hS,hq,_,hA,hJ,hF,_,_,_,hf,hEnergy,hGaugeMass,hChange⟩ := hStage i
    obtain ⟨hScale,he,hpos,hle,himg⟩ := hS n
    refine ⟨⟨hScale,he⟩,⟨hpos,hle,himg⟩,hq n,hA n,hJ n,hF n,?_,?_,?_⟩
    · exact he.symm ▸ (hEnergy n).1
    · calc
        (∫ x in B2904P, stageEnergy (s i n) x) = ∫ x in B2904P, f i n x :=
          integral_congr_ae (Eventually.of_forall (hf n))
        _ = ∫ x in B2904P, (s i n).e x :=
          (hGaugeMass n).trans ((congrArg (fun v : E4 → ℝ => ∫ x in B2904P, v x) he).symm)
    · intro D hD
      exact (congrArg (fun v : E4 → ℝ => ∫ x in D, v x) he).trans (hChange n D hD)
  have hNativeAligned (i : B2904Index) (hi : i ∈ C) (n : ℕ) :
      B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+T)
        (s i (take i n)) (ain i (take i n)) := by
    have hRead := hNative i (take i n)
    rw [hAlign i hi n] at hRead
    exact hRead
  refine ⟨C,z,N,s,ain,hC,hCoverC,(fun i => (hStage i).1),hNative,hAlign,hNativeAligned,?_⟩
  intro n
  refine (hRowBound (n+T)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hSame := (hNativeAligned i hi n).1.2
  have hNested := the_actual_nested_affine_chart_keeps_its_own_energy
    (y (n+T)) (z i) (ρ (n+T)) (1/8) (e (row (n+T))) (hρ (n+T)) ha (hI (n+T))
  calc
    (∫ x in (fun x : E4 => z i + (1/8 : ℝ) • x) '' B2904P,
        B2904BaseEnergy e row y ρ (n+T) x) =
        ∫ x in B2904P, (B2904Scale ρ (n+T))^4 *
          e (row (n+T)) (B2904PhysicalChart y ρ (z i) (n+T) x) :=
      ((hNested.2.2.2 B2904P Metric.isClosed_closedBall.measurableSet).1).symm
    _ = ∫ x in B2904P, (s i (take i n)).e x :=
      (congrArg (fun d : E4 → ℝ => ∫ x in B2904P, d x) hSame).symm
    _ ≤ ∫ x in B2904P, (s i (n + (C.sup N - N i))).e x := le_rfl

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (e : ℕ → E4 → ℝ)
    (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hAtlas : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M
      x₀ U g A J e row y ρ)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α),
    ∃ (C : Finset B2904Index) (z : B2904Index → E4) (N : B2904Index → ℕ)
      (s : B2904Index → ℕ → NativeCoulombStage X) (ain : B2904Index → ℕ → Fin 4 → X),
      let T := C.sup N
      let take := fun (i : B2904Index) (n : ℕ) => n + (T - N i)
      C.Nonempty ∧ B2904P ⊆ ⋃ i ∈ C, Metric.ball (z i) (1/64) ∧
      (∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i)) ∧
      (∀ i n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+N i) (s i n) (ain i n)) ∧
      (∀ i ∈ C, ∀ n, take i n + N i = n+T) ∧
      (∀ i ∈ C, ∀ n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+T)
        (s i (take i n)) (ain i (take i n))) ∧
      ∀ n, α ≤ ∑ i ∈ C, ∫ x in B2904P, (s i (take i n)).e x :=
  @the_original_fixed_finite_cover_reads_the_same_aligned_native_child

#print axioms the_original_fixed_finite_cover_reads_the_same_aligned_native_child
end KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf stageEnergy
    the_same_actual_finite_coulomb_atlas_has_its_common_native_limit)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open private stageBounds_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
open private core_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def B2904LimitMass {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit B2904K m) : ℝ :=
  ∫ x in B2904P, coordinateTwoSquare (actualCommonLimitCurvature b L x)

/-- Read the actual physical energy convergence (not weak lower semicontinuity).
The source of L¹ is the final original NativeCoulombLimitOf field. -/
theorem the_native_chart_limit_retains_its_actual_strong_energy_mass
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m)
    (hL : NativeCoulombLimitOf B2904O B2904P b s L)
    (hInt : ∀ n, Integrable (s n).e ((volume : Measure E4).restrict B2904P)) :
    Tendsto (fun n => ∫ x in B2904P, (s n).e x) atTop (𝓝 (B2904LimitMass b L)) := by
  obtain ⟨_,_,_,_,_,_,_,hF,_,_,hAbs⟩ := hL
  have hSq : Integrable (fun x => coordinateTwoSquare (actualCommonLimitCurvature b L x))
      ((volume : Measure E4).restrict B2904P) :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1/2 : ℝ)
  exact the_same_native_absolute_energy_error_controls_its_integral B2904P
    (fun n => (s n).e) (fun x => coordinateTwoSquare (actualCommonLimitCurvature b L x))
    hInt hSq hAbs

private theorem actual_native_positive_mass_is_not_flat
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (L : NativeCoulombLimit B2904K m)
    (hPos : 0 < B2904LimitMass b L) :
    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ i j,
      actualCommonLimitCurvature b L x i j = 0) := by
  intro hZero
  have hD : (fun x => coordinateTwoSquare (actualCommonLimitCurvature b L x)) =ᵐ[
      (volume : Measure E4).restrict B2904P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hZero] with x hx
    simp [coordinateTwoSquare,hx]
  have hMass0 : B2904LimitMass b L = 0 := by
    calc
      _ = ∫ _x in B2904P, (0 : ℝ) := integral_congr_ae hD
      _ = 0 := by simp
  exact (ne_of_gt hPos) hMass0

set_option maxHeartbeats 8000000 in
/-- For any earlier common extraction, use the real protected finite-atlas limit supplier
on the identical aligned stages. The final positive chart is one fixed member of C. -/
theorem the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M) (hα : 0 < α)
    (C : Finset B2904Index) (hC : C.Nonempty) (N : B2904Index → ℕ)
    (s : B2904Index → ℕ → NativeCoulombStage X)
    (hB : ∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i))
    (hInt : ∀ i n, Integrable (s i n).e (volume : Measure E4))
    (hSum : ∀ n, α ≤ ∑ i ∈ C, ∫ x in B2904P, (s i (n+(C.sup N - N i))).e x) :
    ∀ (t : ℕ → ℕ), StrictMono t →
    ∃ (r : ℕ → ℕ) (L : (↑C : Set B2904Index) → NativeCoulombLimit B2904K m)
      (i : (↑C : Set B2904Index)),
      let aligned := fun (i : B2904Index) (n : ℕ) => s i (t (r n)+(C.sup N - N i))
      StrictMono r ∧
      (∀ j : (↑C : Set B2904Index), NativeCoulombLimitOf B2904O B2904P b (aligned j.val) (L j)) ∧
      α / (C.card : ℝ) ≤ B2904LimitMass b (L i) ∧ 0 < B2904LimitMass b (L i) ∧
      (∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤ ∫ x in B2904P, (aligned i.val n).e x) ∧
      ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ j k,
        actualCommonLimitCurvature b (L i) x j k = 0) := by
  classical
  intro t ht
  have hKO : B2904O ⊆ B2904K := Metric.ball_subset_closedBall
  have hKI : B2904K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  have hPO : B2904P ⊆ B2904O := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨χ,hχ,hχC,hχO,hPlateau⟩ := core_cutoff
  let aligned (i : (↑C : Set B2904Index)) (n : ℕ) := s i.val (n+(C.sup N - N i.val))
  have hBounds (i : (↑C : Set B2904Index)) :
      NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (aligned i) :=
    stageBounds_subsequence (hB i.val)
      (fun _ _ hab => Nat.add_lt_add_right hab (C.sup N - N i.val))
  obtain ⟨r,L,hr,hL⟩ := the_same_actual_finite_coulomb_atlas_has_its_common_native_limit
    (↑C : Set B2904Index) B2904K B2904O B2904P (isCompact_closedBall _ _) Metric.isOpen_ball
    hKO hKI (isCompact_closedBall _ _) hPO m b X tr E 8 Q C₃ C₆ Csec δ M
    hTrace hE (by norm_num) hQ hC₃ hC₆ hCsec hδ hM aligned hBounds χ hχ hχC hχO hPlateau t ht
  let σ (i : B2904Index) (n : ℕ) := s i (t (r n)+(C.sup N - N i))
  let limitMass (i : B2904Index) : ℝ := if hi : i ∈ C then B2904LimitMass b (L ⟨i,hi⟩) else 0
  have hIntLim (i : B2904Index) (hi : i ∈ C) :
      Tendsto (fun n => ∫ x in B2904P, (σ i n).e x) atTop (𝓝 (limitMass i)) := by
    have hOriginal := the_native_chart_limit_retains_its_actual_strong_energy_mass b
      (σ i) (L ⟨i,hi⟩) (hL ⟨i,hi⟩) (fun n => (hInt i _).restrict)
    simpa only [limitMass, dif_pos hi] using hOriginal
  obtain ⟨_,i,hi,hLower,hPos,hOften⟩ := the_actual_finite_common_mass_limit_keeps_one_fixed_positive_chart
    C hC α hα (fun i n => ∫ x in B2904P, (σ i n).e x) limitMass (fun n => hSum (t (r n))) hIntLim
  have hPos' : 0 < B2904LimitMass b (L ⟨i,hi⟩) := by
    simpa only [limitMass, dif_pos hi] using hPos
  exact ⟨r,L,⟨i,hi⟩,hr,hL,by simpa only [limitMass,dif_pos hi] using hLower,
    hPos',hOften,actual_native_positive_mass_is_not_flat b _ hPos'⟩

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m)
    (hL : NativeCoulombLimitOf B2904O B2904P b s L)
    (hInt : ∀ n, Integrable (s n).e ((volume : Measure E4).restrict B2904P)),
    Tendsto (fun n => ∫ x in B2904P, (s n).e x) atTop (𝓝 (B2904LimitMass b L)) :=
  @the_native_chart_limit_retains_its_actual_strong_energy_mass

#print axioms the_native_chart_limit_retains_its_actual_strong_energy_mass

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M) (hα : 0 < α)
    (C : Finset B2904Index) (hC : C.Nonempty) (N : B2904Index → ℕ)
    (s : B2904Index → ℕ → NativeCoulombStage X)
    (hB : ∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i))
    (hInt : ∀ i n, Integrable (s i n).e (volume : Measure E4))
    (hSum : ∀ n, α ≤ ∑ i ∈ C, ∫ x in B2904P, (s i (n+(C.sup N - N i))).e x)
    (t : ℕ → ℕ) (ht : StrictMono t),
    ∃ (r : ℕ → ℕ) (L : (↑C : Set B2904Index) → NativeCoulombLimit B2904K m)
      (i : (↑C : Set B2904Index)),
      let aligned := fun (i : B2904Index) (n : ℕ) => s i (t (r n)+(C.sup N - N i))
      StrictMono r ∧
      (∀ j : (↑C : Set B2904Index), NativeCoulombLimitOf B2904O B2904P b (aligned j.val) (L j)) ∧
      α / (C.card : ℝ) ≤ B2904LimitMass b (L i) ∧ 0 < B2904LimitMass b (L i) ∧
      (∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤ ∫ x in B2904P, (aligned i.val n).e x) ∧
      ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ j k,
        actualCommonLimitCurvature b (L i) x j k = 0) :=
  @the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit

#print axioms the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit

end KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalDelayedCoulombChartsKeepTheirActualCommonStages
  (the_actual_delayed_coulomb_charts_keep_their_same_common_stages)
open private core_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 6500000 in
/-- The countable diagonal keeps the actual positive finite-limit representative, jet,
original delay, and the same child row. No overlap compatibility is asserted. -/
theorem the_actual_countable_diagonal_preserves_the_selected_positive_window
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (C : Finset B2904Index) (N : B2904Index → ℕ)
    (s : B2904Index → ℕ → NativeCoulombStage X)
    (hB : ∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i))
    (i : (↑C : Set B2904Index)) (L : NativeCoulombLimit B2904K m)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (hL : NativeCoulombLimitOf B2904O B2904P b (fun n => s i.val (t n+(C.sup N - N i.val))) L)
    (hLower : α / (C.card : ℝ) ≤ B2904LimitMass b L)
    (hPos : 0 < B2904LimitMass b L)
    (hMass : ∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤
      ∫ x in B2904P, (s i.val (t n+(C.sup N - N i.val))).e x) :
    ∃ (r : ℕ → ℕ) (start : B2904Index → ℕ)
      (G : B2904Index → NativeCoulombLimit B2904K m),
      let absolute := fun n => t (r n)+C.sup N
      StrictMono r ∧ start i.val = 0 ∧
      G i.val = ⟨L.reps ∘ r,L.value,L.jet⟩ ∧
      (∀ j n, N j ≤ absolute (start j + n)) ∧
      (∀ j, NativeCoulombLimitOf B2904O B2904P b
        (fun n => s j (absolute (start j + n)-N j)) (G j)) ∧
      α / (C.card : ℝ) ≤ B2904LimitMass b (G i.val) ∧ 0 < B2904LimitMass b (G i.val) ∧
      (∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤
        ∫ x in B2904P, (s i.val (absolute n-N i.val)).e x) ∧
      ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ j k,
        actualCommonLimitCurvature b (G i.val) x j k = 0) := by
  classical
  let T := C.sup N
  let τ := fun n => t n+T
  have hT : N i.val ≤ T := Finset.le_sup i.property
  have hτ : StrictMono τ := fun _ _ hab => Nat.add_lt_add_right (ht hab) T
  have hCase (n : ℕ) : τ n - N i.val = t n + (T - N i.val) :=
    Nat.add_sub_assoc hT (t n)
  have hInit : N i.val ≤ τ 0 := hT.trans (Nat.le_add_left T (t 0))
  have hOld : NativeCoulombLimitOf B2904O B2904P b (fun n => s i.val (τ n-N i.val)) L := by
    simpa only [hCase] using hL
  have hKO : B2904O ⊆ B2904K := Metric.ball_subset_closedBall
  have hKI : B2904K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  have hPO : B2904P ⊆ B2904O := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨χ,hχ,hχC,hχO,hPlateau⟩ := core_cutoff
  obtain ⟨r,start,G,hr,hStart,hG,hN,hGL⟩ :=
    the_actual_delayed_coulomb_charts_keep_their_same_common_stages B2904Index
      (fun _ => B2904K) (fun _ => B2904O) (fun _ => B2904P)
      (fun _ => ⟨isCompact_closedBall _ _,Metric.isOpen_ball,hKO,hKI,isCompact_closedBall _ _,hPO⟩)
      m b X tr (fun _ => E) (fun _ => 8) (fun _ => Q) (fun _ => C₃) (fun _ => C₆)
      (fun _ => Csec) (fun _ => δ) (fun _ => M) N s (fun _ => χ) hTrace
      (fun _ => ⟨hE,by norm_num,hQ,hC₃,hC₆,hCsec,hδ,hM⟩) hB
      (fun _ => ⟨hχ,hχC,hχO,hPlateau⟩) τ i.val L hτ hInit hOld
  have hSameMass : B2904LimitMass b (G i.val) = B2904LimitMass b L := by
    rw [hG]
    rfl
  have hPos' : 0 < B2904LimitMass b (G i.val) := hSameMass.symm ▸ hPos
  refine ⟨r,start,G,hr,hStart,hG,hN,hGL,hLower.trans_eq hSameMass.symm,
    hPos',?_,actual_native_positive_mass_is_not_flat b _ hPos'⟩
  filter_upwards [hr.tendsto_atTop.eventually hMass] with n hn
  change α / (2 * (C.card : ℝ)) ≤ ∫ x in B2904P, (s i.val (τ (r n)-N i.val)).e x
  rw [hCase]
  exact hn

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (C : Finset B2904Index) (N : B2904Index → ℕ)
    (s : B2904Index → ℕ → NativeCoulombStage X)
    (hB : ∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (s i))
    (i : (↑C : Set B2904Index)) (L : NativeCoulombLimit B2904K m)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (hL : NativeCoulombLimitOf B2904O B2904P b (fun n => s i.val (t n+(C.sup N - N i.val))) L)
    (hLower : α / (C.card : ℝ) ≤ B2904LimitMass b L)
    (hPos : 0 < B2904LimitMass b L)
    (hMass : ∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤
      ∫ x in B2904P, (s i.val (t n+(C.sup N - N i.val))).e x),
    ∃ (r : ℕ → ℕ) (start : B2904Index → ℕ)
      (G : B2904Index → NativeCoulombLimit B2904K m),
      let absolute := fun n => t (r n)+C.sup N
      StrictMono r ∧ start i.val = 0 ∧
      G i.val = ⟨L.reps ∘ r,L.value,L.jet⟩ ∧
      (∀ j n, N j ≤ absolute (start j + n)) ∧
      (∀ j, NativeCoulombLimitOf B2904O B2904P b
        (fun n => s j (absolute (start j + n)-N j)) (G j)) ∧
      α / (C.card : ℝ) ≤ B2904LimitMass b (G i.val) ∧ 0 < B2904LimitMass b (G i.val) ∧
      (∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤
        ∫ x in B2904P, (s i.val (absolute n-N i.val)).e x) ∧
      ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ j k,
        actualCommonLimitCurvature b (G i.val) x j k = 0) :=
  @the_actual_countable_diagonal_preserves_the_selected_positive_window

#print axioms the_actual_countable_diagonal_preserves_the_selected_positive_window

end KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
  (B2903ActualCountableChildStages the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def B2904SameChildPositiveCountableAtlas
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (e : ℕ → E4 → ℝ)
    (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
    ∃ (C : Finset B2904Index) (z : B2904Index → E4) (N : B2904Index → ℕ)
      (s : B2904Index → ℕ → NativeCoulombStage X) (ain : B2904Index → ℕ → Fin 4 → X),
      let T := C.sup N
      C.Nonempty ∧ B2904P ⊆ ⋃ i ∈ C, Metric.ball (z i) (1/64) ∧
      (∀ n, α ≤ ∑ i ∈ C, ∫ x in B2904P, (s i (n+(T - N i))).e x) ∧
      ∀ (t : ℕ → ℕ), StrictMono t →
      ∃ (r q : ℕ → ℕ) (start : B2904Index → ℕ)
        (G : B2904Index → NativeCoulombLimit B2904K m) (i : B2904Index),
        let absolute := fun n => t (r (q n)) + T
        i ∈ C ∧ StrictMono r ∧ StrictMono q ∧ start i = 0 ∧
        (∀ j n, N j ≤ absolute (start j+n)) ∧
        (∀ j, NativeCoulombLimitOf B2904O B2904P b
          (fun n => s j (absolute (start j+n) - N j)) (G j)) ∧
        (∀ j n, B2904SamePhysicalChartRow U g (z j) A J e row y ρ (absolute (start j+n))
          (s j (absolute (start j+n)-N j)) (ain j (absolute (start j+n)-N j))) ∧
        α / (C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
        (∀ᶠ n in atTop, α / (2 * (C.card : ℝ)) ≤
          ∫ x in B2904P, (s i (absolute n-N i)).e x) ∧
        ¬ (∀ᵐ x ∂((volume : Measure E4).restrict B2904P), ∀ j k,
          actualCommonLimitCurvature b (G i) x j k = 0)

set_option maxHeartbeats 9500000 in
/-- Use the original threshold-atom reader first, and preserve that one child,
its mass and every absolute physical row through the finite and countable extraction. -/
theorem the_original_threshold_child_has_its_actual_positive_countable_atlas :
∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2904SameChildPositiveCountableAtlas b X c.retainedMass U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,_,hCount⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨w,hα,hαδ,hInner,hCount,?_⟩
  let α := w.parameter.retainedMass
  let row := source ∘ w.parameter.physicalRow j
  let y := w.parameter.center Y s
  let ρ := w.parameter.scale s
  obtain ⟨hEI,_,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J row hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hInt (n : ℕ) : Integrable (e (row n)) (volume : Measure E4) := (hEI n).1
  have hPositiveScale (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hBase (n : ℕ) : (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α := hInner n
  obtain ⟨C,z,N,stage,ain,hC,hCover,hBounds,hNative,hAlign,hAligned,hSum⟩ :=
    the_original_fixed_finite_cover_reads_the_same_aligned_native_child b X εg δg E Q C₃ C₆ Csec M α
      x₀ U g A J e row y ρ hCount hPositiveScale hα hInt hNN hBase
  refine ⟨C,z,N,stage,ain,hC,hCover,hSum,?_⟩
  intro t ht
  have hStageI (i : B2904Index) (n : ℕ) : Integrable (stage i n).e (volume : Measure E4) := by
    obtain ⟨_,_,_,_,_,_,hI,_,_⟩ := hNative i n
    exact hI
  obtain ⟨r,L,i,hr,hL,hLower,hPos,hOften,_⟩ :=
    the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit b X tr
      δg E Q C₃ C₆ Csec M α hGraph hδ.le hE.le hQ hC₃.le hC₆.le hCsec.le hM hα
      C hC N stage hBounds hStageI hSum t ht
  obtain ⟨q,start,G,hq,hStart,hG,hN,hGL,hLower',hPos',hOften',hNonflat⟩ :=
    the_actual_countable_diagonal_preserves_the_selected_positive_window b X tr
      δg E Q C₃ C₆ Csec M α hGraph hδ.le hE.le hQ hC₃.le hC₆.le hCsec.le hM
      C N stage hBounds i (L i) (t ∘ r) (ht.comp hr) (hL i) hLower hPos hOften
  refine ⟨r,q,start,G,i.val,i.property,hr,hq,hStart,hN,hGL,?_,hLower',hPos',hOften',hNonflat⟩
  intro v n
  let a := t (r (q (start v+n))) + C.sup N
  have hv : N v ≤ a := hN v n
  have hRead' := hNative v (a - N v)
  rw [Nat.sub_add_cancel hv] at hRead'
  exact hRead'

example : ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2904SameChildPositiveCountableAtlas b X c.retainedMass U g A J e row y ρ :=
  @the_original_threshold_child_has_its_actual_positive_countable_atlas

#print axioms the_original_threshold_child_has_its_actual_positive_countable_atlas
end KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart
