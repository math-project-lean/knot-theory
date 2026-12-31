import KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Classical
open KnotHolonomy.ProofExecution20261113
local notation "E4" => OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C physicalRestriction
  same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
  same_physical_restriction_has_the_literal_read)
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open private encode from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open private decode from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open private pairCoeff from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open private pairCoeff_eval from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open private readScalar from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open private expand_read from KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall

private theorem moveColor {k : ℕ} {x : E4} {f : ℕ → E4 → C} (hf : StrongColorAt k x f) :
    ∀ᶠ y in 𝓝 x, StrongColorAt k y f := by
  obtain ⟨R, hR, hunit, ht, ⟨B, hB, hb⟩, hc, a, ha, hca⟩ := hf
  let U := Metric.ball x R
  filter_upwards [Metric.ball_mem_nhds x hR] with y hy
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.isOpen_ball.mem_nhds hy)
  let W := Metric.ball y r
  have h : W ⊆ U := Metric.ball_subset_closedBall.trans hsub
  refine ⟨r, hr, hsub.trans (Metric.ball_subset_closedBall.trans hunit),
    fun n => (ht n).mono h, ⟨B, hB, fun n z hz => hb n z (h hz)⟩,
    fun z hz => hc z (h hz), fun n l => physicalRestriction U W h (a n l), ?_, ?_⟩
  · intro n
    exact ⟨same_actual_ordered_weak_jets_restrict_to_the_smaller_patch U W h k (a n) (ha n).1,
      (same_physical_restriction_has_the_literal_read U W h (a n [])).trans
        (ae_mono (Measure.restrict_mono h le_rfl) (ha n).2)⟩
  · intro l hl
    exact (physicalRestriction U W h).uniformContinuous.comp_cauchySeq (hca l hl)

private theorem recoverRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ E)
    (k : ℕ) (y : E4) (hy : y ∈ Metric.ball (0 : E4) 1) (f : ℕ → E4 → E)
    (hf : ∀ i, StrongColorAt k y (fun n z => encode b i (f n z))) :
    StrongReadAt k y f := by
  intro L
  obtain ⟨_, hcongr, hconst, hsum, hprod⟩ :=
    bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products
      k y hy
  let e : C := EuclideanSpace.single (0, 0) 1
  have he : readScalar e = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  let w := fun i n z => pairCoeff (L (b i)) (encode b i (f n z)) e
  have hw (i : ι) : StrongColorAt k y (w i) :=
    hprod _ _ Set.univ (fun _ => pairCoeff (L (b i))) (hf i) (hconst e)
      isOpen_univ (Set.mem_univ y) contDiffOn_const
  refine hcongr _ _ (hsum w hw) ?_
  refine Eventually.of_forall fun z n => ?_
  simp only [w, pairCoeff_eval, decode, he, one_smul]
  exact expand_read b L (f n z)

theorem one_strong_center_keeps_all_its_finite_readings_on_a_smaller_ball :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (x : E4), x ∈ Metric.ball (0 : E4) 1 →
    ∀ f : Fin 4 → ℕ → E4 → E, (∀ i, StrongReadAt k x (f i)) →
    ∀ O : Set E4, IsOpen O → x ∈ O →
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ O ∩ Metric.ball (0 : E4) 1 ∧
      (∀ y ∈ Metric.ball x R, ∀ i, StrongReadAt k y (f i)) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F),
        ∀ y ∈ Metric.ball x R, ∀ i, StrongReadAt k y (fun n z => A (f i n z)) := by
  intro E _ _ _ k x hx f hf O hO hxO
  let b := Module.finBasis ℝ E
  have hfin : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, ∀ j : Fin (Module.finrank ℝ E),
      StrongColorAt k y (fun n z => encode b j (f i n z)) :=
    Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => moveColor (hf i (encode b j))
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ O ∩ Metric.ball (0 : E4) 1 :=
    (hO.inter Metric.isOpen_ball).mem_nhds ⟨hxO, hx⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hnear.and hfin)
  have hRO : Metric.closedBall x R ⊆ O ∩ Metric.ball (0 : E4) 1 :=
    fun _ hz => (hsub hz).1
  have hbase (y : E4) (hy : y ∈ Metric.ball x R) (i : Fin 4) : StrongReadAt k y (f i) := by
    have h := hsub (Metric.ball_subset_closedBall hy)
    exact recoverRead b k y h.1.2 (f i) (h.2 i)
  refine ⟨R, hR, hRO, hbase, ?_⟩
  intro F _ _ A y hy i L
  exact hbase y hy i (L.comp A)

private theorem checkedExpected :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (x : E4), x ∈ Metric.ball (0 : E4) 1 →
    ∀ f : Fin 4 → ℕ → E4 → E, (∀ i, StrongReadAt k x (f i)) →
    ∀ O : Set E4, IsOpen O → x ∈ O →
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ O ∩ Metric.ball (0 : E4) 1 ∧
      (∀ y ∈ Metric.ball x R, ∀ i, StrongReadAt k y (f i)) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F),
        ∀ y ∈ Metric.ball x R, ∀ i, StrongReadAt k y (fun n z => A (f i n z)) := one_strong_center_keeps_all_its_finite_readings_on_a_smaller_ball

end KnotHolonomy.ProofExecution20261113.OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall
