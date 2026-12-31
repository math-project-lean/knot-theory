import KnotHolonomy.ProofExecution20261113.OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix MatrixOrder
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverGramIntertwinesItsActualDeckRotations

universe u

open KnotHolonomy.Dots.Development.SingularAnalysis
open private actual_off_axis_source_dense_in_uniformizing_source actual_deck_coordinate_tangent
    axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open private deck_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalSignedMetricNormalizationCommutesWithEveryActualDeckRotation

private theorem centered_rotation
    (ν : ℕ) [NeZero ν] (k : ℤ) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0) :
    let h := fun x => c + integerDeck ν k (x - c)
    integerDeck ν k c = c ∧
      (∀ x, h x = integerDeck ν k x) ∧
      (∀ (R : ℝ) x, h x ∈ Metric.ball c R ↔ x ∈ Metric.ball c R) ∧
      (∀ (R : ℝ) x, h x ∈ Metric.closedBall c R ↔ x ∈ Metric.closedBall c R) := by
  intro h
  have hsplit : ASDGeometry.tangentialProjection c +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection c) = c := by
    ext i
    fin_cases i <;>
      simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
        ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
  have hfix : integerDeck ν k c = c := by
    change ASDGeometry.tangentialProjection c +
      ASDGeometry.normalInclusion
        (CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν k)
          (ASDGeometry.normalProjection c)) = c
    rw [hc, map_zero]
    simpa only [hc] using hsplit
  obtain ⟨O, ho, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  let r := O (Multiplicative.ofAdd (k : ZMod ν))
  have hr (x : Model 4) : r x = integerDeck ν k x := ho k x
  have hrc : r c = c := (hr c).trans hfix
  have hcenter (x : Model 4) : h x = integerDeck ν k x := by
    change c + integerDeck ν k (x - c) = integerDeck ν k x
    rw [← hr, ← hr, map_sub, hrc, add_comm c, sub_add_cancel]
  have hd (x : Model 4) : dist (h x) c = dist x c := by
    calc
      dist (h x) c = dist (r x) (r c) := by rw [hcenter, hrc, hr]
      _ = dist x c := r.isometry.dist_eq x c
  refine ⟨hfix, hcenter, ?_, ?_⟩
  · intro R x
    rw [Metric.mem_ball, Metric.mem_ball, hd]
  · intro R x
    rw [Metric.mem_closedBall, Metric.mem_closedBall, hd]

-- Work in the fixed model fiber only after recording equality of the base points.
private theorem regular_metric_rotation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (k : ℤ) :
    let C := S.atlas.charts s
    let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
      ∀ v w : Model 4,
        originalCoverMetricLinear gC (integerDeck ν k z.val)
          (integerDeck ν k v) (integerDeck ν k w) =
        originalCoverMetricLinear gC z.val v w := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro C gC z v w
  let p := ASDAdjoint.coverPoint ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
  let t (a : O) (u : Model 4) : Model 4 := ASDAdjoint.coverTangent ν C.chart a u
  let B (q : ASDGeometry.Complement S.completion) (u u' : Model 4) :=
    S.metricData.metric.tensor q u u'
  have hread (a : O) (u u' : Model 4) :
      originalCoverMetricLinear gC a.val u u' = B (p a) (t a u) (t a u') := by
    rw [original_cover_metric_linear_value]
    exact (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s a u u').symm
  obtain ⟨y, hp, hy, ht⟩ := actual_deck_coordinate_tangent S.bundle C k z
  let R : Model 4 →L[ℝ] Model 4 := ASDGeometry.tangentialProjection +
    ASDGeometry.normalInclusion.comp
      ((CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ASDGeometry.normalProjection)
  have hR : ASDAdjoint.deckCoordinates ν k = R := rfl
  have hd : fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val = R := by
    rw [hR, R.fderiv]
  have htransport (u : Model 4) : t y (integerDeck ν k u) = t z u := by
    have hu := ht u
    rw [hd] at hu
    exact hu
  have hy' : y.val = integerDeck ν k z.val := hy
  have hp' : p y = p z := hp
  rw [← hy', hread y, hread z, htransport, htransport, hp']

private theorem continuous_metric_rotation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (k : ℤ) :
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    ∀ x ∈ U, ∀ v w : Model 4,
      originalCoverMetricLinear gC (integerDeck ν k x)
        (integerDeck ν k v) (integerDeck ν k w) =
      originalCoverMetricLinear gC x v w := by
  intro C U gC x hx v w
  let O := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
  let left (a : Model 4) :=
    originalCoverMetricLinear gC (integerDeck ν k a)
      (integerDeck ν k v) (integerDeck ν k w)
  let right (a : Model 4) := originalCoverMetricLinear gC a v w
  let : NeZero ν := ⟨Nat.ne_of_gt C.positive_order⟩
  obtain ⟨Orot, ho, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  have hc : Continuous (integerDeck ν k) := by
    have he : integerDeck ν k = ⇑(Orot (Multiplicative.ofAdd (k : ZMod ν))) :=
      funext fun a => (ho k a).symm
    rw [he]
    exact (Orot _).continuous
  have hleft : ContinuousOn left U :=
    ((original_cover_metric_pairing_smooth gC (integerDeck ν k v)
      (integerDeck ν k w)).continuous.comp hc).continuousOn
  have hright : ContinuousOn right U :=
    (original_cover_metric_pairing_smooth gC v w).continuous.continuousOn
  have hreg : EqOn left right O := by
    intro a ha
    exact regular_metric_rotation S hG s k ⟨a, ha⟩ v w
  exact hreg.of_subset_closure hleft hright (fun _ ha => ha.1)
    (actual_off_axis_source_dense_in_uniformizing_source C.chart) hx

-- The i-th row gives the vector that is sent to the i-th axis.
private theorem rotated_row_is_axis
    (ν : ℕ) [NeZero ν] (k : ℤ) (i : Fin 4) :
    integerDeck ν k (∑ p : Fin 4, integerRotationEntry ν k i p • axis p) = axis i := by
  let T : Matrix (Fin 4) (Fin 4) ℝ := fun a b => integerRotationEntry ν k a b
  obtain ⟨_, hright, _, f, _, hf⟩ := deck_matrix ν k
  have hentry (a b : Fin 4) : T a b = f (axis b) a := by
    rw [hf]
    change inner ℝ (S4StereographicMetric.basis a)
      (integerDeck ν k (S4StereographicMetric.basis b)) = _
    rw [S4StereographicMetric.basis, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  change integerDeck ν k (∑ p : Fin 4, T i p • axis p) = axis i
  rw [← hf]
  ext j
  change EuclideanSpace.proj (𝕜 := ℝ) j (f (∑ p : Fin 4, T i p • axis p)) = axis i j
  calc
    _ = ∑ p : Fin 4, T i p * f (axis p) j := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    _ = (T * Tᵀ) j i := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.transpose_apply, ← hentry j p, mul_comm]
    _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) j i := by
      exact congrFun (congrFun hright j) i
    _ = axis i j := by
      rw [Matrix.one_apply, axis, EuclideanSpace.single, PiLp.single_apply]

private theorem gram_of_rotated_pairing
    (ν : ℕ) [NeZero ν] (k : ℤ)
    (gc : SmoothMetric (n := 4) (Model 4)) (x : Model 4)
    (hpair : ∀ v w : Model 4,
      originalCoverMetricLinear gc (integerDeck ν k x)
        (integerDeck ν k v) (integerDeck ν k w) =
      originalCoverMetricLinear gc x v w)
    (i j : Fin 4) :
    CovariantSobolev.metricGram gc (integerDeck ν k x) i j =
      ∑ p : Fin 4, ∑ q : Fin 4,
        integerRotationEntry ν k i p * CovariantSobolev.metricGram gc x p q *
          integerRotationEntry ν k j q := by
  let T := integerRotationEntry ν k
  let row (a : Fin 4) := ∑ p : Fin 4, T a p • axis p
  have hrow (a : Fin 4) : integerDeck ν k (row a) = axis a :=
    rotated_row_is_axis ν k a
  have hgram (z : Model 4) (a b : Fin 4) :
      originalCoverMetricLinear gc z (axis a) (axis b) =
        CovariantSobolev.metricGram gc z a b :=
    congrFun (congrFun (cover_gram_is_metric_gram gc z) a) b
  have hrot := hpair (row i) (row j)
  rw [hrow i, hrow j, hgram] at hrot
  rw [hrot]
  unfold row
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum, hgram]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  unfold T
  ring

theorem the_actual_centered_deck_preserves_balls_and_conjugates_the_original_cover_gram_through_the_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (c : Model 4),
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    let g := CovariantSobolev.metricGram gC
    let hctr := fun (k : ℤ) (x : Model 4) => c + integerDeck ν k (x - c)
    ASDGeometry.normalProjection c = 0 →
    ∀ k : ℤ, integerDeck ν k c = c ∧
      (∀ x, hctr k x = integerDeck ν k x) ∧
      (∀ (R : ℝ) x, hctr k x ∈ Metric.ball c R ↔ x ∈ Metric.ball c R) ∧
      (∀ (R : ℝ) x, hctr k x ∈ Metric.closedBall c R ↔ x ∈ Metric.closedBall c R) ∧
      ∀ x ∈ U, hctr k x ∈ U ∧
        ∀ i j : Fin 4, g (hctr k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g x p q * integerRotationEntry ν k j q := by
  intro K disk ν omega S hG s c C U gC g hctr hc k
  let : NeZero ν := ⟨Nat.ne_of_gt C.positive_order⟩
  obtain ⟨hfix, hcenter, hball, hclosed⟩ := centered_rotation ν k c hc
  refine ⟨hfix, hcenter, hball, hclosed, ?_⟩
  intro x hx
  have hcx : hctr k x = integerDeck ν k x := hcenter x
  rw [hcx]
  refine ⟨C.deck_source k x hx, ?_⟩
  exact gram_of_rotated_pairing ν k gC x (continuous_metric_rotation S hG s k x hx)

end KnotHolonomy.ProofExecution20261113.OriginalCenteredCoverGramIntertwinesItsActualDeckRotations
