import KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (Value BoundaryValue TraceJet SameTraceGraph derivative bulkRead signedBoundaryRead)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def mixedTest {Tr : Submodule ℝ TraceJet} (ψ : E4 → ℝ) (y : Value × Tr) : V :=
  (∫ x : E4, ψ x • y.1 x ∂μ) + (∫ θ : Sphere, ψ (θ : E4) • y.2.val.1 θ ∂σ)

def coefficientTest (G : MetricField) (ψ : E4 → ℝ)
    (a : Fin 4 → Value) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, (derivative ψ i x * G x i j) • a j x ∂μ

def ResidualRows (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) (defect : (Value × Tr) →L[ℝ] V) (G : MetricField)
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ a : Fin 4 → X,
    let Gᵣ := fun x : E4 => G (r • x)
    ((fun x : E4 => (R r a).val.1 x) =ᵐ[μ] bulkRead Gᵣ (fun j => (a j).val)) ∧
    ((fun θ : Sphere => (R r a).val.2.val.1 θ) =ᵐ[σ] signedBoundaryRead Gᵣ (fun j => tr (a j)))

def ExpectedActualSignedResidualIsDeterminedByItsSmoothTests : Prop :=
  ∀ (Tr : Submodule ℝ TraceJet), SameTraceGraph Tr →
    ∀ y : Value × Tr,
      (∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → mixedTest ψ y = 0) → y = 0

def ExpectedActualResidualGreenReadsOnlyThePhysicalValues : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr]
    (defect : (Value × Tr) →L[ℝ] V) (G : MetricField)
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
    actualTraceGraph X tr → SameTraceGraph Tr →
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ResidualRows X tr Tr defect G R →
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ a : Fin 4 → X, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      mixedTest ψ (R r a).val = -coefficientTest (fun x => G (r • x)) ψ (fun j => (a j).val.1)

def ExpectedActualDilationCoefficientTestsAreStronglyContinuous : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (G : MetricField) (ψ : E4 → ℝ) (t : ℕ → ℝ) (r : ℝ)
    (a : ℕ → Fin 4 → Value) (b : Fin 4 → Value),
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ContDiff ℝ ∞ ψ →
    Tendsto t atTop (𝓝 r) → (∀ j, Tendsto (fun n => a n j) atTop (𝓝 (b j))) →
    Tendsto (fun n => coefficientTest (fun x => G (t n • x)) ψ (a n)) atTop
      (𝓝 (coefficientTest (fun x => G (r • x)) ψ b))

def ExpectedActualSignedCoulombZeroPersistsAtSameStrongLimit : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr]
    (defect : (Value × Tr) →L[ℝ] V) (G : MetricField)
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
    actualTraceGraph X tr → SameTraceGraph Tr →
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ResidualRows X tr Tr defect G R →
    ∀ (t : ℕ → ℝ) (r : ℝ) (a : ℕ → Fin 4 → X) (b : Fin 4 → X),
      (∀ n, t n ∈ Icc (0 : ℝ) 1) → r ∈ Icc (0 : ℝ) 1 →
      Tendsto t atTop (𝓝 r) →
      (∀ j, Tendsto (fun n => (a n j).val.1) atTop (𝓝 (b j).val.1)) →
      (∀ n, R (t n) (a n) = 0) → R r b = 0


open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (traceGap metricConormal the_same_first_graph_has_its_actual_full_trace_and_green)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets
  (the_actual_continuous_closed_reads_have_their_bounded_carriers)

set_option Elab.async false
set_option maxRecDepth 8192

private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := (volume : Measure E4))).ne

private instance : IsFiniteMeasure σ := by
  unfold OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ
  infer_instance

private lemma ae_ball : ∀ᵐ x ∂μ, x ∈ Ball :=
  ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet

private lemma ae_closed_ball : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
  ae_ball.mono (fun _ hx => Metric.ball_subset_closedBall hx)

private lemma trace_value_ext {Tr : Submodule ℝ TraceJet} (hTr : SameTraceGraph Tr)
    {a b : Tr} (h : a.val.1 = b.val.1) : a = b := by
  have ha : a.val ∈ (Tr : Set TraceJet) := a.property
  have hb : b.val ∈ (Tr : Set TraceJet) := b.property
  rw [hTr] at ha hb
  change (fun q : Sphere × Sphere => a.val.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => a.val.1 θ) at ha
  change (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => b.val.1 θ) at hb
  rw [h] at ha
  exact Subtype.ext (Prod.ext h (Lp.ext (ha.trans hb.symm)))

private lemma sphere_tests_separate (u : BoundaryValue)
    (h : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ θ : Sphere, ψ (θ : E4) • u θ ∂σ) = 0) :
    ∀ᵐ θ ∂σ, u θ = 0 := by
  classical
  let incl : Sphere → E4 := Subtype.val
  have he : MeasurableEmbedding incl :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  let f : E4 → V := incl.extend (fun θ => u θ) 0
  have hread (θ : Sphere) : f (incl θ) = u θ :=
    Subtype.val_injective.extend_apply _ _ _
  have hf : Integrable f (σ.map incl) := by
    apply he.integrable_map_iff.mpr
    have hu : Integrable (fun θ : Sphere => u θ) σ := (Lp.memLp u).integrable (by norm_num)
    exact hu.congr (Eventually.of_forall fun θ => (hread θ).symm)
  have hfzero : ∀ᵐ x ∂σ.map incl, f x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    intro ψ hψ hK
    rw [he.integral_map]
    have hEq : (fun θ : Sphere => ψ (incl θ) • f (incl θ)) =ᵐ[σ]
        fun θ : Sphere => ψ (θ : E4) • u θ :=
      Eventually.of_forall fun θ => congrArg (fun v : V => ψ (incl θ) • v) (hread θ)
    exact (integral_congr_ae hEq).trans (h ψ hψ hK)
  exact (he.ae_map_iff.mp hfzero).mono (fun θ hθ => (hread θ).symm.trans hθ)

set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_residual_is_determined_by_its_smooth_tests :
    ExpectedActualSignedResidualIsDeterminedByItsSmoothTests := by
  intro Tr hTr y hTest
  have hy : Integrable (fun x : E4 => y.1 x) μ := (Lp.memLp y.1).integrable (by norm_num)
  have hInterior : ∀ᵐ x ∂μ, x ∈ Ball → y.1 x = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hy.locallyIntegrable.locallyIntegrableOn Ball)
    intro ψ hψ hK hs
    have hOff (θ : Sphere) : ψ (θ : E4) = 0 := by
      apply Function.notMem_support.mp
      intro hθ
      exact (Set.disjoint_left.mp Metric.sphere_disjoint_ball) θ.property
        (hs (subset_closure hθ))
    have h := hTest ψ hψ hK
    simpa only [mixedTest, hOff, zero_smul, integral_zero, add_zero] using h
  have hy₀ : (fun x : E4 => y.1 x) =ᵐ[μ] (0 : E4 → V) :=
    ae_ball.mp hInterior
  have hu : y.1 = 0 := Lp.ext (hy₀.trans (Lp.coeFn_zero V 3 μ).symm)
  have hBoundary : (fun θ : Sphere => y.2.val.1 θ) =ᵐ[σ] (0 : Sphere → V) := by
    apply sphere_tests_separate y.2.val.1
    intro ψ hψ hK
    have hv : (∫ x : E4, ψ x • y.1 x ∂μ) = 0 := by
      rw [← integral_zero (α := E4) (μ := μ) (G := V)]
      apply integral_congr_ae
      filter_upwards [hy₀] with x hx
      change y.1 x = 0 at hx
      change ψ x • y.1 x = 0
      rw [hx, smul_zero]
    have h := hTest ψ hψ hK
    rwa [mixedTest, hv, zero_add] at h
  have hv : y.2 = 0 := trace_value_ext hTr (Lp.ext (hBoundary.trans (Lp.coeFn_zero V 3 σ).symm))
  exact Prod.ext hu hv

private abbrev entry (G : MetricField) (i j : Fin 4) (x : E4) : ℝ := G x i j

private abbrev scalarAction : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ

private lemma continuous_derivative {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (derivative f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma continuous_coordinate (i : Fin 4) : Continuous (fun x : E4 => x i) :=
  (EuclideanSpace.proj i).continuous

private lemma weighted_integrable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsFiniteMeasure ν] {w : Z → ℝ} (hw : MemLp w ∞ ν) (u : Lp V 3 ν) :
    Integrable (fun x => w x • u x) ν :=
  (scalarAction.memLp_of_bilin 3 hw (Lp.memLp u)).integrable (by norm_num)

private lemma ball_weight_integrable {f : E4 → ℝ} (hf : Continuous f) (u : Value) :
    Integrable (fun x => f x • u x) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  exact weighted_integrable
    (memLp_top_of_bound hf.aestronglyMeasurable C (ae_closed_ball.mono hC)) u

private lemma sphere_weight_integrable {f : Sphere → ℝ} (hf : Continuous f) (u : BoundaryValue) :
    Integrable (fun θ => f θ • u θ) σ := by
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Sphere)).exists_bound_of_continuousOn
    hf.continuousOn
  exact weighted_integrable
    (memLp_top_of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)) u

private lemma integral_double_sum {Z W : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : Measure Z}
    (f : Fin 4 → Fin 4 → Z → W) (hf : ∀ i j, Integrable (f i j) ν) :
    (∫ x, ∑ i : Fin 4, ∑ j : Fin 4, f i j x ∂ν) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, f i j x ∂ν := by
  rw [integral_finsetSum Finset.univ
    (f := fun (i : Fin 4) x => ∑ j : Fin 4, f i j x)
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl (fun i _ =>
    integral_finsetSum Finset.univ (f := f i) (fun j _ => hf i j))

private lemma derivative_mul {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) :
    derivative (fun z => f z * g z) i x =
      f x * derivative g i x + derivative f i x * g x := by
  have hf' : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)).differentiableAt
  have hg' : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)).differentiableAt
  unfold derivative
  rw [fderiv_fun_mul hf' hg']
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [mul_comm (g x)]

private lemma weighted_green {X : Submodule ℝ (Jet 3)} (tr : X →L[ℝ] BoundaryValue)
    (hGreen : ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
      (∫ x : E4, derivative ψ i x • a.val.1 x ∂μ) =
        -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ θ : Sphere, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ))
    {G : MetricField} (hG : ∀ i j, ContDiff ℝ ∞ (entry G i j))
    (a : Fin 4 → X) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x : E4, ψ x • bulkRead G (fun j => (a j).val) x ∂μ) +
      (∫ θ : Sphere, ψ (θ : E4) • signedBoundaryRead G (fun j => tr (a j)) θ ∂σ) =
      -coefficientTest G ψ (fun j => (a j).val.1) := by
  let valueTerm (i j : Fin 4) (x : E4) : V :=
    (ψ x * derivative (entry G i j) i x) • (a j).val.1 x
  let rowTerm (i j : Fin 4) (x : E4) : V :=
    (ψ x * entry G i j x) • (a j).val.2 i x
  let testTerm (i j : Fin 4) (x : E4) : V :=
    (derivative ψ i x * entry G i j x) • (a j).val.1 x
  let boundaryTerm (i j : Fin 4) (θ : Sphere) : V :=
    (ψ (θ : E4) * entry G i j (θ : E4) * (θ : E4) i) • tr (a j) θ
  have hValue (i j : Fin 4) : Integrable (valueTerm i j) μ :=
    ball_weight_integrable (hψ.continuous.mul (continuous_derivative (hG i j) i)) _
  have hRow (i j : Fin 4) : Integrable (rowTerm i j) μ :=
    ball_weight_integrable (hψ.continuous.mul (hG i j).continuous) _
  have hTest (i j : Fin 4) : Integrable (testTerm i j) μ :=
    ball_weight_integrable ((continuous_derivative hψ i).mul (hG i j).continuous) _
  have hBoundary (i j : Fin 4) : Integrable (boundaryTerm i j) σ :=
    sphere_weight_integrable
      (((hψ.continuous.mul (hG i j).continuous).mul (continuous_coordinate i)).comp
        continuous_subtype_val) _
  have hPair (i j : Fin 4) :
      (∫ x, valueTerm i j x + rowTerm i j x ∂μ) =
        (∫ θ, boundaryTerm i j θ ∂σ) - (∫ x, testTerm i j x ∂μ) := by
    have h := hGreen (a j) (fun x => ψ x * entry G i j x) (hψ.mul (hG i j)) i
    have he : (fun x : E4 => derivative (fun z => ψ z * entry G i j z) i x • (a j).val.1 x) =
        fun x => valueTerm i j x + testTerm i j x := by
      funext x
      rw [derivative_mul hψ (hG i j), add_smul]
    rw [he, integral_add (hValue i j) (hTest i j)] at h
    change (∫ x, valueTerm i j x ∂μ) + (∫ x, testTerm i j x ∂μ) =
      -(∫ x, rowTerm i j x ∂μ) + (∫ θ, boundaryTerm i j θ ∂σ) at h
    rw [integral_add (hValue i j) (hRow i j)]
    calc
      _ = ((∫ x, valueTerm i j x ∂μ) + (∫ x, testTerm i j x ∂μ)) +
          (∫ x, rowTerm i j x ∂μ) - (∫ x, testTerm i j x ∂μ) := by abel
      _ = _ := by rw [h]; abel
  have hBulkRead (x : E4) : ψ x • bulkRead G (fun j => (a j).val) x =
      ∑ i : Fin 4, ∑ j : Fin 4, (valueTerm i j x + rowTerm i j x) := by
    simp only [bulkRead, Finset.smul_sum, smul_add, smul_smul, valueTerm, rowTerm, entry]
  have hBoundaryRead (θ : Sphere) :
      ψ (θ : E4) • signedBoundaryRead G (fun j => tr (a j)) θ =
        -(∑ j : Fin 4, ∑ i : Fin 4, boundaryTerm i j θ) := by
    simp only [signedBoundaryRead, metricConormal, smul_neg, Finset.sum_smul, Finset.smul_sum,
      smul_smul, boundaryTerm, entry]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  have hBulk : (∫ x : E4, ψ x • bulkRead G (fun j => (a j).val) x ∂μ) =
      ∑ i : Fin 4, ∑ j : Fin 4, ((∫ θ, boundaryTerm i j θ ∂σ) - (∫ x, testTerm i j x ∂μ)) := by
    simp_rw [hBulkRead]
    rw [integral_double_sum (fun i j x => valueTerm i j x + rowTerm i j x)
      (fun i j => (hValue i j).add (hRow i j))]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hPair i j))
  have hNormal : (∫ θ : Sphere, ψ (θ : E4) • signedBoundaryRead G (fun j => tr (a j)) θ ∂σ) =
      -(∑ i : Fin 4, ∑ j : Fin 4, ∫ θ, boundaryTerm i j θ ∂σ) := by
    simp_rw [hBoundaryRead, integral_neg]
    rw [integral_double_sum (fun j i => boundaryTerm i j) (fun j i => hBoundary i j)]
    exact congrArg Neg.neg (Finset.sum_comm (f := fun j i => ∫ θ, boundaryTerm i j θ ∂σ))
  rw [hBulk, hNormal]
  simp only [Finset.sum_sub_distrib]
  change _ = -(∑ i : Fin 4, ∑ j : Fin 4, ∫ x, testTerm i j x ∂μ)
  abel

set_option backward.isDefEq.respectTransparency false in
theorem the_same_residual_green_reads_only_the_physical_values :
    ExpectedActualResidualGreenReadsOnlyThePhysicalValues := by
  intro X tr Tr hComplete defect G R hx hTr hG hRows r hr a ψ hψ _
  obtain ⟨T, _, _, hGreen⟩ :=
    the_same_first_graph_has_its_actual_full_trace_and_green X tr Tr hx hTr
  obtain ⟨hValue, hNormal⟩ := hRows r hr a
  unfold mixedTest
  rw [integral_congr_ae (hValue.mono (fun x hx => congrArg (fun v : V => ψ x • v) hx)),
    integral_congr_ae (hNormal.mono (fun θ hθ => congrArg (fun v : V => ψ (θ : E4) • v) hθ))]
  exact weighted_green tr hGreen
    (fun i j => (hG i j).comp (contDiff_id.const_smul r)) a ψ hψ

private lemma integrals_tendsto_of_volume_values {u : ℕ → Value} {v : Value}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ x : E4, u n x ∂μ) atTop (𝓝 (∫ x : E4, v x ∂μ)) := by
  apply tendsto_integral_of_L1' (fun x : E4 => v x)
  · exact Eventually.of_forall (fun n => (Lp.memLp (u n)).integrable (by norm_num))
  let C := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal)
  have hC : C ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ univ)).ne
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp h
  have hUpper : Tendsto (fun n => eLpNorm (⇑(u n) - ⇑v) 3 μ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hLp (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => bot_le) (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num) ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable v)))

private abbrev multiplyValues : Lp ℝ ∞ μ →L[ℝ] Value →L[ℝ] Value :=
  scalarAction.holderL μ ∞ 3 3

private lemma bilinear_tendsto {P Q W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : P →L[ℝ] Q →L[ℝ] W) {c : ℕ → P} {d : P} {u : ℕ → Q} {v : Q}
    (hc : Tendsto c atTop (𝓝 d)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => B (c n) (u n)) atTop (𝓝 (B d v)) := by
  let mul (x : P × Q) : W := B x.1 x.2
  have hMul : Continuous mul := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hMul.tendsto (d, v)).comp (hc.prodMk_nhds hu)

private lemma multiply_values_integral (c : Lp ℝ ∞ μ) (u : Value) {f : E4 → ℝ}
    (hf : (fun x : E4 => c x) =ᵐ[μ] f) :
    (∫ x : E4, (multiplyValues c u) x ∂μ) = ∫ x : E4, f x • u x ∂μ := by
  apply integral_congr_ae
  filter_upwards [scalarAction.coeFn_holder (r := (3 : ℝ≥0∞)) c u, hf] with x h₁ h₂
  change (scalarAction.holder 3 c u) x = f x • u x
  calc
    _ = (c x : ℝ) • u x := h₁
    _ = _ := congrArg (fun r : ℝ => r • u x) h₂

set_option backward.isDefEq.respectTransparency false in
private lemma dilation_coefficient_carriers (G : MetricField) (ψ : E4 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (entry G i j)) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ℝ → Fin 4 → Fin 4 → Lp ℝ ∞ μ,
      (∀ i j, Continuous (fun s => c s i j)) ∧
        ∀ s i j, (fun x : E4 => c s i j x) =ᵐ[μ] fun x => derivative ψ i x * G (s • x) i j := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  obtain ⟨T₀, hT₀, _⟩ := the_actual_continuous_closed_reads_have_their_bounded_carriers ℝ
  let T : C(Closed, ℝ) →L[ℝ] Lp ℝ ∞ μ := T₀
  have hT (F : C(Closed, ℝ)) : (fun x : E4 => T F x) =ᵐ[μ] readClosed F := hT₀ F
  let joint (i j : Fin 4) : C(ℝ × Closed, ℝ) :=
    ⟨fun q => derivative ψ i (q.2 : E4) * G (q.1 • (q.2 : E4)) i j,
      ((continuous_derivative hψ i).comp (continuous_subtype_val.comp continuous_snd)).mul
        ((hG i j).continuous.comp (continuous_fst.smul
          (continuous_subtype_val.comp continuous_snd)))⟩
  refine ⟨fun s i j => T ((joint i j).curry s), ?_, ?_⟩
  · intro i j
    exact T.continuous.comp (joint i j).curry.continuous
  · intro s i j
    filter_upwards [hT ((joint i j).curry s), ae_closed_ball] with x h hx
    have hEval : readClosed ((joint i j).curry s) x = derivative ψ i x * G (s • x) i j := by
      simp only [readClosed, dite_eq_left hx]
      rfl
    exact h.trans hEval

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_dilation_coefficient_tests_are_strongly_continuous :
    ExpectedActualDilationCoefficientTestsAreStronglyContinuous := by
  intro G ψ t r a b hG hψ ht ha
  obtain ⟨c, hc, hcRead⟩ := dilation_coefficient_carriers G ψ hG hψ
  unfold coefficientTest
  refine tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => ?_))
  have hProd := bilinear_tendsto multiplyValues ((hc i j).continuousAt.tendsto.comp ht) (ha j)
  have hRead (s : ℝ) (u : Value) :
      (∫ x : E4, (multiplyValues (c s i j) u) x ∂μ) =
        ∫ x : E4, (derivative ψ i x * G (s • x) i j) • u x ∂μ :=
    multiply_values_integral (c s i j) u (hcRead s i j)
  simp_rw [← hRead]
  exact integrals_tendsto_of_volume_values hProd

set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_coulomb_zero_persists_at_the_same_strong_limit :
    ExpectedActualSignedCoulombZeroPersistsAtSameStrongLimit := by
  intro X tr Tr hComplete defect G R hx hTr hG hRows t r a b htMem hr ht ha hZero
  apply Subtype.ext
  change (R r b).val = (0 : Value × Tr)
  apply the_same_signed_residual_is_determined_by_its_smooth_tests Tr hTr
  intro ψ hψ hK
  have hGreen := the_same_residual_green_reads_only_the_physical_values X tr Tr defect G R
    hx hTr hG hRows
  have hMixed : mixedTest ψ (0 : Value × Tr) = 0 := by
    have hl : (fun x : E4 => ψ x • (0 : Value) x) =ᵐ[μ] (0 : E4 → V) := by
      filter_upwards [Lp.coeFn_zero V 3 μ] with x hx
      change (0 : Value) x = 0 at hx
      change ψ x • (0 : Value) x = 0
      rw [hx, smul_zero]
    have hn : (fun θ : Sphere => ψ (θ : E4) • (0 : BoundaryValue) θ) =ᵐ[σ] (0 : Sphere → V) := by
      filter_upwards [Lp.coeFn_zero V 3 σ] with θ hθ
      change (0 : BoundaryValue) θ = 0 at hθ
      change ψ (θ : E4) • (0 : BoundaryValue) θ = 0
      rw [hθ, smul_zero]
    change (∫ x : E4, ψ x • (0 : Value) x ∂μ) +
      (∫ θ : Sphere, ψ (θ : E4) • (0 : BoundaryValue) θ ∂σ) = 0
    simp only [integral_congr_ae hl, integral_congr_ae hn, Pi.zero_apply, integral_zero, add_zero]
  have hAt (n : ℕ) : coefficientTest (fun x => G (t n • x)) ψ (fun j => (a n j).val.1) = 0 := by
    have h := hGreen (t n) (htMem n) (a n) ψ hψ hK
    rw [hZero n] at h
    have hn : -coefficientTest (fun x => G (t n • x)) ψ (fun j => (a n j).val.1) = 0 :=
      h.symm.trans hMixed
    exact neg_eq_zero.mp hn
  have hLimit := the_same_dilation_coefficient_tests_are_strongly_continuous G ψ t r
    (fun n j => (a n j).val.1) (fun j => (b j).val.1) hG hψ ht ha
  have hC : coefficientTest (fun x => G (r • x)) ψ (fun j => (b j).val.1) = 0 :=
    tendsto_nhds_unique hLimit (tendsto_const_nhds.congr (fun n => (hAt n).symm))
  rw [hGreen r hr b ψ hψ hK, hC, neg_zero]

end KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues
