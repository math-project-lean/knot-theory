import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph smoothRead)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Value := Lp V 3 μ
abbrev BoundaryValue := Lp V 3 σ
abbrev BoundaryDifference := Lp V 3 (σ.prod σ)
abbrev TraceJet := BoundaryValue × BoundaryDifference

def sphericalDistance (x y : Sphere) : ℝ :=
  Real.arccos (inner ℝ (x : E4) (y : E4))

def traceGap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  ((sphericalDistance q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

def SameTraceGraph (Tr : Submodule ℝ TraceJet) : Prop :=
  (Tr : Set TraceJet) = {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => a.1 θ)}

def metricConormal (G : MetricField) (j : Fin 4) (θ : Sphere) : ℝ :=
  ∑ i : Fin 4, (θ : E4) i * G (θ : E4) i j

abbrev derivative (h : E4 → ℝ) (k : Fin 4) (x : E4) :=
  fderiv ℝ h x (S4StereographicMetric.basis k)

def bulkRead (G : MetricField) (a : Fin 4 → Jet 3) (x : E4) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (derivative (fun y : E4 => G y i j) i x • (a j).1 x + G x i j • (a j).2 i x)

def signedBoundaryRead (G : MetricField) (a : Fin 4 → BoundaryValue) (θ : Sphere) : V :=
  -(∑ j : Fin 4, metricConormal G j θ • a j θ)

def MetricRowsControlledBy (G H : MetricField) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
  (∀ x ∈ ClosedBall, ∀ i j, |G x i j - H x i j| ≤ ε) ∧
  (∀ x ∈ ClosedBall, ∀ k i j,
    |derivative (fun y => G y i j) k x - derivative (fun y => H y i j) k x| ≤ ε) ∧
  (∀ j θ, |metricConormal G j θ - metricConormal H j θ| ≤ ε) ∧
  ∀ j x y, |(metricConormal G j y - metricConormal H j y) -
      (metricConormal G j x - metricConormal H j x)| ≤ ε * sphericalDistance x y

def ExpectedActualFullTraceMatchesTheSameFirstGraph : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr],
    actualTraceGraph X tr → SameTraceGraph Tr →
    ∃ T : X →L[ℝ] Tr,
      (∀ a : X, (T a).val.1 = tr a) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → smoothRead a.val F →
        (fun q : Sphere × Sphere => (T a).val.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => F (θ : E4))) ∧
      ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
        (∫ x : E4, derivative ψ i x • a.val.1 x ∂μ) =
          -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
            (∫ θ : Sphere, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ)

def ExpectedActualBoundaryFamilyHasSameConormalReads : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Tr : Submodule ℝ TraceJet), SameTraceGraph Tr →
    ∃ (C : ℝ) (Q : MetricField → (Fin 4 → Tr) →L[ℝ] Tr), 0 < C ∧
      (∀ G : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ∀ a : Fin 4 → Tr,
        (fun θ : Sphere => (Q G a).val.1 θ) =ᵐ[σ]
          signedBoundaryRead G (fun j => (a j).val.1)) ∧
      ∀ (G H : MetricField) (ε : ℝ),
        (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
        (∀ i j, ContDiff ℝ ∞ (fun x => H x i j)) →
        MetricRowsControlledBy G H ε → ∀ a : Fin 4 → Tr, ‖Q G a - Q H a‖ ≤ C * ε * ‖a‖

def ExpectedActualBulkFamilyHasSameDivergenceReads : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ X : Submodule ℝ (Jet 3),
    ∃ (C : ℝ) (P : MetricField → (Fin 4 → X) →L[ℝ] Value), 0 < C ∧
      (∀ G : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ∀ a : Fin 4 → X,
        (fun x : E4 => P G a x) =ᵐ[μ] bulkRead G (fun j => (a j).val)) ∧
      ∀ (G H : MetricField) (ε : ℝ),
        (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
        (∀ i j, ContDiff ℝ ∞ (fun x => H x i j)) →
        MetricRowsControlledBy G H ε → ∀ a : Fin 4 → X, ‖P G a - P H a‖ ≤ C * ε * ‖a‖

def ExpectedActualFixedSignedGaugeResidualHasZeroBalance : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V),
    actualTraceGraph X tr → SameTraceGraph Tr →
    (∀ y : Value × Tr, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) →
    let Y := LinearMap.ker defect.toLinearMap
    ∃ (C : ℝ) (R : MetricField → (Fin 4 → X) →L[ℝ] Y), 0 < C ∧
      (∀ G : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) → ∀ a : Fin 4 → X,
        ((fun x : E4 => (R G a).val.1 x) =ᵐ[μ] bulkRead G (fun j => (a j).val)) ∧
        ((fun θ : Sphere => (R G a).val.2.val.1 θ) =ᵐ[σ] signedBoundaryRead G (fun j => tr (a j)))) ∧
      ∀ (G H : MetricField) (ε : ℝ),
        (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
        (∀ i j, ContDiff ℝ ∞ (fun x => H x i j)) →
        MetricRowsControlledBy G H ε → ∀ a : Fin 4 → X, ‖R G a - R H a‖ ≤ C * ε * ‖a‖

def ExpectedActualDilationSignedResidualIsOperatorContinuous : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) [CompleteSpace Tr] (defect : (Value × Tr) →L[ℝ] V),
    actualTraceGraph X tr → SameTraceGraph Tr →
    (∀ y : Value × Tr, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : Sphere, y.2.val.1 θ ∂σ)) →
    ∀ G : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
    let Y := LinearMap.ker defect.toLinearMap
    ∃ R : ℝ → (Fin 4 → X) →L[ℝ] Y,
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ s ∈ Icc (0 : ℝ) 1, |s - r| < δ →
          ∀ a : Fin 4 → X, ‖R s a - R r a‖ ≤ ε * ‖a‖) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ a : Fin 4 → X,
        let Gᵣ := fun x : E4 => G (r • x)
        ((fun x : E4 => (R r a).val.1 x) =ᵐ[μ] bulkRead Gᵣ (fun j => (a j).val)) ∧
        ((fun θ : Sphere => (R r a).val.2.val.1 θ) =ᵐ[σ] signedBoundaryRead Gᵣ (fun j => tr (a j)))

def ExpectedActualResidualZeroIsSamePhysicalCoulombRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) (a : Fin 4 → X) (y : Value × Tr),
    SameTraceGraph Tr →
    ∀ (G : MetricField) (ρ : E4 → ℝ) (β : Sphere → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ᵐ x ∂μ, 0 < ρ x) → (∀ θ : Sphere, 0 < β θ) →
      (∀ θ j, metricConormal G j θ = β θ * n θ j) →
      ((fun x : E4 => y.1 x) =ᵐ[μ] bulkRead G (fun j => (a j).val)) →
      ((fun θ : Sphere => y.2.val.1 θ) =ᵐ[σ] signedBoundaryRead G (fun j => tr (a j))) →
      (y = 0 ↔
        ((fun x : E4 => -(ρ x)⁻¹ • bulkRead G (fun j => (a j).val) x) =ᵐ[μ] 0) ∧
        ((fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] 0))


open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux
  (the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux)
open OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow
  (the_same_unit_ball_p3_trace_has_its_actual_normal_boundary_row)
open OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel
  (the_same_original_sphere_trace_has_its_actual_chord_cap_kernel)

set_option Elab.async false
set_option maxRecDepth 8192

private abbrev entry (G : MetricField) (i j : Fin 4) : E4 → ℝ := fun x => G x i j
private abbrev SmoothEntries (G : MetricField) : Prop := ∀ i j, ContDiff ℝ ∞ (entry G i j)

private abbrev traceFirst (Tr : Submodule ℝ TraceJet) : Tr →L[ℝ] BoundaryValue :=
  (ContinuousLinearMap.fst ℝ BoundaryValue BoundaryDifference).comp Tr.subtypeL

private lemma sphere_closed (x : Sphere) : (x : E4) ∈ ClosedBall :=
  Metric.sphere_subset_closedBall x.property

private lemma ball_ae_closed : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
  (ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet).mono
    (fun _ hx => Metric.ball_subset_closedBall hx)

private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := (volume : Measure E4))).ne

private instance : IsFiniteMeasure σ := by
  unfold OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ
  infer_instance

private lemma trace_ext {Tr : Submodule ℝ TraceJet} (hTr : SameTraceGraph Tr)
    {a b : Tr} (h : a.val.1 = b.val.1) : a = b := by
  have hA : a.val ∈ (Tr : Set TraceJet) := a.property
  have hB : b.val ∈ (Tr : Set TraceJet) := b.property
  rw [hTr] at hA hB
  change (fun q : Sphere × Sphere => a.val.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => a.val.1 θ) at hA
  change (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[σ.prod σ] traceGap (fun θ => b.val.1 θ) at hB
  rw [h] at hA
  exact Subtype.ext (Prod.ext h (Lp.ext (hA.trans hB.symm)))

set_option backward.isDefEq.respectTransparency false in
theorem the_same_first_graph_has_its_actual_full_trace_and_green :
    ExpectedActualFullTraceMatchesTheSameFirstGraph := by
  intro X tr Tr hComplete hx hTr
  obtain ⟨Xs, hXs, T, _, _, _, _, hSmooth, _, hGreen, _⟩ :=
    the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux Tr hTr hComplete
  have hEq : Xs = X := SetLike.coe_injective (hXs.trans hx.1.symm)
  subst Xs
  have hRead (a : X) : (T a).val.1 = tr a := by
    obtain ⟨f, z, hz, ht⟩ := hx.2.2 a
    have h1 : Tendsto (fun n => (T (z n)).val.1) atTop (𝓝 (T a).val.1) :=
      ((traceFirst Tr).comp T).continuous.continuousAt.tendsto.comp ht
    have h2 : Tendsto (fun n => tr (z n)) atTop (𝓝 (tr a)) :=
      tr.continuous.continuousAt.tendsto.comp ht
    have he (n : ℕ) : (T (z n)).val.1 = tr (z n) := by
      obtain ⟨hF, hK, hFread⟩ := hz n
      exact Lp.ext ((hSmooth (f n) (z n) hF hK hFread).1.trans
        (hx.2.1 (z n) (f n) hF hK hFread).symm)
    exact tendsto_nhds_unique h1 (h2.congr (fun n => (he n).symm))
  refine ⟨T, hRead, fun a F hF hK hr => (hSmooth F a hF hK hr).2, ?_⟩
  intro a ψ hψ i
  have h := hGreen a ψ hψ i
  rw [hRead a] at h
  exact h

private abbrev conormalExtension (G : MetricField) (j : Fin 4) (x : E4) : ℝ :=
  ∑ i : Fin 4, x i * G x i j

private lemma contDiff_coordinate (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) := by
  let p : E4 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i
  exact p.contDiff

private lemma conormal_extension_smooth {G : MetricField} (hG : SmoothEntries G) (j : Fin 4) :
    ContDiff ℝ ∞ (conormalExtension G j) := by
  apply ContDiff.sum
  intro i _
  exact (contDiff_coordinate i).mul (hG i j)

private lemma chord_bound :
    ∀ x y : Sphere, dist (x : E4) (y : E4) ≤ sphericalDistance x y :=
  the_same_original_sphere_trace_has_its_actual_chord_cap_kernel.1

private lemma closedBound {W : Type*} [NormedAddCommGroup W] {f : E4 → W}
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ClosedBall, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun x hx => (hC x hx).trans (le_max_right _ _)⟩

private lemma sphere_lipschitz_of_derivative {f : E4 → ℝ} (hf : Differentiable ℝ f)
    {B : ℝ} (hB : 0 ≤ B) (hDf : ∀ x ∈ ClosedBall, ‖fderiv ℝ f x‖ ≤ B) (x y : Sphere) :
    |f (y : E4) - f (x : E4)| ≤ B * sphericalDistance x y := by
  have h := (convex_closedBall (0 : E4) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) hDf (sphere_closed x) (sphere_closed y)
  have hdist : ‖(y : E4) - (x : E4)‖ ≤ sphericalDistance x y := by
    rw [← dist_eq_norm, dist_comm]
    exact chord_bound x y
  rw [← Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left hdist hB)

private def coordBounds (w : Fin 4 → Sphere → ℝ) (M L : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ L ∧ (∀ i x, |w i x| ≤ M) ∧
    ∀ i x y, |w i y - w i x| ≤ L * sphericalDistance x y

private abbrev BoundaryCoeff :=
  {w : Fin 4 → Sphere → ℝ // (∀ i, Measurable (w i)) ∧ ∃ M L : ℝ, coordBounds w M L}

private lemma conormal_mem {G : MetricField} (hG : SmoothEntries G) :
    (∀ i, Measurable (metricConormal G i)) ∧
      ∃ M L : ℝ, coordBounds (metricConormal G) M L := by
  classical
  have hs (i : Fin 4) := conormal_extension_smooth hG i
  have hm (i : Fin 4) := closedBound (hs i).continuous
  have hl (i : Fin 4) := closedBound ((hs i).continuous_fderiv (by norm_num))
  choose M hM hMV using hm
  choose L hL hLV using hl
  refine ⟨fun i => ((hs i).continuous.comp continuous_subtype_val).measurable,
    ∑ i, M i, ∑ i, L i, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => hM i)
  · exact Finset.sum_nonneg (fun i _ => hL i)
  · intro i x
    exact (hMV i x (sphere_closed x)).trans
      (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i))
  · intro i x y
    have h := sphere_lipschitz_of_derivative ((hs i).differentiable (by norm_num))
      (hL i) (hLV i) x y
    exact h.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)) (Real.arccos_nonneg _))

private def chooseBoundaryCoeff (G : MetricField) : BoundaryCoeff := by
  classical
  exact if hG : SmoothEntries G then ⟨metricConormal G, conormal_mem hG⟩
    else ⟨0, fun _ => measurable_const, 0, 0, by simp [coordBounds]⟩

private lemma chooseBoundaryCoeff_val (G : MetricField) (hG : SmoothEntries G) :
    (chooseBoundaryCoeff G).val = metricConormal G := by
  classical
  unfold chooseBoundaryCoeff
  rw [dite_eq_left hG]

set_option backward.isDefEq.respectTransparency false in
theorem the_same_metric_conormal_has_its_actual_boundary_operator :
    ExpectedActualBoundaryFamilyHasSameConormalReads := by
  intro Tr hTr
  obtain ⟨K, hK, _, hKernel⟩ := the_same_original_sphere_trace_has_its_actual_chord_cap_kernel.2
  obtain ⟨_, normal, _, _, _, hRead, _, hSub⟩ :=
    the_same_unit_ball_p3_trace_has_its_actual_normal_boundary_row V Tr hTr K hK chord_bound hKernel
  let Q : MetricField → (Fin 4 → Tr) →L[ℝ] Tr := fun G => normal (chooseBoundaryCoeff G)
  refine ⟨4 * (2 + K ^ (1 / 3 : ℝ)), Q, ?_, ?_, ?_⟩
  · have hK' : 0 ≤ K ^ (1 / 3 : ℝ) := Real.rpow_nonneg hK.le _
    linarith
  · intro G hG a
    have h := hRead (chooseBoundaryCoeff G) a
    change (fun θ : Sphere => (Q G a).val.1 θ) =ᵐ[σ]
      fun θ => -(∑ i : Fin 4, (chooseBoundaryCoeff G).val i θ • (a i).val.1 θ) at h
    rw [chooseBoundaryCoeff_val G hG] at h
    exact h
  · intro G H ε hG hH h a
    have hv : coordBounds (fun i x => (chooseBoundaryCoeff G).val i x -
        (chooseBoundaryCoeff H).val i x) ε ε := by
      rw [chooseBoundaryCoeff_val G hG, chooseBoundaryCoeff_val H hH]
      exact ⟨h.1, h.1, h.2.2.2.1, h.2.2.2.2⟩
    have hb := hSub (chooseBoundaryCoeff G) (chooseBoundaryCoeff H) ε ε hv
    change ‖Q G - Q H‖ ≤ _ at hb
    change ‖(Q G - Q H) a‖ ≤ _
    exact ((Q G - Q H).le_of_opNorm_le hb a).trans_eq (by ring)

local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private abbrev scalarAction : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ

private lemma continuous_memLp_top {w : E4 → ℝ} (hw : Continuous w) :
    MemLp w ⊤ μ := by
  obtain ⟨C, _, hC⟩ := closedBound hw
  exact memLp_top_of_bound hw.aestronglyMeasurable C
    (ball_ae_closed.mono (fun x hx => hC x hx))

private def volumeMultiplier (w : E4 → ℝ) : Value →L[ℝ] Value := by
  classical
  exact if hw : MemLp w ⊤ μ then (scalarAction.holderL μ ⊤ 3 3) (hw.toLp w)
    else 0

private lemma volumeMultiplier_read {w : E4 → ℝ} (hw : Continuous w) (u : Value) :
    (fun x : E4 => volumeMultiplier w u x) =ᵐ[μ] fun x => w x • u x := by
  let h := continuous_memLp_top hw
  simp only [volumeMultiplier, dite_eq_left h, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [scalarAction.coeFn_holder (r := (3 : ℝ≥0∞)) (h.toLp w) u, h.coeFn_toLp] with x h₁ h₂
  exact h₁.trans (congrArg (fun r : ℝ => r • u x) h₂)

private lemma volumeMultiplier_sub_bound {w z : E4 → ℝ} (hw : Continuous w) (hz : Continuous z)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x ∈ ClosedBall, |w x - z x| ≤ ε) (u : Value) :
    ‖volumeMultiplier w u - volumeMultiplier z u‖ ≤ ε * ‖u‖ := by
  let b := volumeMultiplier w u - volumeMultiplier z u
  have hp : ∀ᵐ x ∂μ, ‖b x‖ ≤ ‖(ε • u) x‖ := by
    filter_upwards [ball_ae_closed, (Lp.coeFn_sub (volumeMultiplier w u) (volumeMultiplier z u)),
      Lp.coeFn_smul ε u, volumeMultiplier_read hw u, volumeMultiplier_read hz u] with x hx hb ha hw' hz'
    change b x = _ at hb
    rw [hb, Pi.sub_apply, hw', hz', ha, Pi.smul_apply, ← sub_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg (u x))
  have hn : ‖b‖ ≤ ‖ε • u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable b) hp)
  exact hn.trans_eq (norm_smul_of_nonneg hε u)

private abbrev firstRead (X : Submodule ℝ (Jet 3)) : X →L[ℝ] Value :=
  (ContinuousLinearMap.fst ℝ Value (Fin 4 → Value)).comp X.subtypeL

private abbrev derivativeRead (X : Submodule ℝ (Jet 3)) (i : Fin 4) : X →L[ℝ] Value :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ Value (Fin 4 → Value)).comp X.subtypeL)

private abbrev bulkEntry (X : Submodule ℝ (Jet 3)) (G : MetricField) (i j : Fin 4) :
    (Fin 4 → X) →L[ℝ] Value :=
  ((volumeMultiplier (derivative (entry G i j) i)).comp ((firstRead X).comp (ContinuousLinearMap.proj j))) +
    ((volumeMultiplier (entry G i j)).comp ((derivativeRead X i).comp (ContinuousLinearMap.proj j)))

private def bulkOperator (X : Submodule ℝ (Jet 3)) (G : MetricField) :
    (Fin 4 → X) →L[ℝ] Value :=
  ∑ i : Fin 4, ∑ j : Fin 4, bulkEntry X G i j

private lemma bulkOperator_apply (X : Submodule ℝ (Jet 3)) (G : MetricField) (a : Fin 4 → X) :
    bulkOperator X G a = ∑ i : Fin 4, ∑ j : Fin 4, (
      volumeMultiplier (derivative (entry G i j) i) (a j).val.1 +
      volumeMultiplier (entry G i j) ((a j).val.2 i)) := by
  simp [bulkOperator, bulkEntry, firstRead, derivativeRead]

private lemma derivative_continuous {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (derivative f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma lp_sum_read {ι : Type*} [Fintype ι] (v : ι → Value) (f : ι → E4 → V)
    (h : ∀ i, (fun x : E4 => v i x) =ᵐ[μ] f i) :
    (fun x : E4 => (∑ i, v i) x) =ᵐ[μ] fun x => ∑ i, f i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, eventually_all.2 h] with x h₁ h₂
  simp only [h₁, h₂]

private lemma bulkOperator_read (X : Submodule ℝ (Jet 3)) {G : MetricField} (hG : SmoothEntries G)
    (a : Fin 4 → X) :
    (fun x : E4 => bulkOperator X G a x) =ᵐ[μ] bulkRead G (fun j => (a j).val) := by
  rw [bulkOperator_apply]
  unfold bulkRead
  apply lp_sum_read
  intro i
  apply lp_sum_read
  intro j
  exact (Lp.coeFn_add _ _).trans
    ((volumeMultiplier_read (derivative_continuous (hG i j) i) (a j).val.1).add
      (volumeMultiplier_read (hG i j).continuous ((a j).val.2 i)))

private lemma value_norm_le {X : Submodule ℝ (Jet 3)} (a : Fin 4 → X) (j : Fin 4) :
    ‖(a j).val.1‖ ≤ ‖a‖ :=
  (norm_fst_le (a j).val).trans (norm_le_pi_norm a j)

private lemma row_norm_le {X : Submodule ℝ (Jet 3)} (a : Fin 4 → X) (i j : Fin 4) :
    ‖(a j).val.2 i‖ ≤ ‖a‖ :=
  (norm_le_pi_norm (a j).val.2 i).trans ((norm_snd_le (a j).val).trans (norm_le_pi_norm a j))

set_option backward.isDefEq.respectTransparency false in
theorem the_same_metric_has_its_actual_bulk_divergence_operator :
    ExpectedActualBulkFamilyHasSameDivergenceReads := by
  intro X
  refine ⟨32, bulkOperator X, by norm_num, fun G hG a => bulkOperator_read X hG a, ?_⟩
  intro G H ε hG hH h a
  let w := fun (K : MetricField) (i j : Fin 4) =>
    volumeMultiplier (derivative (entry K i j) i) (a j).val.1
  let z := fun (K : MetricField) (i j : Fin 4) =>
    volumeMultiplier (entry K i j) ((a j).val.2 i)
  have hw (i j : Fin 4) : ‖w G i j - w H i j‖ ≤ ε * ‖a‖ :=
    (volumeMultiplier_sub_bound (derivative_continuous (hG i j) i) (derivative_continuous (hH i j) i)
      h.1 (fun x hx => h.2.2.1 x hx i i j) (a j).val.1).trans
      (mul_le_mul_of_nonneg_left (value_norm_le a j) h.1)
  have hz (i j : Fin 4) : ‖z G i j - z H i j‖ ≤ ε * ‖a‖ :=
    (volumeMultiplier_sub_bound (hG i j).continuous (hH i j).continuous h.1
      (fun x hx => h.2.1 x hx i j) ((a j).val.2 i)).trans
      (mul_le_mul_of_nonneg_left (row_norm_le a i j) h.1)
  have he : bulkOperator X G a - bulkOperator X H a =
      ∑ i : Fin 4, ∑ j : Fin 4, ((w G i j - w H i j) + (z G i j - z H i j)) := by
    simp only [bulkOperator_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (w G i j + z G i j) - (w H i j + z H i j) = _
    abel
  rw [he]
  calc
    _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, ((w G i j - w H i j) + (z G i j - z H i j))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (ε * ‖a‖ + ε * ‖a‖) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      exact (norm_add_le _ _).trans (add_le_add (hw i j) (hz i j))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring


private lemma weighted_integrable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsFiniteMeasure ν] {w : Z → ℝ} (hw : MemLp w ⊤ ν) (v : Lp V 3 ν) :
    Integrable (fun x => w x • v x) ν :=
  (scalarAction.memLp_of_bilin 3 hw (Lp.memLp v)).integrable (by norm_num)

private lemma sphere_memLp_top {w : Sphere → ℝ} (hw : Continuous w) : MemLp w ⊤ σ := by
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Sphere)).exists_bound_of_continuousOn
    hw.continuousOn
  exact memLp_top_of_bound hw.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x trivial)

private abbrev greenBoundaryTerm {X : Submodule ℝ (Jet 3)} (tr : X →L[ℝ] BoundaryValue)
    (G : MetricField) (a : Fin 4 → X) (i j : Fin 4) (θ : Sphere) : V :=
  (G (θ : E4) i j * (θ : E4) i) • tr (a j) θ

private lemma signed_integral_balance {X : Submodule ℝ (Jet 3)} (tr : X →L[ℝ] BoundaryValue)
    (hGreen : ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
      (∫ x : E4, derivative ψ i x • a.val.1 x ∂μ) =
        -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ θ : Sphere, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ))
    {G : MetricField} (hG : SmoothEntries G) (a : Fin 4 → X) :
    (∫ x : E4, bulkRead G (fun j => (a j).val) x ∂μ) +
      (∫ θ : Sphere, signedBoundaryRead G (fun j => tr (a j)) θ ∂σ) = 0 := by
  let valueTerm := fun (i j : Fin 4) (x : E4) =>
    derivative (entry G i j) i x • (a j).val.1 x
  let rowTerm := fun (i j : Fin 4) (x : E4) => G x i j • (a j).val.2 i x
  have hValue (i j : Fin 4) : Integrable (valueTerm i j) μ :=
    weighted_integrable (continuous_memLp_top (derivative_continuous (hG i j) i)) (a j).val.1
  have hRow (i j : Fin 4) : Integrable (rowTerm i j) μ :=
    weighted_integrable (continuous_memLp_top (hG i j).continuous) ((a j).val.2 i)
  have hB (i j : Fin 4) : Integrable (greenBoundaryTerm tr G a i j) σ :=
    weighted_integrable (sphere_memLp_top
      (((hG i j).continuous.mul (contDiff_coordinate i).continuous).comp continuous_subtype_val))
      (tr (a j))
  have hRowGreen (i j : Fin 4) :
      (∫ x, valueTerm i j x + rowTerm i j x ∂μ) =
        ∫ θ, greenBoundaryTerm tr G a i j θ ∂σ := by
    rw [integral_add (hValue i j) (hRow i j)]
    have h := hGreen (a j) (entry G i j) (hG i j) i
    change (∫ x, valueTerm i j x ∂μ) =
      -(∫ x, rowTerm i j x ∂μ) + (∫ θ, greenBoundaryTerm tr G a i j θ ∂σ) at h
    rw [h]
    abel
  have hBulk : (∫ x : E4, bulkRead G (fun j => (a j).val) x ∂μ) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ θ, greenBoundaryTerm tr G a i j θ ∂σ := by
    change (∫ x, ∑ i : Fin 4, ∑ j : Fin 4, (valueTerm i j x + rowTerm i j x) ∂μ) = _
    have hInt (i : Fin 4) : Integrable (fun x : E4 =>
        ∑ j : Fin 4, (valueTerm i j x + rowTerm i j x)) μ :=
      integrable_finsetSum Finset.univ (fun j _ => (hValue i j).add (hRow i j))
    rw [integral_finsetSum Finset.univ
      (f := fun (i : Fin 4) (x : E4) => ∑ j : Fin 4, (valueTerm i j x + rowTerm i j x))
      (fun i _ => hInt i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (f := fun (j : Fin 4) x => valueTerm i j x + rowTerm i j x)
      (fun j _ => (hValue i j).add (hRow i j))]
    exact Finset.sum_congr rfl (fun j _ => hRowGreen i j)
  have hBoundary : (∫ θ : Sphere, signedBoundaryRead G (fun j => tr (a j)) θ ∂σ) =
      -(∑ j : Fin 4, ∑ i : Fin 4, ∫ θ, greenBoundaryTerm tr G a i j θ ∂σ) := by
    have he (θ : Sphere) : signedBoundaryRead G (fun j => tr (a j)) θ =
        -(∑ j : Fin 4, ∑ i : Fin 4, greenBoundaryTerm tr G a i j θ) := by
      unfold signedBoundaryRead metricConormal
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl (fun i _ => by
        change ((θ : E4) i * G (θ : E4) i j) • tr (a j) θ =
          (G (θ : E4) i j * (θ : E4) i) • tr (a j) θ
        rw [mul_comm])
    simp_rw [he]
    rw [integral_neg, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hB i j))]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => integral_finsetSum _ (fun i _ => hB i j))
  rw [hBulk, hBoundary, Finset.sum_comm (f := fun j i =>
    ∫ θ, greenBoundaryTerm tr G a i j θ ∂σ), add_neg_cancel]

private abbrev traceColumns {X : Submodule ℝ (Jet 3)} {Tr : Submodule ℝ TraceJet}
    (T : X →L[ℝ] Tr) : (Fin 4 → X) →L[ℝ] (Fin 4 → Tr) :=
  ContinuousLinearMap.pi fun j => T.comp (ContinuousLinearMap.proj j)

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_coulomb_residual_has_its_actual_compatible_range :
    ExpectedActualFixedSignedGaugeResidualHasZeroBalance := by
  classical
  intro X tr Tr hComplete defect hx hTr hDefect
  obtain ⟨T, hFirst, _, hGreen⟩ :=
    the_same_first_graph_has_its_actual_full_trace_and_green X tr Tr hx hTr
  obtain ⟨C₀, P, hC₀, hP, hPdiff⟩ := the_same_metric_has_its_actual_bulk_divergence_operator X
  obtain ⟨C₁, Q, hC₁, hQ, hQdiff⟩ := the_same_metric_conormal_has_its_actual_boundary_operator Tr hTr
  obtain ⟨K, hK, hKbound⟩ := T.bound
  let Y := LinearMap.ker defect.toLinearMap
  let L : (Fin 4 → X) →L[ℝ] (Fin 4 → Tr) := traceColumns T
  let S (G : MetricField) : (Fin 4 → X) →L[ℝ] Value × Tr := (P G).prod ((Q G).comp L)
  have hL (a : Fin 4 → X) : ‖L a‖ ≤ K * ‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (norm_nonneg a))).2
    intro j
    change ‖T (a j)‖ ≤ _
    exact (hKbound (a j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) hK.le)
  have hQread {G : MetricField} (hG : SmoothEntries G) (a : Fin 4 → X) :
      (fun θ : Sphere => (Q G (L a)).val.1 θ) =ᵐ[σ] signedBoundaryRead G (fun j => tr (a j)) := by
    have he : (fun j => (L a j).val.1) = (fun j => tr (a j)) := funext (fun j => hFirst (a j))
    rw [← he]
    exact hQ G hG (L a)
  have hKer {G : MetricField} (hG : SmoothEntries G) (a : Fin 4 → X) : S G a ∈ Y := by
    change defect (S G a) = 0
    rw [hDefect]
    change (∫ x : E4, P G a x ∂μ) + (∫ θ : Sphere, (Q G (L a)).val.1 θ ∂σ) = 0
    rw [integral_congr_ae (hP G hG a), integral_congr_ae (hQread hG a)]
    exact signed_integral_balance tr hGreen hG a
  let R (G : MetricField) : (Fin 4 → X) →L[ℝ] Y :=
    if hG : SmoothEntries G then (S G).codRestrict Y (hKer hG) else 0
  have hR (G : MetricField) (hG : SmoothEntries G) (a : Fin 4 → X) :
      (R G a).val = (P G a, Q G (L a)) := by
    dsimp only [R]
    split
    · rfl
    · rename_i h
      exact (h hG).elim
  refine ⟨C₀ + C₁ * K, R, by positivity, ?_, ?_⟩
  · intro G hG a
    rw [hR G hG a]
    exact ⟨hP G hG a, hQread hG a⟩
  · intro G H ε hG hH hd a
    change ‖(R G a).val - (R H a).val‖ ≤ _
    rw [hR G hG a, hR H hH a]
    change max ‖P G a - P H a‖ ‖Q G (L a) - Q H (L a)‖ ≤ _
    apply max_le
    · exact (hPdiff G H ε hG hH hd a).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hC₁.le hK.le)) hd.1) (norm_nonneg a))
    · calc
        _ ≤ C₁ * ε * ‖L a‖ := hQdiff G H ε hG hH hd (L a)
        _ ≤ C₁ * ε * (K * ‖a‖) :=
          mul_le_mul_of_nonneg_left (hL a) (mul_nonneg hC₁.le hd.1)
        _ = (C₁ * K) * ε * ‖a‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC₀.le) hd.1) (norm_nonneg a)

private abbrev dilateMetric (G : MetricField) (r : ℝ) : MetricField := fun x => G (r • x)

private lemma dilated_smooth {G : MetricField} (hG : SmoothEntries G) (r : ℝ) :
    SmoothEntries (dilateMetric G r) :=
  fun i j => (hG i j).comp (contDiff_id.const_smul r)

private abbrev xDerivative (f : ℝ × E4 → ℝ) (p : ℝ × E4) : E4 →L[ℝ] ℝ :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E4)

private lemma derivative_slice {f : ℝ × E4 → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E4) :
    HasFDerivAt (fun y : E4 => f (r, y)) (xDerivative f (r, x)) x := by
  have hs : HasFDerivAt (fun y : E4 => (r, y)) (ContinuousLinearMap.inr ℝ ℝ E4) x := by
    have h₁ : HasFDerivAt (fun _ : E4 => r) (0 : E4 →L[ℝ] ℝ) x := hasFDerivAt_const r x
    have h₂ : HasFDerivAt (fun y : E4 => y) (ContinuousLinearMap.id ℝ E4) x := hasFDerivAt_id x
    exact h₁.prodMk h₂
  exact ((hf.differentiable (by norm_num) (r, x)).hasFDerivAt).comp x hs

private lemma joint_slice_close {f : ℝ × E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    {r ε : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 r, s ∈ Icc (0 : ℝ) 1 → ∀ x ∈ ClosedBall,
      |f (s, x) - f (r, x)| ≤ ε ∧
      ‖fderiv ℝ (fun z : E4 => f (s, z)) x - fderiv ℝ (fun z : E4 => f (r, z)) x‖ ≤ ε := by
  let F (p : ℝ × E4) := (f p, xDerivative f p)
  have hx : Continuous (xDerivative f) :=
    (hf.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hF : Continuous F := hf.continuous.prodMk hx
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ClosedBall) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, h⟩ := (Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn)) ε hε
  filter_upwards [Metric.ball_mem_nhds r hδ] with s hs hsr x hxb
  have hp : dist (s, x) (r, x) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (Metric.mem_ball.mp hs)
  have hh := h (s, x) ⟨hsr, hxb⟩ (r, x) ⟨hr, hxb⟩ hp
  change dist (F (s, x)) (F (r, x)) < ε at hh
  rw [Prod.dist_eq, max_lt_iff] at hh
  refine ⟨?_, ?_⟩
  · simpa only [F, Real.dist_eq] using hh.1.le
  · rw [(derivative_slice hf s x).fderiv, (derivative_slice hf r x).fderiv]
    simpa only [F, dist_eq_norm] using hh.2.le

private abbrev jointEntry (G : MetricField) (i j : Fin 4) (p : ℝ × E4) : ℝ :=
  G (p.1 • p.2) i j

private abbrev jointConormal (G : MetricField) (j : Fin 4) (p : ℝ × E4) : ℝ :=
  ∑ i : Fin 4, p.2 i * jointEntry G i j p

private lemma joint_entry_smooth {G : MetricField} (hG : SmoothEntries G) (i j : Fin 4) :
    ContDiff ℝ ∞ (jointEntry G i j) :=
  (hG i j).comp (contDiff_fst.smul contDiff_snd)

private lemma joint_conormal_smooth {G : MetricField} (hG : SmoothEntries G) (j : Fin 4) :
    ContDiff ℝ ∞ (jointConormal G j) := by
  apply ContDiff.sum
  intro i _
  exact ((contDiff_coordinate i).comp contDiff_snd).mul (joint_entry_smooth hG i j)

private lemma basis_norm (k : Fin 4) : ‖S4StereographicMetric.basis k‖ = 1 := by
  simp [S4StereographicMetric.basis]

private lemma dilation_rows_eventually {G : MetricField} (hG : SmoothEntries G)
    {r ε : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 r, s ∈ Icc (0 : ℝ) 1 →
      MetricRowsControlledBy (dilateMetric G s) (dilateMetric G r) ε := by
  have hEntry := eventually_all.2 (fun i : Fin 4 => eventually_all.2 (fun j : Fin 4 =>
    joint_slice_close (joint_entry_smooth hG i j) hr hε))
  have hNormal := eventually_all.2 (fun j : Fin 4 =>
    joint_slice_close (joint_conormal_smooth hG j) hr hε)
  filter_upwards [hEntry, hNormal] with s hs hn hsr
  refine ⟨hε.le, ?_, ?_, ?_, ?_⟩
  · intro x hx i j
    exact (hs i j hsr x hx).1
  · intro x hx k i j
    have hd := (hs i j hsr x hx).2
    let A : E4 →L[ℝ] ℝ := fderiv ℝ (entry (dilateMetric G s) i j) x -
      fderiv ℝ (entry (dilateMetric G r) i j) x
    have hA : ‖A‖ ≤ ε := hd
    have h := A.le_of_opNorm_le hA (S4StereographicMetric.basis k)
    simpa only [A, _root_.sub_apply, Real.norm_eq_abs, basis_norm, mul_one] using h
  · intro j θ
    exact (hn j hsr (θ : E4) (sphere_closed θ)).1
  · intro j x y
    let f (z : E4) : ℝ := jointConormal G j (s, z) - jointConormal G j (r, z)
    have hD (z : E4) : HasFDerivAt f (xDerivative (jointConormal G j) (s, z) -
        xDerivative (jointConormal G j) (r, z)) z :=
      (derivative_slice (joint_conormal_smooth hG j) s z).sub
        (derivative_slice (joint_conormal_smooth hG j) r z)
    have hd : Differentiable ℝ f := fun z => (hD z).differentiableAt
    have hB (z : E4) (hz : z ∈ ClosedBall) : ‖fderiv ℝ f z‖ ≤ ε := by
      rw [(hD z).fderiv, ← (derivative_slice (joint_conormal_smooth hG j) s z).fderiv,
        ← (derivative_slice (joint_conormal_smooth hG j) r z).fderiv]
      exact (hn j hsr z hz).2
    exact sphere_lipschitz_of_derivative hd hε.le hB x y

set_option backward.isDefEq.respectTransparency false in
theorem the_same_metric_dilation_has_its_operator_continuous_signed_residual :
    ExpectedActualDilationSignedResidualIsOperatorContinuous := by
  intro X tr Tr hComplete defect hx hTr hDefect G hG
  obtain ⟨C, S, hC, hRows, hDiff⟩ :=
    the_same_signed_coulomb_residual_has_its_actual_compatible_range X tr Tr defect
      hx hTr hDefect
  refine ⟨fun r => S (dilateMetric G r), ?_, ?_⟩
  · intro r hr ε hε
    have he := dilation_rows_eventually hG hr (div_pos hε hC)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp he
    refine ⟨δ, hδ, fun s hs hsr a => ?_⟩
    have hm : s ∈ Metric.ball r δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hsr
    have h := hDiff (dilateMetric G s) (dilateMetric G r) (ε / C)
      (dilated_smooth hG s) (dilated_smooth hG r) (hsub hm hs) a
    rwa [mul_div_cancel₀ ε hC.ne'] at h
  · intro r _ a
    exact hRows (dilateMetric G r) (dilated_smooth hG r) a

private lemma boundary_scaled {X : Submodule ℝ (Jet 3)} (tr : X →L[ℝ] BoundaryValue)
    (a : Fin 4 → X) (G : MetricField) (β : Sphere → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hn : ∀ θ j, metricConormal G j θ = β θ * n θ j) (θ : Sphere) :
    signedBoundaryRead G (fun j => tr (a j)) θ =
      -(β θ • ∑ j : Fin 4, n θ j • tr (a j) θ) := by
  unfold signedBoundaryRead
  simp only [hn, mul_smul, Finset.smul_sum]

set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_residual_vanishes_iff_its_actual_coulomb_rows_vanish :
    ExpectedActualResidualZeroIsSamePhysicalCoulombRows := by
  intro X tr Tr a y hTr G ρ β n
  refine fun hρ hβ hn hValue hNormal => ?_
  let f := bulkRead G (fun j => (a j).val)
  let b := fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ
  have hB (θ : Sphere) : signedBoundaryRead G (fun j => tr (a j)) θ = -(β θ • b θ) :=
    boundary_scaled tr a G β n hn θ
  constructor
  · intro hy
    have hu : (fun x : E4 => y.1 x) =ᵐ[μ] fun _ => 0 := by
      rw [hy]
      exact Lp.coeFn_zero V 3 μ
    have hv : (fun θ : Sphere => y.2.val.1 θ) =ᵐ[σ] fun _ => 0 := by
      rw [hy]
      exact Lp.coeFn_zero V 3 σ
    constructor
    · filter_upwards [hValue.symm.trans hu] with x hx
      change -(ρ x)⁻¹ • f x = 0
      change f x = 0 at hx
      rw [hx, smul_zero]
    · filter_upwards [hNormal.symm.trans hv] with θ hθ
      rw [hB] at hθ
      have hb := neg_eq_zero.mp hθ
      exact (smul_eq_zero.mp hb).resolve_left (hβ θ).ne'
  · rintro ⟨hu, hv⟩
    have hU : y.1 = 0 := by
      apply Lp.ext
      filter_upwards [hValue, hρ, hu, Lp.coeFn_zero V 3 μ] with x hA hR hZero hZ
      have hmul : (-(ρ x)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hR.ne')
      have hz : f x = 0 := (smul_eq_zero.mp hZero).resolve_left hmul
      exact hA.trans (hz.trans hZ.symm)
    have hV : y.2 = 0 := by
      apply trace_ext hTr
      apply Lp.ext
      filter_upwards [hNormal, hv, Lp.coeFn_zero V 3 σ] with θ hA hZero hZ
      change b θ = 0 at hZero
      rw [hB, hZero, smul_zero, neg_zero] at hA
      exact hA.trans hZ.symm
    exact Prod.ext hU hV

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows
