import KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall
open KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm

namespace KnotHolonomy.ProofExecution20261113.EverySequenceOfLimitUnitJetsHasAStrongSubsequenceInItsTrueValueSlot

universe u


private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev μ := (volume : Measure E).restrict (Metric.ball 0 1)

private instance : IsFiniteMeasure μ := by
  exact MeasureTheory.isFiniteMeasure_restrict.2
    (measure_ball_lt_top (μ := (volume : Measure E))).ne

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def lower {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Lp E q μ) : Lp E p μ :=
  ((Lp.memLp f).mono_exponent hpq).toLp f

private lemma lower_ae {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Lp E q μ) :
    (fun x => lower hpq f x) =ᵐ[μ] fun x => f x :=
  MemLp.coeFn_toLp _

private lemma lower_dist_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f g : Lp E q μ) :
    dist (lower hpq f) (lower hpq g) ≤
      (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * dist f g := by
  rw [Lp.dist_def, Lp.dist_def]
  have he := eLpNorm_congr_ae (p := p) ((lower_ae hpq f).sub (lower_ae hpq g))
  change (eLpNorm (⇑(lower hpq f) - ⇑(lower hpq g)) p μ) =
    eLpNorm (⇑f - ⇑g) p μ at he
  rw [he, mul_comm, ← ENNReal.toReal_mul]
  have hfin := ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_ne_top
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))
  have hμ₀ : μ univ ≠ 0 := by
    simpa only [μ, Measure.restrict_apply_univ] using
      (Metric.isOpen_ball.measure_pos (volume : Measure E)
        ⟨0, Metric.mem_ball_self (ε := 1) zero_lt_one⟩).ne'
  have hμ : μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hμ₀ (measure_ne_top μ _)
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hμ) h

private lemma continuous_lower {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Continuous (lower hpq) := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toNNReal)
    (fun f g => ?_)).continuous
  exact lower_dist_le hpq f g

private lemma slot_distance
    {V : Type*} [NormedAddCommGroup V]
    (P : V → E) (u : Lp V 2 μ) (z v : Lp E 1 μ)
    (hz : ⇑z =ᵐ[μ] fun p => P (u p)) :
    dist z v = ∫ p, ‖P (u p) - v p‖ ∂μ := by
  have hd := (Lp.aestronglyMeasurable z).sub (Lp.aestronglyMeasurable v)
  rw [Lp.dist_def, eLpNorm_one_eq_lintegral_enorm hd, ← integral_norm_eq_lintegral_enorm hd]
  apply integral_congr_ae
  filter_upwards [hz] with p hp
  change ‖z p - v p‖ = _
  rw [hp]

theorem the_value_slots_of_the_full_closed_first_jet_unit_family_admit_a_true_strong_one_norm_subsequence :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let D := {z : H | ‖z‖ ≤ 1 ∧ ∃ f : E → E, ContDiff ℝ 1 f ∧ (⇑z =ᵐ[μ] jet f)}
    ∀ x : ℕ → H, (∀ j, x j ∈ closure D) →
      ∃ (φ : ℕ → ℕ) (v : Lp E 1 μ), StrictMono φ ∧
        Tendsto (fun j => ∫ p, ‖x (φ j) p 0 - v p‖ ∂μ) atTop (𝓝 0) := by
  intro E e V jet B μ H D x hx
  let S := {f : E → E | ContDiff ℝ 1 f ∧ ∃ z : H, ‖z‖ ≤ 1 ∧ (⇑z =ᵐ[μ] jet f)}
  let A := {y : Lp E 1 μ | ∃ f ∈ S, ⇑y =ᵐ[μ] f}
  have hA : TotallyBounded A := by
    refine uniform_inward_average_errors_give_actual_total_boundedness_in_the_one_norm_on_the_free_ball
      S (fun _ hf => hf.1.continuous) ?_
    intro δ hδ
    obtain ⟨ε, r, M, hε, hr, hlt, hfit, hAverage⟩ :=
      the_same_scaled_averages_approximate_every_smooth_representative_uniformly_in_the_first_jet_unit_ball
        δ hδ
    exact ⟨ε, r, M, hε, hr, hlt, hfit, hAverage⟩
  let P : V →L[ℝ] E := PiLp.proj 2 (fun _ : Fin 4 => E) 0
  let P₂ : H →L[ℝ] Lp E 2 μ := P.compLpL 2 μ
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let P₁ : H → Lp E 1 μ := lower h12 ∘ P₂
  have hCont : Continuous P₁ := (continuous_lower h12).comp P₂.continuous
  have hRep (z : H) : ⇑(P₁ z) =ᵐ[μ] (fun p => P (z p)) :=
    (lower_ae h12 (P₂ z)).trans (P.coeFn_compLpL z)
  have hImg : P₁ '' D ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzNorm, f, hf, hJet⟩ := hz
    refine ⟨f, ⟨hf, z, hzNorm, hJet⟩, (hRep z).trans ?_⟩
    filter_upwards [hJet] with p hp
    change z p 0 = f p
    rw [hp]
    rfl
  have hClosedImage : P₁ '' closure D ⊆ closure A :=
    (image_closure_subset_closure_image hCont).trans (closure_mono hImg)
  have hCompact : IsCompact (closure A) :=
    hA.closure.isCompact_of_isClosed isClosed_closure
  have hMem (j : ℕ) : P₁ (x j) ∈ closure A := hClosedImage ⟨x j, hx j, rfl⟩
  obtain ⟨v, _, φ, hφ, hv⟩ := hCompact.tendsto_subseq hMem
  refine ⟨φ, v, hφ, ?_⟩
  have hDist : Tendsto (fun j => dist (P₁ (x (φ j))) v) atTop (𝓝 0) := by
    have hd : Continuous (fun y : Lp E 1 μ => dist y v) := continuous_id.dist continuous_const
    have hLimit := (hd.tendsto v).comp hv
    change Tendsto (fun j => dist (P₁ (x (φ j))) v) atTop (𝓝 (dist v v)) at hLimit
    simpa only [dist_self] using hLimit
  have heq (j : ℕ) :
      dist (P₁ (x (φ j))) v = ∫ p, ‖x (φ j) p 0 - v p‖ ∂μ :=
    slot_distance P (x (φ j)) (P₁ (x (φ j))) v (hRep _)
  simpa only [heq] using hDist

end KnotHolonomy.ProofExecution20261113.EverySequenceOfLimitUnitJetsHasAStrongSubsequenceInItsTrueValueSlot
