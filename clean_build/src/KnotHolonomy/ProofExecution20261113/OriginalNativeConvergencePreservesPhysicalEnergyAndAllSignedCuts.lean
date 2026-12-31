import KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts

universe u

open private norm_sq_l1_limit norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private restricted_square_limit from
  KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail

private theorem absolute_square_limit {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P} {fs : ℕ → Lp V 2 μ} {f : Lp V 2 μ}
    (h : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => ∫ q, |‖fs n q‖^2 - ‖f q‖^2| ∂μ) atTop (𝓝 0) := by
  let d := fun n q => ‖fs n q‖^2 - ‖f q‖^2
  have h₂ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fs f).mp h
  have h₁ : Tendsto (fun n => eLpNorm (d n) 1 μ) atTop (𝓝 0) :=
    norm_sq_l1_limit (fun n => Lp.memLp (fs n)) (Lp.memLp f) h₂
  have hr : Tendsto (fun n => (eLpNorm (d n) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  have hd : Integrable (d n) μ :=
    (norm_sq_integrable (Lp.memLp (fs n))).sub (norm_sq_integrable (Lp.memLp f))
  change (eLpNorm (d n) 1 μ).toReal = ∫ q, |d n q| ∂μ
  rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

private theorem half_square_read {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P} {f : Lp V 2 μ} {g : P → V}
    (h : (fun q => f q) =ᵐ[μ] g) (D : Set P) :
    (∫ q in D, ‖g q‖^2 / (2 : ℝ) ∂μ) = (∫ q in D, ‖f q‖^2 ∂μ) / 2 := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with q hq
  exact (congrArg (fun v : V => ‖v‖^2 / (2 : ℝ)) hq).symm

theorem the_actual_continuous_reads_converge_in_energy_and_on_every_fixed_signed_cut :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (x : S.Configuration) (xj : ℕ → S.Configuration) (H : ASDClosedGraph.TwoForm S.bundle)
      (F : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto xj atTop (𝓝 x) → sameNativeWeakCurvature S x H →
      (∀ n, sameNativeWeakCurvature S (xj n) (F n)) →
    let A := fun (F : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
    let κ := fun F => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F
    Integrable (A H) S.measure ∧ (∀ n, Integrable (A (F n)) S.measure) ∧
    Tendsto (fun n => ∫ q, |A (F n) q - A H q| ∂S.measure) atTop (𝓝 0) ∧
    ∀ D : Set (NativeP S),
      Tendsto (fun n => 4 * Real.pi^2 * (∫ q in D, κ (F n) q ∂S.measure)) atTop
        (𝓝 (4 * Real.pi^2 * (∫ q in D, κ H q ∂S.measure))) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames x xj H F hx hH hF A κ
  obtain ⟨raw, proj, hraw, hproj, _, hBoth⟩ :=
    actual_continuous_reads S hν hG hN hFlat hFrames
  have hr : Tendsto (fun n => raw (xj n)) atTop (𝓝 (raw x)) := (hraw.tendsto x).comp hx
  have hp : Tendsto (fun n => proj (xj n)) atTop (𝓝 (proj x)) := (hproj.tendsto x).comp hx
  have regions := the_same_original_weak_curvature_has_its_signed_energy_on_every_region
    S hν hG hN hFlat hFrames
  refine ⟨(regions x H hH).1, fun n => (regions (xj n) (F n) (hF n)).1, ?_, ?_⟩
  · have hl := (absolute_square_limit hr).div_const 2
    rw [zero_div] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [(hBoth (xj n) (F n) (hF n)).1, (hBoth x H hH).1] with q hq hq'
    change raw (xj n) q = readOriginalFullCurvature S (F n) q at hq
    change raw x q = readOriginalFullCurvature S H q at hq'
    unfold A
    rw [hq, hq', ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · intro D
    let J := fun y => (∫ q in D, ‖raw y q‖^2 ∂S.measure) / 2 -
      2 * ((∫ q in D, ‖proj y q‖^2 ∂S.measure) / 2)
    have hJ (y : S.Configuration) (G : ASDClosedGraph.TwoForm S.bundle)
        (hy : sameNativeWeakCurvature S y G) :
        4 * Real.pi^2 * (∫ q in D, κ G q ∂S.measure) = J y := by
      obtain ⟨hf, hg⟩ := hBoth y G hy
      obtain ⟨_, _, _, _, _, hreg⟩ := regions y G hy
      unfold J
      rw [← half_square_read hf D, ← half_square_read hg D]
      exact eq_sub_iff_add_eq.mpr (hreg D).1.symm
    have ht : Tendsto (fun n => J (xj n)) atTop (𝓝 (J x)) :=
      ((restricted_square_limit hr D).div_const 2).sub
        (((restricted_square_limit hp D).div_const 2).const_mul 2)
    rw [hJ x H hH]
    exact ht.congr' (Eventually.of_forall fun n => (hJ (xj n) (F n) (hF n)).symm)

end KnotHolonomy.ProofExecution20261113.OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts
