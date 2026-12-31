import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeAndEndTranslationPreserveTheEntirePhysicalCurvatureOnTheMovingSlab
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 260000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy (PhysicalBodyRead)
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalTheActualGaugeAndEndTranslationPreserveTheEntirePhysicalCurvatureOnTheMovingSlab

namespace KnotHolonomy.ProofExecution20261113.OriginalSameRegaugedEscapeHasItsActualSmallEnergyAndSelfDualBound

universe u

private theorem paired_reads_through_one_configuration
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {raw proj d dPlus tr trPlus : X → E}
    (hD : raw =ᵐ[μ] d ∧ proj =ᵐ[μ] dPlus)
    (hTr : raw =ᵐ[μ] tr ∧ proj =ᵐ[μ] trPlus) :
    ∀ᵐ q ∂μ, d q = tr q ∧ dPlus q = trPlus q := by
  filter_upwards [hD.1.symm.trans hTr.1, hD.2.symm.trans hTr.2] with q h hPlus
  exact ⟨h,hPlus⟩

private theorem paired_norms_through_the_actual_transport
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {d dPlus tr trPlus source sourcePlus : X → E}
    (hRead : ∀ᵐ q ∂μ, d q = tr q ∧ dPlus q = trPlus q)
    (hNorm : ∀ᵐ q ∂μ, ‖tr q‖ = ‖source q‖ ∧ ‖trPlus q‖ = ‖sourcePlus q‖) :
    ∀ᵐ q ∂μ, ‖d q‖ = ‖source q‖ ∧ ‖dPlus q‖ = ‖sourcePlus q‖ := by
  filter_upwards [hRead,hNorm] with q h hAbs
  exact ⟨(congrArg norm h.1).trans hAbs.1,(congrArg norm h.2).trans hAbs.2⟩

private theorem same_l2_norm_from_actual_pointwise_norms
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (a b : Lp E 2 μ) (h : ∀ᵐ q ∂μ, ‖a q‖ = ‖b q‖) : ‖a‖ = ‖b‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable a) (Lp.aestronglyMeasurable b) h]

theorem the_same_regauged_escape_has_its_actual_small_energy_and_uniform_self_dual_bound :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
    ∀ (y : ℕ → S.Configuration) (H : ℕ → TF) (f : ℕ → PhysicalBodyRead S) (C₀ : ℝ),
      (∀ j, sameNativeWeakCurvature S (y j) (H j) ∧
        ((fun q => f j q) =ᵐ[μ] readOriginalFullCurvature S (H j)) ∧
        (ν : ℝ) * (‖f j‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (j : ℕ) (R : TF), sameNativeWeakCurvature S (y j) R →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus R) q‖ ≤ C₀) →
    ∃ raw proj : S.Configuration → PhysicalBodyRead S, Continuous raw ∧ Continuous proj ∧
      (∀ x R, sameNativeWeakCurvature S x R →
        ((fun q => raw x q) =ᵐ[μ] readOriginalFullCurvature S R) ∧
        ((fun q => proj x q) =ᵐ[μ] readOriginalFullCurvature S (plus R))) ∧
      ∀ (g : ℕ → ℕ), StrictMono g →
        ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)) (z n)) →
        ∀ n,
          (ν : ℝ) * (‖raw (z n)‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2) ∧
          ∃ T : TF, sameNativeWeakCurvature S (z n) T ∧
            (∀ᵐ q ∂μ, ‖readOriginalFullCurvature S T q‖ = ‖f (g n) q‖ ∧
              ‖readOriginalFullCurvature S (plus T) q‖ =
                ‖readOriginalFullCurvature S (plus (H (g n))) q‖) ∧
            ∀ D : TF, sameNativeWeakCurvature S (z n) D →
              (∀ᵐ q ∂μ, readOriginalFullCurvature S D q = readOriginalFullCurvature S T q ∧
                readOriginalFullCurvature S (plus D) q = readOriginalFullCurvature S (plus T) q) ∧
              (∀ᵐ q ∂μ, ‖readOriginalFullCurvature S D q‖ = ‖f (g n) q‖ ∧
                ‖readOriginalFullCurvature S (plus D) q‖ =
                  ‖readOriginalFullCurvature S (plus (H (g n))) q‖) ∧
              ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus D) q‖ ≤ C₀ := by
  classical
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro μ TF plus hν hG hNormal hFlat hFrames y H f C₀ hSource hPlus
  obtain ⟨raw,proj,hraw,hproj,_,hRead⟩ :=
    actual_continuous_reads S hν hG hNormal hFlat hFrames
  refine ⟨raw,proj,hraw,hproj,hRead,?_⟩
  intro g _ z hEq n
  obtain ⟨T,hT,hGauge,_⟩ :=
    the_true_weak_curvature_after_acting_and_returning_to_the_thick_strip_has_the_exact_original_local_energy
      S hG (y (g n)) (z n) (H (g n)) (f (g n)) (hEq n)
      (hSource (g n)).1 (hSource (g n)).2.1
  have hTR := hRead (z n) T hT
  have hRawEq : ∀ᵐ q ∂μ, ‖raw (z n) q‖ = ‖f (g n) q‖ := by
    filter_upwards [hTR.1,hGauge] with q h hAbs
    exact (congrArg norm h).trans hAbs.1
  have hL2 := same_l2_norm_from_actual_pointwise_norms (raw (z n)) (f (g n)) hRawEq
  refine ⟨?_,T,hT,hGauge,?_⟩
  · rw [hL2]
    exact (hSource (g n)).2.2
  · intro D hD
    have hReads := paired_reads_through_one_configuration (hRead (z n) D hD) hTR
    have hNorms := paired_norms_through_the_actual_transport hReads hGauge
    refine ⟨hReads,hNorms,?_⟩
    filter_upwards [hNorms, hPlus (g n) (H (g n)) (hSource (g n)).1] with q h hBound
    exact h.2.le.trans hBound

end KnotHolonomy.ProofExecution20261113.OriginalSameRegaugedEscapeHasItsActualSmallEnergyAndSelfDualBound
