import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeKappaValueIsConstantOnTheSameConfigurationSpace
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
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
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open KnotHolonomy.ProofExecution20261113.OriginalEveryNativeKappaValueIsConstantOnTheSameConfigurationSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChargeServesAllContinuousPhysicalEnergyReads

universe u

theorem the_same_actual_charge_serves_every_continuous_physical_energy_read :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∃ raw proj : S.Configuration → PhysicalBodyRead S, Continuous raw ∧ Continuous proj ∧
      (∀ x, ∃ T, sameNativeWeakCurvature S x T) ∧
      (∀ x T, sameNativeWeakCurvature S x T →
        ((fun q => raw x q) =ᵐ[S.measure] readOriginalFullCurvature S T) ∧
        ((fun q => proj x q) =ᵐ[S.measure] readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric T))) ∧
      ∃ κ : ℝ,
      ∀ x : S.Configuration, nativeKappa S x κ ∧
        (∀ v, nativeKappa S x v → v = κ) ∧
        ‖raw x‖^2 / 2 = 4 * Real.pi^2 * κ + 2 * (‖proj x‖^2 / 2) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM hN hFlat hFrames
  obtain ⟨raw, proj, hraw, hproj, hex, hBoth⟩ :=
    actual_continuous_reads S hν hG hN hFlat hFrames
  refine ⟨raw, proj, hraw, hproj, hex, hBoth, ?_⟩
  have charge (x : S.Configuration) :
      ∃ v : ℝ, nativeKappa S x v ∧ (∀ w, nativeKappa S x w → w = v) ∧
        ‖raw x‖^2 / 2 = 4 * Real.pi^2 * v + 2 * (‖proj x‖^2 / 2) := by
    obtain ⟨T, hT⟩ := hex x
    obtain ⟨hf, hp⟩ := hBoth x T hT
    exact native_charge_read S hν hG x T hT (raw x) (proj x) hf hp
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let μ := S.measure
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint p k
  let z : X 1 (S.order-1) := 0
  let x₀ : S.Configuration := ⟨z.val, by
    have hz : z.val ∈ (X 1 (S.order-1) : Set _) := z.property
    rw [hX 1 (S.order-1)] at hz
    exact hz⟩
  obtain ⟨κ, hκ, _, _⟩ := charge x₀
  refine ⟨κ, ?_⟩
  obtain ⟨Fref, href, _, _, _, _, hFin, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hG hN hFlat hFrames
  intro x
  obtain ⟨v, hv, hu, he⟩ := charge x
  have hEq : v = κ :=
    the_actual_native_kappa_values_on_the_same_configuration_space_are_equal
      S hν hG x x₀ Fref (fun a => (hM.1 a).2.2.2) href hFin v κ hv hκ
  subst v
  exact ⟨hv, hu, he⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneChargeServesAllContinuousPhysicalEnergyReads
