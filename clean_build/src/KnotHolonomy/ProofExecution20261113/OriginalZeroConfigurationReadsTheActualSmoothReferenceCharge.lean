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
open private pointwise_original_signed_split from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge

universe u

open private weak_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
open private norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa

private theorem zero_physical_realization {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) (hx : x.val = 0) :
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k phi x 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  unfold ASDDomains.PhysicalRealization
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (0 : ASDAdjoint.CovariantTensor S.bundle p) q) =ᵐ[S.measure]
    fun q => phi q • x.val 0 q
  let z : Lp
    (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0)
    2 S.measure := x.val (0 : Fin (k+1))
  have hz : z = 0 := by change x.val (0 : Fin (k+1)) = 0; rw [hx]; rfl
  have hzAE : (fun q => z q) =ᵐ[S.measure] fun _ => 0 := by
    rw [hz]
    exact Lp.coeFn_zero _ 2 S.measure
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (0 : ASDAdjoint.CovariantTensor S.bundle p) q) =ᵐ[S.measure]
      fun q => phi q • z q
  filter_upwards [hzAE] with q hq
  rw [hq, smul_zero]
  ext i
  simp only [CovariantWeakSobolev.weightedTensor, Pi.zero_apply,
    zero_apply]
  simp

theorem the_original_zero_configuration_reads_the_actual_smooth_reference_charge :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ∃ x₀ : S.Configuration, x₀.val = 0 ∧
      (∀ Fref : ASDClosedGraph.TwoForm S.bundle,
        ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
        sameNativeWeakCurvature S x₀ Fref) ∧
      nativeKappa S x₀ (ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  intro hν hGeom hNormal hFlat hFrames
  obtain ⟨Fref, href, _, _, _, _, hFin, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hFrames
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint p k
  let x₀ : S.Configuration := ⟨0, by
    have hx := (X 1 (S.order-1)).zero_mem
    change (0 : ASDDomains.JetSpace μ 1 (S.order-1)) ∈ (X 1 (S.order-1) : Set _) at hx
    rw [hX] at hx
    exact hx⟩
  have hzero (T : ASDClosedGraph.TwoForm E)
      (hT : ASDClosedGraph.CurvatureRepresents E S.reference.val.val T) :
      sameNativeWeakCurvature S x₀ T := by
    refine ⟨0, 0, T, zero_physical_realization S 1 (S.order-1) (fun _ => 1) x₀ rfl,
      weak_zero g S.nativeAdjoint.val ASDDomains.coefficientBasis 1, hT, ?_⟩
    apply Eventually.of_forall
    intro q v w s
    simp only [Pi.zero_apply, zero_apply, sub_self]
    let y := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (T q ![v,w]) s
    change y = y + 0 + 0 - 0
    rw [add_zero, add_zero, sub_zero]
  obtain ⟨raw, proj, _, _, _, hreads⟩ :=
    actual_continuous_reads S hν hGeom hNormal hFlat hFrames
  have hRepr := hzero Fref href
  obtain ⟨hf, hp⟩ := hreads x₀ Fref hRepr
  let F := Fref
  let f := raw x₀
  let p := proj x₀
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  have hF := MemLp.ae_eq hf (Lp.memLp f)
  have hPlus := MemLp.ae_eq hp (Lp.memLp p)
  have hPoint (T : ASDClosedGraph.TwoForm S.bundle) (q : P) :
      κDensity T q = (‖read T q‖^2 - 2 * ‖read (plus T) q‖^2) / (8 * Real.pi^2) := by
    exact pointwise_original_signed_split S hν hGeom T q
  have hIntF := norm_sq_integrable hF
  have hIntP := norm_sq_integrable hPlus
  have hIntκ : Integrable (κDensity F) μ := by
    have h := (hIntF.sub (hIntP.const_mul (2 : ℝ))).const_mul (8 * Real.pi ^ 2)⁻¹
    apply h.congr
    filter_upwards with q
    change (8 * Real.pi ^ 2)⁻¹ * (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) = κDensity F q
    simpa only [div_eq_inv_mul] using (hPoint F q).symm
  obtain ⟨hdensity, hrelation⟩ :=
    (OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
      S hν hGeom).2.1 x₀ S.reference Fref hRepr href
  have hint : ASDConfiguration.KappaIntegrable E g μ S.reference :=
    hIntκ.congr (Eventually.of_forall hdensity)
  exact ⟨hint, x₀, rfl, hzero, hrelation hint⟩

end KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge
