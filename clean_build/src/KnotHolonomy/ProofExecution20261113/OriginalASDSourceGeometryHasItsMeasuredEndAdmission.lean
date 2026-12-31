import KnotHolonomy.ProofExecution20261113.OriginalASDEndSelectionPreservesItsEndpointValues
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
  KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSourceGeometryHasItsMeasuredEndAdmission

universe u

set_option linter.style.haveILetI false in
/-- Choose Borel end coordinates on the original bundle. The selected raw has its
admission, gauge comparison and open quotient map, and the unweighted extension
and weak PDE are on the original raw's literal adjoint data. -/
theorem the_same_source_geometry_has_admission_after_borel_end_selection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  0 < ν → S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
  EndpointIndexContracts.AbelianBoundary S →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := P);
  let FiberMap := ad →L[ℝ] ad;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
    (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
    OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable R ∧
      R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
      IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
      ASDClosedGraph.WellPosedExtensionGoal S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) ∧
      ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hν hGeom hNormal hAbelian
    FrameZ FrameTan FiberMap TangentMap hFrames
  obtain ⟨H, D, _choose, _hAtlas, _hTrivialization, _hFrame, _hGeomIff,
      _hSection, _hTensor, _hNative, hEndFrames⟩ :=
    OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection.the_same_original_end_bundle_admits_borel_preferred_coordinates_and_preserves_its_smooth_native_connection S
  let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
  have hEnd : OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable R :=
    fun a => (hEndFrames a).1
  have hPreserves :=
    OriginalASDEndSelectionPreservesItsEndpointValues.the_same_original_endpoint_values_survive_an_end_only_selection
      S H D S.delta S.weight
  have hGeomR : R.GeometryConditions := hPreserves.1.mpr hGeom
  have hNormalR : ASDNormalConventions.PositiveNormalConvention R := hPreserves.2.1.mpr hNormal
  have hFlat : R.BoundaryIsFlat := fun side => (hAbelian side).1
  obtain ⟨hAdmission, hGauge, hQuotient⟩ :=
    OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers.the_same_original_measured_raw_admits_its_domain_gauge_and_quotient
      R hν hGeomR hNormalR hFlat hFrames hEnd
  exact ⟨H, D, hEnd, hAdmission, hGauge, hQuotient,
    hAdmission.unperturbed.extension, hAdmission.unperturbed.weakPDE⟩

#print axioms the_same_source_geometry_has_admission_after_borel_end_selection

end KnotHolonomy.ProofExecution20261113.OriginalASDSourceGeometryHasItsMeasuredEndAdmission
