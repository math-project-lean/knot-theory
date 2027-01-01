import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30ActualPhysicalSlitOpen
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
private abbrev U := slitUpstairs x d n
private abbrev E := CurrentRadialOriginFiber x d n
private abbrev proj := capCyclicCoverProjection x d n
private abbrev inc := sourceCapSlitInclusion x d
private theorem slitEmbedding : IsEmbedding (inc x d) := by
  apply IsEmbedding.of_comp (inc x d).continuous
    (show Continuous (fun z : SourceCapComplement x d => (z.val : E4)) from
      continuous_subtype_val.comp continuous_subtype_val)
  exact IsEmbedding.subtypeVal
private def basepointOfSlit : C(U x d n,SourceCapSlit x d) :=
  (⟨(slitEmbedding x d).toHomeomorph.symm,(slitEmbedding x d).toHomeomorph.symm.continuous⟩ : C(range (inc x d),SourceCapSlit x d)).comp
    ⟨fun e => ⟨proj x d n e.val,e.property⟩,
      ((capCyclicCoverProjection_continuous x d n).comp continuous_subtype_val).subtype_mk _⟩
private theorem basepointOfSlit_spec (e : U x d n) : inc x d (basepointOfSlit x d n e) = proj x d n e.val :=
  congrArg Subtype.val ((slitEmbedding x d).toHomeomorph.apply_symm_apply ⟨_,e.property⟩)
private def slitTrack : C(unitInterval × U x d n,SourceCapComplement x d) :=
  (inc x d).comp ((sourceCapSlitContraction x d).toContinuousMap.comp
    ((ContinuousMap.id unitInterval).prodMap (basepointOfSlit x d n)))
private theorem slitTrackZero (e : U x d n) : slitTrack x d n (0,e) = proj x d n e.val := by
  change inc x d ((sourceCapSlitContraction x d) (0,basepointOfSlit x d n e)) = _
  rw [ContinuousMap.Homotopy.apply_zero];exact basepointOfSlit_spec x d n e
private abbrev liftTrack := (capCyclicCoverProjection_isCovering x d n).liftHomotopy
  (slitTrack x d n) (⟨Subtype.val,continuous_subtype_val⟩ : C(U x d n,CapCyclicComplementCover x d n)) (slitTrackZero x d n)
private theorem liftSpec (z : unitInterval × U x d n) :
    proj x d n (liftTrack x d n z) = slitTrack x d n z :=
  congrFun ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_lifts _ _ (slitTrackZero x d n)) z
private theorem liftMem (z : unitInterval × U x d n) : liftTrack x d n z ∈ slitUpstairs x d n := by
  change proj x d n (liftTrack x d n z) ∈ range (inc x d)
  rw [liftSpec x d n z]
  exact ⟨_,rfl⟩
private theorem liftEnd (e : U x d n) :
    proj x d n (liftTrack x d n (1,e)) = inc x d (sourceCapSlitOrigin x d) := by
  refine (liftSpec x d n (1,e)).trans ?_
  change inc x d ((sourceCapSlitContraction x d) (1,basepointOfSlit x d n e))=_
  exact congrArg (inc x d) ((sourceCapSlitContraction x d).apply_one _)
def slitTrackLiftInSlit : C(unitInterval × U x d n,U x d n) :=
  ⟨fun z => ⟨liftTrack x d n z,liftMem x d n z⟩,(liftTrack x d n).continuous.subtype_mk _⟩
def slitRetractToActualFiber : C(U x d n,E x d n) :=
  ⟨fun e => ⟨liftTrack x d n (1,e),liftEnd x d n e⟩,
    ((liftTrack x d n).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
def actualFiberInWholeSlit : C(E x d n,U x d n) :=
  ⟨fun e => ⟨e.val,⟨sourceCapSlitOrigin x d,e.property.symm⟩⟩,continuous_subtype_val.subtype_mk _⟩
def trueSlitRetractionHomotopy : (ContinuousMap.id (U x d n)).Homotopy
    ((actualFiberInWholeSlit x d n).comp (slitRetractToActualFiber x d n)) where
  toContinuousMap := slitTrackLiftInSlit x d n
  map_zero_left e := Subtype.ext ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_zero _ _ (slitTrackZero x d n) e)
  map_one_left _ := rfl
#print axioms trueSlitRetractionHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
