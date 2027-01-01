import KnotHolonomy.ContractRevision20261109.SourceActualCapComplementLocalTopology
import KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SphereMVOriginalPositiveCoordinate
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CompactTracePositivePrism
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
private abbrev inc := sourceCapSlitInclusion x d
private abbrev S := SourceCapSlit x d
private abbrev cov := capCyclicCoverProjection_isCovering x d n
private theorem slitOpenEmb : IsOpenEmbedding (inc x d) := by
  refine ⟨?_,sourceCapSlitInclusion_range_open x d⟩
  apply IsEmbedding.of_comp (inc x d).continuous
    (show Continuous (fun z : SourceCapComplement x d => (z.val : E4)) from continuous_subtype_val.comp continuous_subtype_val)
  exact IsEmbedding.subtypeVal
local instance : SimplyConnectedSpace (S x d) := by
  letI : ContractibleSpace (S x d) := (sourceCapSlitHomotopyEquivPoint.{0} x d).contractibleSpace
  infer_instance
local instance : LocallyPathConnectedSpace (S x d) := by
  letI := SourceActualCapComplementLocalTopology.sourceCapComplement_locallyPathConnected x d
  exact (slitOpenEmb x d).locallyPathConnectedSpace
private abbrev base := sourceCapSlitOrigin x d
private abbrev proj := capCyclicCoverProjection x d n
private abbrev E := CurrentRadialOriginFiber x d n
def wholeSlitSheet (e : E x d n) : C(S x d,CapCyclicComplementCover x d n) :=
  ((cov x d n).existsUnique_continuousMap_lifts (inc x d) (base x d) e.val e.property).choose
theorem wholeSlitSheet_base (e : E x d n) : wholeSlitSheet x d n e (base x d) = e.val :=
  ((cov x d n).existsUnique_continuousMap_lifts (inc x d) (base x d) e.val e.property).choose_spec.1.1
theorem wholeSlitSheet_projects (e : E x d n) : proj x d n ∘ wholeSlitSheet x d n e = inc x d :=
  ((cov x d n).existsUnique_continuousMap_lifts (inc x d) (base x d) e.val e.property).choose_spec.1.2
theorem wholeSlitSheet_openEmbedding (e : E x d n) : IsOpenEmbedding (wholeSlitSheet x d n e) :=
  (cov x d n).isLocalHomeomorph.isOpenEmbedding_of_comp
    ((wholeSlitSheet_projects x d n e).symm ▸ slitOpenEmb x d) (wholeSlitSheet x d n e).continuous
theorem wholeSlitSheet_bijectiveAt (s : S x d) :
    Function.Bijective (fun e : E x d n => (⟨wholeSlitSheet x d n e s,congrFun (wholeSlitSheet_projects x d n e) s⟩ :
      {b : CapCyclicComplementCover x d n // proj x d n b = inc x d s})) := by
  constructor
  · intro a b hab
    have he := congrArg Subtype.val hab
    let H := (cov x d n).existsUnique_continuousMap_lifts (inc x d) s (wholeSlitSheet x d n a s)
      (congrFun (wholeSlitSheet_projects x d n a) s)
    have eq := (H.choose_spec.2 _ ⟨rfl,wholeSlitSheet_projects x d n a⟩).trans
      (H.choose_spec.2 _ ⟨he.symm,wholeSlitSheet_projects x d n b⟩).symm
    apply Subtype.ext
    simpa only [wholeSlitSheet_base] using congrArg (fun f : C(S x d,CapCyclicComplementCover x d n) => f (base x d)) eq
  · intro b
    let H := (cov x d n).existsUnique_continuousMap_lifts (inc x d) s b.val b.property
    let e : E x d n := ⟨H.choose (base x d),congrFun H.choose_spec.1.2 _⟩
    let H0 := (cov x d n).existsUnique_continuousMap_lifts (inc x d) (base x d) e.val e.property
    have eq : H.choose = wholeSlitSheet x d n e := H0.choose_spec.2 _ ⟨rfl,H.choose_spec.1.2⟩
    refine ⟨e,Subtype.ext ?_⟩
    change wholeSlitSheet x d n e s = b.val
    rw [←eq]; exact H.choose_spec.1.1
#print axioms wholeSlitSheet_bijectiveAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
