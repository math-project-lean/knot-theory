import OutgoingWindow036
import RetainedCone036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2640000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open Set Filter Topology MeasureTheory

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open SourceCapHalfspaceModel
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

open private planeFirst_apply from AxialDet036

private theorem cap_model_split (u v : Axis2) : nativeCapModelCoordinates (u,v) = join2 u v := by
  let e : Plane ≃L[ℝ] (Axis2 × Axis2) := nativeCapModelCoordinates.symm
  change e.symm (u,v) = join2 u v
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change u i = join2 u v (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 2))
    exact (join2_left u v i).symm
  · apply PiLp.ext
    intro i
    change v i = join2 u v (finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 2))
    exact (join2_right u v i).symm

private theorem cap_join_read (u v : Axis2) : planeFirst (join2 u v) = u ∧ planeLast (join2 u v) = v := by
  constructor
  · apply PiLp.ext
    intro i
    change planeFirst (join2 u v) i = u i
    rw [planeFirst_apply, join2_left]
  · apply PiLp.ext
    intro i
    change planeLast (join2 u v) i = v i
    rw [planeLast_apply, join2_right]

private theorem cap_cone_join (n : ℕ) (u v : Axis2) :
    coneModel n (join2 u v) = join2 u (coverMap n v) := by
  rw [coneModel, (cap_join_read u v).1, (cap_join_read u v).2]
  have h := lastFirst_sum (join2 u (coverMap n v))
  rwa [(cap_join_read u (coverMap n v)).1, (cap_join_read u (coverMap n v)).2] at h

private theorem cap_embedding_join (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : CapSurface x) (a : CapFullChartDomain x d p) :
    (capFullModelEmbedding x d p a).val = join2 (capContractibleModelMap x d p a.1).val a.2.val :=
  cap_model_split _ _

theorem cap_cone_coordinates (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (p : CapSurface x) (a : CapFullChartDomain x d p) :
    coneModel n (capFullModelEmbedding x d p a).val =
      (capFullModelEmbedding x d p (capFullLocalProductCover x d n p a)).val := by
  simp only [cap_embedding_join, cap_cone_join] <;> rfl

theorem cap_cone_pair (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (p : CapSurface x) (q : ↥(actual962FullPiece x d n))
    (hq : (q : CapFilledCarrier x d n) = Sum.inr p) (v : Plane)
    (hv : v ∈ (actual962Chart x d n hn q).source)
    (hv' : coneModel n v ∈ (actual962Chart x d n hn q).source) :
    ∃ a : CapFullChartDomain x d p,
      (actual962Chart x d n hn q) (coneModel n v) = capFullChartMap x d n p a ∧
        capBranchedProjection x d n ((actual962Chart x d n hn q) v) = capLocalNativeTube x d p a := by
  obtain ⟨a,ha,hvA⟩ := outgoing_read x d n hn p q hq v hv
  obtain ⟨c,hc,hvC⟩ := outgoing_read x d n hn p q hq (coneModel n v) hv'
  let a' := capFullLocalProductCover x d n p a
  have hCoordinate : (capFullModelEmbedding x d p c).val = (capFullModelEmbedding x d p a').val :=
    hvC.symm.trans ((congrArg (coneModel n) hvA).trans (cap_cone_coordinates x d n p a))
  have hEq : c = a' := (capFullModelEmbedding_isOpenEmbedding x d p).injective
    (Subtype.ext hCoordinate)
  refine ⟨a', hc.trans (congrArg (capFullChartMap x d n p) hEq), ?_⟩
  exact (congrArg (capBranchedProjection x d n) ha).trans (capBranchedProjection_chart x d n p a)

#print axioms cap_cone_coordinates
#print axioms cap_cone_pair

end Knot036.Chart
