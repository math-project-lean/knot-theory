import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LiteralBoundaryDeckAndKnot
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open Filter SourceCapFilledCompact SourceActualCapNormalCharts SourceCapFilledHausdorff
open scoped Topology
theorem actual_branch_fibre_singleton (p : CapSurface x) (e : CapFilledCarrier x d n)
    (he : capBranchedProjection x d n e=capAxisPointInBall x d p) : e=capBranchInclusion x d n p := by
  have hd : (capBranchedProjection x d n e).val∈sourceCapDivisor x d := by
    rw [he]; exact ⟨p,rfl⟩
  obtain ⟨q,rfl⟩ := (capBranchedProjection_divisor_iff x d n e).mp hd
  apply congrArg (capBranchInclusion x d n)
  have h : (sourceCap x d).map q=(sourceCap x d).map p := congrArg Subtype.val he
  exact (sourceCap x d).map.isEmbedding.injective h
theorem actual_filled_axis_from_projection {I : Type*} {l : Filter I} (hn : 0<n) (p : CapSurface x) (f : I→CapFilledCarrier x d n)
    (h : Tendsto (fun i=>capBranchedProjection x d n (f i)) l (nhds (capAxisPointInBall x d p))) :
    Tendsto f l (nhds (capBranchInclusion x d n p)) := by
  letI := capFilled_compactSpace x d n hn
  apply Filter.tendsto_def.mpr; intro W hW
  obtain ⟨U,sub,hu,hU⟩ := mem_nhds_iff.mp hW
  let π := capBranchedProjection x d n
  have closed : IsClosed (π '' Uᶜ) := (hu.isClosed_compl.isCompact.image (capBranchedProjection_continuous x d n)).isClosed
  have exc : capAxisPointInBall x d p∉π '' Uᶜ := by
    rintro ⟨e,he,eq⟩; exact he ((actual_branch_fibre_singleton x d n p e eq).symm ▸ hU)
  filter_upwards [h (closed.isOpen_compl.mem_nhds exc)] with i hi
  apply sub; by_contra nU; exact hi ⟨f i,nU,rfl⟩
#print axioms actual_filled_axis_from_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
