import HistoricalActualR013PostedCostsV3
import GG02OriginalFullProjectionFibers
import GG02OriginalProjectionQuotient
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
set_option linter.style.haveILetI false
open SourceActualCapNormalCharts
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledCompact
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem original770_branch_fibre_singleton (p : CapSurface x) (a : CapFilledCarrier x d n)
    (h : capBranchedProjection x d n a=capBranchedProjection x d n (capBranchInclusion x d n p)) :
    a=capBranchInclusion x d n p := by
  cases a with
  | inl e =>
    have hval := congrArg Subtype.val h
    change (capCyclicCoverProjection x d n e).val.val=(sourceCap x d).map p at hval
    exact False.elim ((capCyclicCoverProjection x d n e).property (hval.symm ▸ mem_range_self p))
  | inr q =>
    have hval := congrArg Subtype.val h
    have eq : q=p := (sourceCap x d).isClosedEmbedding.injective hval
    subst q
    rfl

theorem original770_branch_neighborhood (hn : 0<n) (p : CapSurface x)
    (Q : Set (CapFilledCarrier x d n)) (hQ : IsOpen Q) (hp : capBranchInclusion x d n p∈Q) :
    ∃ V : Set KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4,
      IsOpen V ∧ capBranchedProjection x d n (capBranchInclusion x d n p)∈V ∧
      capBranchedProjection x d n ⁻¹' V ⊆ Q := by
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  let f := capBranchedProjection x d n
  have hc : IsClosed (f '' Qᶜ) := (capBranchedProjection_continuous x d n).isClosedMap _ hQ.isClosed_compl
  refine ⟨(f '' Qᶜ)ᶜ,hc.isOpen_compl,?_,?_⟩
  · rintro ⟨a,ha,eq⟩
    exact ha ((original770_branch_fibre_singleton x d n p a eq) ▸ hp)
  · intro a ha
    by_contra h
    exact ha ⟨a,h,rfl⟩

theorem original770_tendsto_branch_of_projection (hn : 0<n) (p : CapSurface x)
    {ι : Type*} {l : Filter ι} (z : ι→CapFilledCarrier x d n)
    (hz : Tendsto (fun i=>capBranchedProjection x d n (z i)) l
      (𝓝 (capBranchedProjection x d n (capBranchInclusion x d n p)))) :
    Tendsto z l (𝓝 (capBranchInclusion x d n p)) := by
  apply tendsto_def.mpr
  intro Q hQ
  obtain ⟨O,hOQ,hO,hp⟩ := mem_nhds_iff.mp hQ
  obtain ⟨V,hV,hv,sub⟩ := original770_branch_neighborhood x d n hn p O hO hp
  exact Filter.mem_of_superset (hz (hV.mem_nhds hv)) (fun i hi=>hOQ (sub hi))
#print axioms original770_tendsto_branch_of_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
