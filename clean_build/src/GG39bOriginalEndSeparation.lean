import GG39bOriginalTailPrefactors

/-! The actual two original ends are disjoint: the existing attachment
retraction takes them to the unchanged disjoint original collars. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalTails
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

theorem original_ends_disjoint : Disjoint (actualEndOpen S.completion false : Set (Completion.Ambient d.disk))
    (actualEndOpen S.completion true) := by
  apply Set.disjoint_left.mpr
  rintro a ⟨p,hp⟩ ⟨q,hq⟩
  have he := hp.trans hq.symm
  have hr := congrArg (originalAttachRetraction (Completion.AmbientBoundary d.disk)) he
  change globalInnerCollar d.disk (p.1,globalCollarTimeZero d.disk)=
    globalOuterCollar d.disk (q.1,globalCollarTimeZero d.disk) at hr
  exact Set.disjoint_left.mp (global_collar_ranges_disjoint d.disk)
    ⟨(q.1,globalCollarTimeZero d.disk),rfl⟩ ⟨(p.1,globalCollarTimeZero d.disk),hr⟩

theorem opposite_end_disjoint (side : Bool) :
    Disjoint (coordinates x d n S side).source (actualEndOpen S.completion (!side)) := by
  rw [coordinates_source]
  cases side with
  | false => exact original_ends_disjoint x d n S
  | true => exact (original_ends_disjoint x d n S).symm

theorem originalEnds_eq (side : Bool) : GG39bOriginalCore.originalEnds x d n S=
    (coordinates x d n S side).source∪(actualEndOpen S.completion (!side)) := by
  rw [coordinates_source]
  ext a
  simp only [GG39bOriginalCore.originalEnds,mem_iUnion,mem_union]
  cases side <;> simp only [Bool.not_false,Bool.not_true,Bool.exists_bool] <;> tauto

#print axioms original_ends_disjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalTails
