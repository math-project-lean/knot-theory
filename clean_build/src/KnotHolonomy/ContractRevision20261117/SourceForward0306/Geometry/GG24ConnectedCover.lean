import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapCyclicMonodromy
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.Family KnotComplement
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualBoundary_same_fiber_joined (n : ℕ) (a b : ActualBoundaryCover x d n)
    (hab : actualBoundaryCoverProjection x d n a=actualBoundaryCoverProjection x d n b) :
    Joined a b := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let inc := sourceCapBoundaryInclusion x d
  let ea : capCyclicCoverProjection x d n ⁻¹' {inc (actualBoundaryCoverProjection x d n a)} :=
    ⟨a.val.1,a.property⟩
  let eb : capCyclicCoverProjection x d n ⁻¹' {inc (actualBoundaryCoverProjection x d n a)} :=
    ⟨b.val.1,b.property.trans (congrArg inc hab.symm)⟩
  obtain ⟨g,hg⟩ := capCyclic_mapped_monodromy_surjective x d n inc
    (actualBoundaryCoverProjection x d n a)
    (originalBoundaryCapInteger_surjective x d _) ea eb
  obtain ⟨gamma,hgamma⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have hgg : FundamentalGroup.fromPath ⟦gamma⟧=g := congrArg FundamentalGroup.fromPath hgamma
  rw [←hgg] at hg
  let cg := gamma.map inc.continuous
  have h0 : cg.toContinuousMap 0=capCyclicCoverProjection x d n ea.val :=
    (congrArg inc gamma.source).trans ea.property.symm
  let L := hp.liftPath cg.toContinuousMap ea.val h0
  have hL0 : L 0=a.val.1 := hp.liftPath_zero cg.toContinuousMap ea.val h0
  have hL1 : L 1=b.val.1 := congrArg Subtype.val hg
  have hproj (t : unitInterval) : capCyclicCoverProjection x d n (L t)=inc (gamma t) :=
    congrFun (hp.liftPath_lifts cg.toContinuousMap ea.val h0) t
  exact ⟨{
    toFun := fun t => ⟨(L t,gamma t),hproj t⟩
    continuous_toFun := (L.continuous.prodMk gamma.continuous).subtype_mk _
    source' := Subtype.ext (Prod.ext hL0 gamma.source)
    target' := Subtype.ext (Prod.ext hL1 (gamma.target.trans hab)) }⟩

theorem actualBoundaryCover_joined (n : ℕ) (a b : ActualBoundaryCover x d n) :
    Joined a b := by
  let gamma := KnotComplementPathConnected.path d.representative
    (actualBoundaryCoverProjection x d n a) (actualBoundaryCoverProjection x d n b)
  obtain ⟨c,hc,⟨L⟩⟩ := actualBoundaryPath_endpoint x d n a _ gamma
  obtain ⟨M⟩ := actualBoundary_same_fiber_joined x d n c b hc
  exact ⟨L.trans M⟩

def actualBoundaryCover_pathConnected (n : ℕ) : PathConnectedSpace (ActualBoundaryCover x d n) where
  nonempty := ⟨actualBoundaryCoverBasepoint x d n⟩
  joined := actualBoundaryCover_joined x d n

/-- Actual paths from the ORIGINAL positive-meridian basepoint. No frame
or holonomy identity is assumed in their construction. -/
def actualBoundaryBasedPath (n : ℕ) (a : ActualBoundaryCover x d n) :
    Path (actualBoundaryCoverBasepoint x d n) a :=
  (actualBoundaryCover_joined x d n (actualBoundaryCoverBasepoint x d n) a).somePath

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryCover_pathConnected
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryBasedPath
