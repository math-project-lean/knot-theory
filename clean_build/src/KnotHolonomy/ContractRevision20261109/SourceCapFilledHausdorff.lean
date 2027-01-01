import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology

/-!
The SAME actual filled carrier is Hausdorff.  Equal projected points off
the branch are separated by the original covering and its open inclusion;
a point over the actual divisor is the unique original cap point.  Points
with distinct projections are separated by the literal four-ball.
No compactness, properness or analytic cap-domain conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledHausdorff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capBranchedProjection_isSeparatedMap (n : ℕ) :
    IsSeparatedMap (capBranchedProjection x d n) := by
  intro a b hproj hne
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hp : capCyclicCoverProjection x d n a=capCyclicCoverProjection x d n b :=
        Subtype.ext hproj
      have hab : a≠b := fun h => hne (congrArg (capCoverInclusion x d n) h)
      obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ :=
        (capCyclicCoverProjection_isCovering x d n).isSeparatedMap a b hp hab
      refine ⟨capCoverInclusion x d n '' U,capCoverInclusion x d n '' V,
        (capCoverInclusion_isOpenMap x d n) U hU,(capCoverInclusion_isOpenMap x d n) V hV,
        ⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
      apply Set.disjoint_left.mpr
      rintro z ⟨u,hu,huvalue⟩ ⟨v,hv,hvvalue⟩
      have he : u=v := capCoverInclusion_injective x d n (huvalue.trans hvvalue.symm)
      exact (Set.disjoint_left.mp hUV) hu (he.symm ▸ hv)
    | inr b =>
      have he := congrArg (fun q : ClosedBall4 => q.val) hproj
      change ((capCyclicCoverProjection x d n a).val : E4)=(sourceCap x d).map b at he
      exact False.elim ((capCyclicCoverProjection x d n a).property ⟨b,he.symm⟩)
  | inr a =>
    cases b with
    | inl b =>
      have he := congrArg (fun q : ClosedBall4 => q.val) hproj
      change (sourceCap x d).map a=((capCyclicCoverProjection x d n b).val : E4) at he
      exact False.elim ((capCyclicCoverProjection x d n b).property ⟨a,he⟩)
    | inr b =>
      have he := congrArg (fun q : ClosedBall4 => q.val) hproj
      have hab := (sourceCap x d).map.isEmbedding.injective he
      exact False.elim (hne (congrArg (capBranchInclusion x d n) hab))

theorem capFilled_t2Space (n : ℕ) : T2Space (CapFilledCarrier x d n) := by
  constructor
  intro a b hab
  by_cases hp : capBranchedProjection x d n a=capBranchedProjection x d n b
  · exact capBranchedProjection_isSeparatedMap x d n a b hp hab
  · obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ := t2_separation hp
    exact ⟨capBranchedProjection x d n ⁻¹' U,capBranchedProjection x d n ⁻¹' V,
      hU.preimage (capBranchedProjection_continuous x d n),
      hV.preimage (capBranchedProjection_continuous x d n),ha,hb,
      hUV.preimage (capBranchedProjection x d n)⟩

#print axioms capBranchedProjection_isSeparatedMap
#print axioms capFilled_t2Space
end KnotHolonomy.ContractRevision20261109.SourceCapFilledHausdorff
