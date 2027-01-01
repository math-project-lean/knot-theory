import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PositiveDeckFrame
import KnotHolonomy.ContractRevision20261109.SourceCapPositiveDeckMonodromy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open KnotHolonomy.Family KnotComplement
open GG20 GG22 GG24 GG21WithinGlobalReturn GG21ConjugationFunctor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}

theorem actualLinkOneDeckLift {b : Complement d.representative}
    (gamma : Path b b) (hl : originalBoundaryCapInteger x d b
      (FundamentalGroup.fromPath ⟦gamma⟧)=Multiplicative.ofAdd (1:ℤ)) :
    ∃ (a : ActualBoundaryCover x d n) (ha : actualBoundaryCoverProjection x d n a=b)
      (p : Path a (actualBoundaryPositiveDeck x d n a)),
      (p.map (actualBoundaryCoverProjection x d n).continuous).cast ha.symm ha.symm=gamma := by
  let inc := sourceCapBoundaryInclusion x d
  let e := capCyclicFiberEquiv x d n (inc b) 1
  let a : ActualBoundaryCover x d n := ⟨(e.val,b),e.property⟩
  let hp := capCyclicCoverProjection_isCovering x d n
  let cg := gamma.map inc.continuous
  have h0 : cg.toContinuousMap 0=capCyclicCoverProjection x d n e.val :=
    (congrArg inc gamma.source).trans e.property.symm
  let L := hp.liftPath cg.toContinuousMap e.val h0
  have hL0 : L 0=e.val := hp.liftPath_zero cg.toContinuousMap e.val h0
  have hd := capPositiveDeck_monodromy_of_linking_one x d n e
    (FundamentalGroup.map inc b (FundamentalGroup.fromPath ⟦gamma⟧)) hl
  have hL1 : L 1=(SourceActualCapPositiveDeck.capPositiveDeck x d n) e.val :=
    congrArg Subtype.val hd
  have hproj (t : unitInterval) : capCyclicCoverProjection x d n (L t)=inc (gamma t) :=
    congrFun (hp.liftPath_lifts cg.toContinuousMap e.val h0) t
  let p : Path a (actualBoundaryPositiveDeck x d n a) := {
    toFun := fun t => ⟨(L t,gamma t),hproj t⟩
    continuous_toFun := (L.continuous.prodMk gamma.continuous).subtype_mk _
    source' := by apply Subtype.ext; exact Prod.ext hL0 gamma.source
    target' := by apply Subtype.ext; exact Prod.ext hL1 gamma.target }
  exact ⟨a,rfl,p,by apply Path.ext; rfl⟩

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

include hS hPositive anchor D20 in
theorem actualDeckCoefficient_linkOne {b : Complement d.representative}
    (gamma : Path b b) (hl : originalBoundaryCapInteger x d b
      (FundamentalGroup.fromPath ⟦gamma⟧)=Multiplicative.ofAdd (1:ℤ)) :
    actualPositiveDeckModelCoefficient x d S hAb=actualBoundaryPathAction x d S hAb gamma := by
  obtain ⟨a,ha,p,hp⟩ := actualLinkOneDeckLift (n:=n) x d gamma hl
  subst b
  have he : p.map (actualBoundaryCoverProjection x d n).continuous=gamma := hp
  have h := actualChosenCoverModelFrame_along x d S hS hAb hPositive anchor D20 p
  rw [actualChosenCoverModelFrame_positiveDeck x d S hS hAb hPositive anchor D20,
    actualCoverPathAction,he] at h
  apply mul_right_cancel (b:=actualChosenCoverModelFrame x d S hAb a)
  refine h.trans ?_
  change cartanAdjointHom _ * cartanAdjointHom _=cartanAdjointHom _ * cartanAdjointHom _
  exact (Commute.all _ _).map cartanAdjointHom

include hPositive D20 in
theorem actualDeckCoefficient_physicalPositiveLoop :
    actualPositiveDeckModelCoefficient x d S hAb=actualBoundaryPathAction x d S hAb
      (originalPositiveLoop S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)) := by
  apply actualDeckCoefficient_linkOne x d S hS hAb hPositive anchor D20
  apply Multiplicative.toAdd.injective
  rw [←actualLoopLinking_eq_capInteger x d anchor (D20.boundary true)]
  exact (GG21Data.ofActual x d S hS hAb hPositive anchor D20).positive_link

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualLinkOneDeckLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualDeckCoefficient_physicalPositiveLoop
