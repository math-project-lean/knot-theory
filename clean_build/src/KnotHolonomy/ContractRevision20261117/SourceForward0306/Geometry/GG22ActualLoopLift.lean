import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapCyclicMonodromy
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Converse to the projected-loop condition: lift the literal boundary
path in the original cap cover and pair it with that same boundary path. -/
theorem actualBoundaryLoop_lift (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma : Path (actualBoundaryCoverProjection x d n a) (actualBoundaryCoverProjection x d n a))
    (hzero : ((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) (FundamentalGroup.fromPath ⟦gamma⟧)) : ℤ) : ZMod n)=0) :
    ∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let inc := sourceCapBoundaryInclusion x d
  let cg := gamma.map inc.continuous
  let e : capCyclicCoverProjection x d n ⁻¹' {inc (actualBoundaryCoverProjection x d n a)} :=
    ⟨actualBoundaryCoverCap x d n a,actualBoundaryCover_readback x d n a⟩
  have h0 : cg.toContinuousMap 0=capCyclicCoverProjection x d n e.val := by
    exact (congrArg inc gamma.source).trans e.property.symm
  let L := hp.liftPath cg.toContinuousMap e.val h0
  have hL0 : L 0=e.val := hp.liftPath_zero cg.toContinuousMap e.val h0
  have hclose := (capCyclic_anyFiber_monodromy_fixed_iff x d n e
    (FundamentalGroup.map inc _ (FundamentalGroup.fromPath ⟦gamma⟧))).mpr hzero
  have hL1 : L 1=e.val := by
    exact congrArg Subtype.val hclose
  have hproj (t : unitInterval) : capCyclicCoverProjection x d n (L t)=inc (gamma t) :=
    congrFun (hp.liftPath_lifts cg.toContinuousMap e.val h0) t
  let Gamma : Path a a := {
    toFun := fun t => ⟨(L t,gamma t),hproj t⟩
    continuous_toFun := (L.continuous.prodMk gamma.continuous).subtype_mk _
    source' := by
      apply Subtype.ext
      exact Prod.ext hL0 gamma.source
    target' := by
      apply Subtype.ext
      exact Prod.ext hL1 gamma.target }
  refine ⟨Gamma,?_⟩
  apply Path.ext
  rfl

theorem actualBoundaryLoop_lift_iff (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma : Path (actualBoundaryCoverProjection x d n a) (actualBoundaryCoverProjection x d n a)) :
    (∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma) ↔
    (((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) (FundamentalGroup.fromPath ⟦gamma⟧)) : ℤ) : ZMod n)=0) := by
  constructor
  · rintro ⟨Gamma,hGamma⟩
    have h := projectedBoundaryLinking_mod_zero x d n a Gamma
    unfold projectedBoundaryLinking at h
    rw [hGamma] at h
    exact h
  · exact actualBoundaryLoop_lift x d n a gamma

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryLoop_lift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryLoop_lift_iff
