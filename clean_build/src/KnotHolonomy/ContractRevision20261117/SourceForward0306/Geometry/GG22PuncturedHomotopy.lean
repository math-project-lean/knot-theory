import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22Subgroup
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.Family.KnotComplement
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem projectedBoundaryLinking_homotopy (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma delta : Path a a) (h : gamma.Homotopic delta) :
    projectedBoundaryLinking x d n a gamma=projectedBoundaryLinking x d n a delta := by
  have he : (⟦gamma⟧ : Path.Homotopic.Quotient a a)=⟦delta⟧ := Quotient.sound h
  have hm := congrArg (fun g : Path.Homotopic.Quotient a a =>
    Path.Homotopic.Quotient.map g (actualBoundaryCoverProjection x d n)) he
  exact congrArg (fun g => Multiplicative.toAdd
    (originalBoundaryCapInteger x d (actualBoundaryCoverProjection x d n a)
      (FundamentalGroup.fromPath g))) hm

theorem actualBoundaryLoop_lift_homotopy (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma delta : Path (actualBoundaryCoverProjection x d n a)
      (actualBoundaryCoverProjection x d n a)) (h : gamma.Homotopic delta) :
    (∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma) ↔
    (∃ Delta : Path a a, Delta.map (actualBoundaryCoverProjection x d n).continuous=delta) := by
  rw [actualBoundaryLoop_lift_iff,actualBoundaryLoop_lift_iff]
  have he : (⟦gamma⟧ : Path.Homotopic.Quotient _ _)=⟦delta⟧ := Quotient.sound h
  rw [he]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.projectedBoundaryLinking_homotopy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryLoop_lift_homotopy
