import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeAxisFilling
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The actual filled cap pulled back to the punctured original boundary. -/
abbrev ActualFilledPuncturedBoundary (n : ℕ) :=
  Function.Pullback (capBranchedProjection x d n)
    (fun q : Complement d.representative => (sourceCapBoundaryInclusion x d q).val)

def actualBoundaryIntoFilled (n : ℕ) :
    C(ActualBoundaryCover x d n,ActualFilledPuncturedBoundary x d n) where
  toFun a := ⟨(capCoverInclusion x d n a.val.1,a.val.2),
    congrArg Subtype.val a.property⟩
  continuous_toFun :=
    (((capCoverInclusion_continuous x d n).comp
      (actualBoundaryCoverCap x d n).continuous).prodMk
      (actualBoundaryCoverProjection x d n).continuous).subtype_mk _

theorem actualBoundaryIntoFilled_injective (n : ℕ) :
    Injective (actualBoundaryIntoFilled x d n) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact capCoverInclusion_injective x d n
      (congrArg (fun z : ActualFilledPuncturedBoundary x d n => z.val.1) h)
  · exact congrArg (fun z : ActualFilledPuncturedBoundary x d n => z.val.2) h

theorem actualFilledBoundary_not_branch (n : ℕ)
    (a : ActualFilledPuncturedBoundary x d n) :
    a.val.1 ∉ range (capBranchInclusion x d n) := by
  intro h
  have hd := (capBranchedProjection_divisor_iff x d n a.val.1).mpr h
  rw [a.property] at hd
  exact (sourceCapBoundaryInclusion x d a.val.2).property hd

theorem actualBoundaryIntoFilled_surjective (n : ℕ) :
    Surjective (actualBoundaryIntoFilled x d n) := by
  intro a
  rcases a with ⟨⟨z,q⟩,hz⟩
  cases z with
  | inl e =>
    have he : capCyclicCoverProjection x d n e=sourceCapBoundaryInclusion x d q :=
      Subtype.ext hz
    exact ⟨⟨(e,q),he⟩,rfl⟩
  | inr p =>
    have hd : (capBranchedProjection x d n (capBranchInclusion x d n p)).val∈
        sourceCapDivisor x d :=
      (capBranchedProjection_divisor_iff x d n _).mpr ⟨p,rfl⟩
    change capBranchedProjection x d n (capBranchInclusion x d n p)=_ at hz
    rw [hz] at hd
    exact False.elim ((sourceCapBoundaryInclusion x d q).property hd)

def actualFilledBoundaryEquiv (n : ℕ) :
    ActualBoundaryCover x d n ≃ ActualFilledPuncturedBoundary x d n :=
  Equiv.ofBijective (actualBoundaryIntoFilled x d n)
    ⟨actualBoundaryIntoFilled_injective x d n,actualBoundaryIntoFilled_surjective x d n⟩

theorem actualFilledBoundaryEquiv_projection (n : ℕ) (a : ActualBoundaryCover x d n) :
    (actualFilledBoundaryEquiv x d n a).val.2=actualBoundaryCoverProjection x d n a := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualFilledBoundaryEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualFilledBoundary_not_branch
