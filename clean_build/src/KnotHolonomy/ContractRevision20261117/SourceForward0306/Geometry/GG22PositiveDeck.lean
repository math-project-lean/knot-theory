import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapPositiveMeridian SourceActualCapCyclicCover
open SourceActualCapPositiveDeck SourceActualCapCyclicFibers
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The SAME original positive cap deck acts in the first pullback slot;
the original boundary point is unchanged. -/
theorem actualCapPositiveDeck_inverse_projection (n : ℕ) (e : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n ((capPositiveDeck x d n).symm e)=capCyclicCoverProjection x d n e := by
  have h := capPositiveDeck_projection x d n ((capPositiveDeck x d n).symm e)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

def actualBoundaryPositiveForward (n : ℕ) : C(ActualBoundaryCover x d n,ActualBoundaryCover x d n) where
  toFun a := ⟨(capPositiveDeck x d n a.fst,a.snd),
    (capPositiveDeck_projection x d n a.fst).trans a.property⟩
  continuous_toFun := (((capPositiveDeck x d n).continuous.comp
    (actualBoundaryCoverCap x d n).continuous).prodMk
      (actualBoundaryCoverProjection x d n).continuous).subtype_mk _

def actualBoundaryPositiveBackward (n : ℕ) : C(ActualBoundaryCover x d n,ActualBoundaryCover x d n) where
  toFun a := ⟨((capPositiveDeck x d n).symm a.fst,a.snd),
    (actualCapPositiveDeck_inverse_projection x d n a.fst).trans a.property⟩
  continuous_toFun := (((capPositiveDeck x d n).symm.continuous.comp
    (actualBoundaryCoverCap x d n).continuous).prodMk
      (actualBoundaryCoverProjection x d n).continuous).subtype_mk _

def actualBoundaryPositiveDeck (n : ℕ) : ActualBoundaryCover x d n ≃ₜ ActualBoundaryCover x d n where
  toFun := actualBoundaryPositiveForward x d n
  invFun := actualBoundaryPositiveBackward x d n
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext ((capPositiveDeck x d n).symm_apply_apply a.fst) rfl
  right_inv a := by
    apply Subtype.ext
    exact Prod.ext ((capPositiveDeck x d n).apply_symm_apply a.fst) rfl
  continuous_toFun := (actualBoundaryPositiveForward x d n).continuous
  continuous_invFun := (actualBoundaryPositiveBackward x d n).continuous

theorem actualBoundaryPositiveDeck_projection (n : ℕ) (a : ActualBoundaryCover x d n) :
    actualBoundaryCoverProjection x d n (actualBoundaryPositiveDeck x d n a)=
      actualBoundaryCoverProjection x d n a := rfl

theorem actualBoundaryPositiveDeck_cap (n : ℕ) (a : ActualBoundaryCover x d n) :
    actualBoundaryCoverCap x d n (actualBoundaryPositiveDeck x d n a)=
      capPositiveDeck x d n (actualBoundaryCoverCap x d n a) := rfl

def actualBoundaryBaseFiberToCap (n : ℕ)
    (a : (actualBoundaryCoverProjection x d n) ⁻¹' {actualBoundaryBase x d}) :
    capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d} :=
  ⟨actualBoundaryCoverCap x d n a.val,by
    have h := actualBoundaryCover_readback x d n a.val
    rw [a.property] at h
    exact h.trans (actualBoundaryBase_inclusion x d)⟩

def actualBoundaryPositiveDeckFiber (n : ℕ)
    (a : (actualBoundaryCoverProjection x d n) ⁻¹' {actualBoundaryBase x d}) :
    (actualBoundaryCoverProjection x d n) ⁻¹' {actualBoundaryBase x d} :=
  ⟨actualBoundaryPositiveDeck x d n a.val,a.property⟩

theorem actualBoundaryPositiveDeck_coordinate_add_one (n : ℕ)
    (a : (actualBoundaryCoverProjection x d n) ⁻¹' {actualBoundaryBase x d}) :
    capCyclicBaseCoordinate x d n (actualBoundaryBaseFiberToCap x d n (actualBoundaryPositiveDeckFiber x d n a))=
      capCyclicBaseCoordinate x d n (actualBoundaryBaseFiberToCap x d n a)+1 := by
  have he : actualBoundaryBaseFiberToCap x d n (actualBoundaryPositiveDeckFiber x d n a)=
      capPositiveDeckBaseFiber x d n (actualBoundaryBaseFiberToCap x d n a) := Subtype.ext rfl
  rw [he]
  exact capPositiveDeck_coordinate_add_one x d n _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryPositiveDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryPositiveDeck_coordinate_add_one
