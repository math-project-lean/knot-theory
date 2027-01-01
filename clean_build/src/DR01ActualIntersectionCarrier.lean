import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01

noncomputable section
set_option autoImplicit false

open Set Function Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01

section ActualGC12Intersection

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "Fdouble" => range (inclusion B true)

/-- The open subset of the original filled carrier corresponding to GC12's
literal finite intersection `(⋂ p ∈ J, S p) ∩ range (inclusion B true)`. -/
def actualIntersectionOpen (S : Fdouble → Set M) (a : Finset Fdouble)
    (hS : ∀ p, IsOpen (S p)) (J : Set Fdouble) (hJa : J ⊆ (a : Set Fdouble)) :
    TopologicalSpace.Opens F :=
  ⟨inclusion B true ⁻¹' (⋂ p ∈ J, S p),
    ((a.finite_toSet.subset hJa).isOpen_biInter (fun p _ => hS p)).preimage
      (inclusion_continuous B true)⟩

theorem actualIntersectionOpen_mem (S : Fdouble → Set M) (a : Finset Fdouble)
    (hS : ∀ p, IsOpen (S p)) (J : Set Fdouble) (hJa : J ⊆ (a : Set Fdouble)) (p : F) :
    p ∈ actualIntersectionOpen x d n hn S a hS J hJa ↔
      inclusion B true p ∈ (⋂ q ∈ J, S q) ∩ Fdouble := by
  change inclusion B true p ∈ (⋂ q ∈ J, S q) ↔
    inclusion B true p ∈ (⋂ q ∈ J, S q) ∧ inclusion B true p ∈ Fdouble
  exact ⟨fun h => ⟨h, ⟨p, rfl⟩⟩, And.left⟩

/-- Equality of the actual carriers, with their actual topologies. This
does not assert smoothness of the doubled projection across the other copy. -/
def actualIntersectionHomeomorph (S : Fdouble → Set M) (a : Finset Fdouble)
    (hS : ∀ p, IsOpen (S p)) (J : Set Fdouble) (hJa : J ⊆ (a : Set Fdouble)) :
    actualIntersectionOpen x d n hn S a hS J hJa ≃ₜ
      ↥((⋂ p ∈ J, S p) ∩ Fdouble) := by
  have proj_mem (q : ↥((⋂ p ∈ J, S p) ∩ Fdouble)) :
      projection B q.val ∈ actualIntersectionOpen x d n hn S a hS J hJa := by
    change inclusion B true (projection B q.val) ∈ ⋂ p ∈ J, S p
    obtain ⟨p, hp⟩ := q.property.2
    rw [← hp, projection_inclusion]
    simpa only [hp] using q.property.1
  refine {
    toFun := fun p => ⟨inclusion B true p.val, p.property, ⟨p.val, rfl⟩⟩
    invFun := fun q => ⟨projection B q.val, proj_mem q⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ((inclusion_continuous B true).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((projection_continuous B).comp continuous_subtype_val).subtype_mk _ }
  · intro p
    apply Subtype.ext
    exact projection_inclusion B true p.val
  · intro q
    apply Subtype.ext
    obtain ⟨p, hp⟩ := q.property.2
    change inclusion B true (projection B q.val) = q.val
    rw [← hp, projection_inclusion]

/-- The actual relative face in the double is exactly SC01's original
boundary, transported along the same true-copy inclusion. -/
theorem actual_trueCopy_boundary_iff (p : F) :
    inclusion B true p ∈ Fdouble \ range (actualInteriorInclusion x d n hn) ↔ p ∈ B := by
  constructor
  · intro hp
    by_contra hB
    apply hp.2
    refine ⟨⟨p, ?_⟩, rfl⟩
    exact Classical.not_not.mp hB
  · intro hp
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have he : q.val = p := inclusion_injective B true hq
    exact hp (he ▸ q.property)

end ActualGC12Intersection

#print axioms actualIntersectionHomeomorph
#print axioms actual_trueCopy_boundary_iff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
