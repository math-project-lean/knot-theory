import Incoming738CyclicAverage
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

theorem finite747_saturation_subset {A B J : Type*} (pi : A → B) (D : J → A → A)
    (C : Set A) (U : Set B) (inv : ∀ j q,pi (D j q)=pi q) (sub : C⊆pi ⁻¹' U) :
    (⋃ j,D j ⁻¹' C) ⊆ pi ⁻¹' U := by
  intro q hq
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  have h : pi (D j q)∈U := sub hj
  change pi q∈U
  simpa only [inv] using h
#print axioms finite747_saturation_subset
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
