import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06FiniteDeckSlice
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
variable {Y X : Type*} [TopologicalSpace Y] [T2Space Y] {n : ℕ} [NeZero n]
  [MulAction (Multiplicative (ZMod n)) Y]
theorem localCyclicCriterion (π : Y → X) (co : ∀ g : Multiplicative (ZMod n),Continuous (fun z : Y => g • z))
    (orbit : ∀ z w, π z=π w ↔ ∃ g : Multiplicative (ZMod n),g • z=w)
    (r : Y) (O : Set Y) (ho : IsOpen O) (hr : r∈O) :
    ∃ V : Set Y, IsOpen V ∧ r∈V ∧ V⊆O ∧
    ((∀ g : Multiplicative (ZMod n),g • r=r → g=1) → InjOn π V) ∧
    ((∀ g : Multiplicative (ZMod n),g • r=r) → ∀ g : Multiplicative (ZMod n),∀ z∈V,g • z ∈ V) ∧
    (∀ z∈V,∀ w∈V,π z=π w ↔ ∃ g : Multiplicative (ZMod n),g • r=r ∧ g • z=w) := by
  obtain ⟨V,vo,vr,vs,fix,move⟩ := finite_stabilizer_slice co r O ho hr
  have law (z : Y) (hz : z∈V) (w : Y) (hw : w∈V) : π z=π w ↔ ∃ g : Multiplicative (ZMod n),g • r=r ∧ g • z=w := by
    rw [orbit]; constructor
    · rintro ⟨g,hg⟩
      refine ⟨g,?_,hg⟩
      by_contra h
      exact move g h z hz (hg.symm ▸ hw)
    · rintro ⟨g,_,hg⟩; exact ⟨g,hg⟩
  refine ⟨V,vo,vr,vs,?_,fun all g => fix g (all g),law⟩
  intro free z hz w hw eq
  obtain ⟨g,h,hg⟩ := (law z hz w hw).mp eq
  rwa [free g h,one_smul] at hg
#print axioms localCyclicCriterion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
