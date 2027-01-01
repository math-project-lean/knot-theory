import Anchor871Registered
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

/-- Pure topology only: extend a locally dense open regular locus outside the closed window. -/
theorem global871_regular_extension {X : Type*} [TopologicalSpace X]
    (O R : Set X) (hR : IsOpen R) (hd : O⊆closure R) :
    IsOpen (R ∪ (closure O)ᶜ) ∧ Dense (R ∪ (closure O)ᶜ) ∧
      ∀x∈O,x∈R ∪ (closure O)ᶜ → x∈R := by
  refine ⟨hR.union isClosed_closure.isOpen_compl,?_,?_⟩
  · intro x
    by_cases hx : x∈closure O
    · exact closure_mono (subset_union_left) ((closure_minimal hd isClosed_closure) hx)
    · exact subset_closure (Or.inr hx)
  · intro x hx hr
    rcases hr with hr | hr
    · exact hr
    · exact False.elim (hr (subset_closure hx))

/-- Local chart form. No smoothness or new source metric is used.
The open-image hypothesis concerns only open subsets of this coordinate window. -/
theorem chart871_regular_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X→Y) (B R : Set Y) (V : Set X)
    (hV : IsOpen V) (hR : IsOpen R) (hj : ContinuousOn j V)
    (hmap : MapsTo j V B) (hd : B⊆closure R)
    (hop : ∀ A : Set X,IsOpen A → IsOpen (j '' (V∩A))) :
    IsOpen (V∩j ⁻¹' R) ∧ V⊆closure (V∩j ⁻¹' R) := by
  have hc : Continuous (fun x : V => j x.val) := continuousOn_iff_continuous_domRestrict.mp hj
  have ho : IsOpen (Subtype.val '' {x : V | j x.val∈R}) :=
    hV.isOpenEmbedding_subtypeVal.isOpenMap _ (hR.preimage hc)
  have he : Subtype.val '' {x : V | j x.val∈R}=V∩j ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
    · rintro ⟨hx,hr⟩
      exact ⟨⟨x,hx⟩,hr,rfl⟩
  refine ⟨he ▸ ho,?_⟩
  intro x hx
  rw [mem_closure_iff]
  intro A hA hxA
  have hB := hd (hmap hx)
  have hi : j x∈j '' (V∩A) := ⟨x,⟨hx,hxA⟩,rfl⟩
  obtain ⟨y,hy,hyR⟩ := mem_closure_iff.mp hB _ (hop A hA) hi
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z,hz.2,⟨hz.1,hyR⟩⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
