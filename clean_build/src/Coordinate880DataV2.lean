import Coordinate880Domains
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
def Coordinate880AtData (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (H : A ≃ₜ range t) : Prop :=
  let P := coordinate880Partial q₀ s hs t ht j
  s q₀ ∈ P.source ∧ P (s q₀)=j.symm (t q₀) ∧
  ContinuousAt P (s q₀) ∧ ContinuousAt P.symm (j.symm (t q₀)) ∧
  (∀ q,t q ∈ j.target → s q ∈ P.source ∧ P (s q)=j.symm (t q) ∧
    j.symm (t q) ∈ P.target ∧ P.symm (j.symm (t q))=s q) ∧
  (∀ v (_hv : v ∈ j.source) (hr : j v ∈ range t),
    v ∈ P.target ∧ P.symm v=s (H.symm ⟨j v,hr⟩) ∧ P (s (H.symm ⟨j v,hr⟩))=v) ∧
  (P.symm ∘ P) =ᶠ[𝓝 (s q₀)] id ∧ (P ∘ P.symm) =ᶠ[𝓝 (j.symm (t q₀))] id ∧
  fderiv ℝ (P.symm ∘ P) (s q₀)=ContinuousLinearMap.id ℝ (Coord 4) ∧
  fderiv ℝ (P ∘ P.symm) (j.symm (t q₀))=ContinuousLinearMap.id ℝ (Coord 4)

theorem coordinate880_at_data (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (H : A ≃ₜ range t) (forward : ∀ q,(H q).val=t q) (mem : t q₀ ∈ j.target) :
    Coordinate880AtData q₀ s hs t ht j H := by
  obtain ⟨src,fw,_,_⟩ := coordinate880_forward_readback q₀ s hs t ht j q₀ mem
  obtain ⟨cs,ct,left,right,dl,dr⟩ := coordinate880_local_inverse_germs
    (coordinate880Partial q₀ s hs t ht j) (s q₀) src
  rw [fw] at ct right dr
  exact ⟨src,fw,cs,ct,coordinate880_forward_readback q₀ s hs t ht j,
    coordinate880_inverse_H_readback q₀ s hs t ht j H forward,left,right,dl,dr⟩
#print axioms coordinate880_at_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
