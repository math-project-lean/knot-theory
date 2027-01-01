import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03
import Repair809RegisteredLocality
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
open GC03
variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
def coordinate880Partial (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M) :
    OpenPartialHomeomorph (Coord 4) (Coord 4) := by
  letI : Nonempty A := ⟨q₀⟩
  exact ((IsOpenEmbedding.toOpenPartialHomeomorph s hs).symm.trans
    (IsOpenEmbedding.toOpenPartialHomeomorph t ht)).trans j.symm

theorem coordinate880_forward_readback (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (q : A) (mem : t q ∈ j.target) :
    let P := coordinate880Partial q₀ s hs t ht j
    s q ∈ P.source ∧ P (s q)=j.symm (t q) ∧
    j.symm (t q) ∈ P.target ∧ P.symm (j.symm (t q))=s q := by
  intro P
  let : Nonempty A := ⟨q₀⟩
  let S := IsOpenEmbedding.toOpenPartialHomeomorph s hs
  let T := IsOpenEmbedding.toOpenPartialHomeomorph t ht
  have ss : q ∈ S.source := by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  have ts : q ∈ T.source := by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  have inv : S.symm (s q)=q := S.left_inv ss
  have src : s q ∈ P.source := by
    change (s q ∈ S.target ∧ S.symm (s q) ∈ T.source) ∧ T (S.symm (s q)) ∈ j.target
    rw [inv]
    exact ⟨⟨S.map_source ss,ts⟩,mem⟩
  have fw : P (s q)=j.symm (t q) := by
    change j.symm (T (S.symm (s q)))=j.symm (t q)
    rw [inv]
    rfl
  exact ⟨src,fw,fw ▸ P.map_source src,fw ▸ P.left_inv src⟩

theorem coordinate880_inverse_H_readback (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (H : A ≃ₜ range t) (forward : ∀ q,(H q).val=t q)
    (v : Coord 4) (hv : v ∈ j.source) (inrange : j v ∈ range t) :
    let P := coordinate880Partial q₀ s hs t ht j
    v ∈ P.target ∧ P.symm v=s (H.symm ⟨j v,inrange⟩) ∧
    P (s (H.symm ⟨j v,inrange⟩))=v := by
  intro P
  let q := H.symm ⟨j v,inrange⟩
  have eq : t q=j v := by rw [←forward]; exact congrArg Subtype.val (H.apply_symm_apply ⟨j v,inrange⟩)
  have mem : t q ∈ j.target := eq ▸ j.map_source hv
  have rwback : j.symm (t q)=v := by rw [eq,j.left_inv hv]
  obtain ⟨_,fw,target,bw⟩ := coordinate880_forward_readback q₀ s hs t ht j q mem
  rw [rwback] at fw target bw
  exact ⟨target,bw,fw⟩

theorem coordinate880_local_inverse_germs (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (u : Coord 4) (hu : u ∈ P.source) :
    ContinuousAt P u ∧ ContinuousAt P.symm (P u) ∧
    (P.symm ∘ P) =ᶠ[𝓝 u] id ∧ (P ∘ P.symm) =ᶠ[𝓝 (P u)] id ∧
    fderiv ℝ (P.symm ∘ P) u = ContinuousLinearMap.id ℝ (Coord 4) ∧
    fderiv ℝ (P ∘ P.symm) (P u) = ContinuousLinearMap.id ℝ (Coord 4) := by
  have left : (P.symm ∘ P) =ᶠ[𝓝 u] id := P.eventually_left_inverse hu
  have right : (P ∘ P.symm) =ᶠ[𝓝 (P u)] id := P.eventually_right_inverse (P.map_source hu)
  refine ⟨P.continuousOn.continuousAt (P.open_source.mem_nhds hu),
    P.symm.continuousOn.continuousAt (P.open_target.mem_nhds (P.map_source hu)),left,right,?_,?_⟩
  · rw [left.fderiv_eq]
    exact fderiv_id
  · rw [right.fderiv_eq]
    exact fderiv_id
#print axioms coordinate880_forward_readback
#print axioms coordinate880_inverse_H_readback
#print axioms coordinate880_local_inverse_germs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
