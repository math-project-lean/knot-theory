import GP031046LiftV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)

section
variable {N P X : Type*} [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V P] [IsManifold I4 ∞ N] [IsManifold I4 ∞ P]
    {f : N → X} {g : P → X} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (a : N) (b : P)

theorem samePieceTransition_smooth (a' : N) :
    ContDiffOn ℝ ∞ (liftedTransition hf hf a a') (liftedTransition hf hf a a').source := by
  let U : TopologicalSpace.Opens N := ⊤
  exact liftedTransition_smooth hf hf a a' U Subtype.val contMDiff_subtype_val
     (by intro z hz; trivial) (fun _ => rfl)

omit [IsManifold I4 ∞ N] [IsManifold I4 ∞ P] in
theorem disjointPiecesTransition_smooth (h : ∀ p q, f p ≠ g q) :
    ContDiffOn ℝ ∞ (liftedTransition hf hg a b) (liftedTransition hf hg a b).source := by
  intro z hz
  obtain ⟨_,y,_,he⟩ := liftedTransition_incident hf hg a b z hz
  exact False.elim (h _ y he)

variable (U : TopologicalSpace.Opens N) (W : TopologicalSpace.Opens P)
    (D : Diffeomorph I4 I4 U W ∞)
    (h : ∀ p q, f p = g q ↔ ∃ u : U, u.val = p ∧ (D u).val = q)
include h

theorem identifiedPiecesTransition_forward_smooth :
    ContDiffOn ℝ ∞ (liftedTransition hf hg a b) (liftedTransition hf hg a b).source := by
  apply liftedTransition_smooth hf hg a b U (fun u => (D u).val)
    (contMDiff_subtype_val.comp D.contMDiff)
  · intro z hz
    obtain ⟨_,y,_,he⟩ := liftedTransition_incident hf hg a b z hz
    obtain ⟨u,hu,_⟩ := (h _ _).mp he
    exact hu ▸ u.property
  · intro u
    exact (h _ _).mpr ⟨u,rfl,rfl⟩

theorem identifiedPiecesTransition_backward_smooth :
    ContDiffOn ℝ ∞ (liftedTransition hg hf b a) (liftedTransition hg hf b a).source := by
  apply liftedTransition_smooth hg hf b a W (fun v => (D.symm v).val)
    (contMDiff_subtype_val.comp D.symm.contMDiff)
  · intro z hz
    obtain ⟨_,y,_,he⟩ := liftedTransition_incident hg hf b a z hz
    obtain ⟨u,_,hu⟩ := (h _ _).mp he.symm
    exact hu ▸ (D u).property
  · intro v
    symm
    exact (h _ _).mpr ⟨D.symm v,rfl,congrArg Subtype.val (D.apply_symm_apply v)⟩
end

theorem mem_smoothGroupoid_of_euclidean (e : OpenPartialHomeomorph V V)
    (h : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ I4 := by
  change (ContDiffOn ℝ ∞ ((I4 : V → V) ∘ e ∘ (I4).symm)
      ((I4).symm ⁻¹' e.source ∩ range (I4 : V → V))) ∧
    (ContDiffOn ℝ ∞ ((I4 : V → V) ∘ e.symm ∘ (I4).symm)
      ((I4).symm ⁻¹' e.target ∩ range (I4 : V → V)))
  simpa using And.intro h hi

#print axioms samePieceTransition_smooth
#print axioms identifiedPiecesTransition_forward_smooth
#print axioms identifiedPiecesTransition_backward_smooth
#print axioms mem_smoothGroupoid_of_euclidean
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
