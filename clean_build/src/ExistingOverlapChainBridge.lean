import IsolatedHistoricalOverlapReceiver
import Physical701HistoricalGG02AmbientCompactEscape
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u v
variable {N : Type u} {M : Type v} [TopologicalSpace N] [ChartedSpace (Model 4) N]

theorem existing763_to_overlap (i : N → M)
    (G : N → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (W : Set M)
    {a b : N} {L : ℝ} (h : ambientPathLength (𝓡 4) G (i ⁻¹' W) a b L) :
    overlapChain (overlapOneLeg i G W) (i a) (i b) L := by
  induction h with
  | leg c reg inside => exact .leg ⟨c,reg,inside,rfl,rfl,rfl⟩
  | join _ _ ih jh => exact ih.join jh

theorem overlap763_to_existing (i : N → M) (inj : Injective i)
    (G : N → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (W : Set M)
    {a b : M} {L : ℝ} (h : overlapChain (overlapOneLeg i G W) a b L) :
    ∃ c d : N,i c=a ∧ i d=b ∧ ambientPathLength (𝓡 4) G (i ⁻¹' W) c d L := by
  induction h with
  | leg h =>
    obtain ⟨c,reg,inside,h0,h1,hlen⟩ := h
    refine ⟨c 0,c 1,h0,h1,?_⟩
    rw [←hlen]
    exact .leg c reg inside
  | join _ _ ih jh =>
    obtain ⟨c,d,hc,hd,pc⟩ := ih
    obtain ⟨e,f,he,hf,pf⟩ := jh
    have de : d=e := inj (hd.trans he.symm)
    subst e
    exact ⟨c,f,hc,hf,pc.join pf⟩
#print axioms existing763_to_overlap
#print axioms overlap763_to_existing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
