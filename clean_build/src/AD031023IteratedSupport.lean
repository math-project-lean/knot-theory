import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD02
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
/-- Iterates of the same original signed subdivision, not a chosen approximation. -/
def sdIter (n N : ℕ) (c : (chains K).X n) : (chains K).X n :=
  ((subdivisionX K hK n).hom : (chains K).X n → (chains K).X n)^[N] c
/-- Telescoping prism on the same admitted chain. -/
def prismIter (n N : ℕ) (c : (chains K).X n) : (chains K).X (n+1) :=
  ∑ i ∈ Finset.range N, (prismX K hK n).hom (sdIter K hK n i c)

theorem sdIter_support (P : SubdivisionPacket K hK) (B : Set Y) (n N : ℕ)
    {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((supportChainForget K B).f n).hom) :
    sdIter K hK n N c ∈ LinearMap.range ((supportChainForget K B).f n).hom := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    change ((subdivisionX K hK n).hom : _ → _)^[N+1] c ∈ _
    rw [Function.iterate_succ_apply']
    exact P.relative_sd B n _ ih

theorem prismIter_support (P : SubdivisionPacket K hK) (B : Set Y) (n N : ℕ)
    {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((supportChainForget K B).f n).hom) :
    prismIter K hK n N c ∈ LinearMap.range ((supportChainForget K B).f (n+1)).hom := by
  apply Submodule.sum_mem
  intro i _
  exact P.relative_H B n _ (sdIter_support K hK P B n i hc)
#print axioms sdIter_support
#print axioms prismIter_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
