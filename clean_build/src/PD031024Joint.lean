import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD02
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD03
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023
/-- Only the same ambient actual input gate, before constructing the union-relative map. -/
theorem original_joint (P : TopPair.{0}) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff)
    (N : NativeAtlasData P.right) {ι : Type} (U : ι → Set P.right)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (k : ℕ) (c : (chains (nativeSingular N)).X k) :
    (qPush P.hom).f (p+q) ≫ PD01Data.actual.cap P.right p q (pairπ P p ≫ A) = 0 ∧
    ∃ n, ∀ m ≥ n,
      sdIter (nativeSingular N) (native_affine_closed SC20.actual AD01Data.actual N) k m c ∈
        LinearMap.range ((smallChainForget (nativeSingular N) U).f k).hom :=
  ⟨PD02Data.actual.supported P p q A,(AD03Data.actual.native N).eventually_small U hU hcov k c⟩
#print axioms original_joint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.modules[idx.toNat]!.module.toString
      if m == "TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative" then
        if !n.toString.contains "_proof_" && !n.toString.contains "_private" then
          logInfo m!"ORIGINAL_RELATIVE {n}"
    | none => pure ()
