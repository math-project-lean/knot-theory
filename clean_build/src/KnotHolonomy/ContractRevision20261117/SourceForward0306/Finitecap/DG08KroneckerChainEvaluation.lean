import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualComplexCochain
import Mathlib.Algebra.Homology.ShortComplex.Homology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

section Evaluation
variable {V : Type*} [Category V] [HasZeroMorphisms V]
variable (S : ShortComplex V) [S.HasHomology]
variable {A : V} (a : S.X₂ ⟶ A) (ha : S.f ≫ a = 0)

/-- The actual Kronecker evaluation linear map, descending the cocycle
on the actual cycles by the literal homology quotient. -/
def chainKronecker : S.homology ⟶ A :=
  S.descHomology (S.iCycles ≫ a) (by simp [←Category.assoc,ha])

@[reassoc (attr := simp)]
theorem chainKronecker_π : S.homologyπ ≫ chainKronecker S a ha = S.iCycles ≫ a :=
  S.π_descHomology _ _

theorem chainKronecker_natural {T : ShortComplex V} [T.HasHomology]
    (f : S ⟶ T) (b : T.X₂ ⟶ A) (hb : T.f ≫ b = 0) :
    chainKronecker S (f.τ₂ ≫ b) (by rw [←Category.assoc,←f.comm₁₂,Category.assoc,hb,comp_zero]) =
      ShortComplex.homologyMap f ≫ chainKronecker T b hb := by
  apply (cancel_epi S.homologyπ).mp
  rw [chainKronecker_π,←Category.assoc S.homologyπ,ShortComplex.homologyπ_naturality,
    Category.assoc,chainKronecker_π,←Category.assoc (ShortComplex.cyclesMap f),ShortComplex.cyclesMap_i]
  rw [Category.assoc]
end Evaluation

#print axioms chainKronecker_π
#print axioms chainKronecker_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
