import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite simplex support in the actual unnormalized coproduct chains.
This uses the original chain coproduct inclusions, rather than replacing
the chain carrier by a newly chosen free module. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing

def simplexGenerator (X : SSet.{0}) (R : ModuleCat.{0} ℚ) (u : R)
    (k : ℕ) (s : X _⦋k⦌) : (X.chainComplex R).X k :=
  (X.ιChainComplex (R := R) s).hom u

theorem simplexGenerators_span (X : SSet.{0}) (R : ModuleCat.{0} ℚ)
    (u : R) (hu : ∀ r : R, ∃ c : ℚ, c • u = r) (k : ℕ) :
    Submodule.span ℚ (Set.range (simplexGenerator X R u k)) = ⊤ := by
  let W := Submodule.span ℚ (Set.range (simplexGenerator X R u k))
  have hq : (ModuleCat.ofHom W.mkQ : (X.chainComplex R).X k ⟶
      ModuleCat.of ℚ (((X.chainComplex R).X k) ⧸ W)) = 0 := by
    apply X.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    obtain ⟨c, rfl⟩ := hu r
    change W.mkQ ((X.ιChainComplex (R := R) s).hom (c • u)) = 0
    rw [map_smul, map_smul]
    have hg : W.mkQ ((X.ιChainComplex (R := R) s).hom u) = 0 := by
      have hm : ((X.ιChainComplex (R := R) s).hom u) ∈ W :=
        Submodule.subset_span (Set.mem_range_self s)
      have hk : ((X.ιChainComplex (R := R) s).hom u) ∈ LinearMap.ker W.mkQ := by
        simpa only [Submodule.ker_mkQ] using hm
      exact hk
    rw [hg, smul_zero]
  apply top_unique
  intro v hv
  have hv0 : W.mkQ v = 0 := ConcreteCategory.congr_hom hq v
  have hvk : v ∈ LinearMap.ker W.mkQ := hv0
  simpa only [Submodule.ker_mkQ] using hvk

theorem finite_simplex_representation (X : SSet.{0}) (R : ModuleCat.{0} ℚ)
    (u : R) (hu : ∀ r : R, ∃ c : ℚ, c • u = r) (k : ℕ)
    (z : (X.chainComplex R).X k) :
    ∃ f : (X _⦋k⦌) →₀ ℚ, f.sum (fun s c => c • simplexGenerator X R u k s) = z := by
  have hz : z ∈ Submodule.span ℚ (Set.range (simplexGenerator X R u k)) := by
    rw [simplexGenerators_span X R u hu k]
    trivial
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
