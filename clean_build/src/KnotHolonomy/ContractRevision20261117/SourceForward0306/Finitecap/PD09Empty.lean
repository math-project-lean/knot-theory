import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartOrdinary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap

/-- Each chain on the actual empty carrier is zero because there is no
singular simplex with a nonempty standard simplex as domain. -/
theorem original_empty_chain_subsingleton (X : TopCat.{0}) [IsEmpty X] (q : ℕ) :
    Subsingleton ((awQChains X).X q) := by
  have h : 𝟙 ((awQChains X).X q) = 0 := by
    apply Sigma.hom_ext
    intro σ
    let p := (TopCat.toSSetObjEquiv X (op ⦋q⦌) σ)
      (Convexity.StdSimplex.single (0 : Fin (q+1)))
    exact isEmptyElim p
  have hz (z : (awQChains X).X q) : z = 0 := ConcreteCategory.congr_hom h z
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Vanishing on the original empty singular carrier, including H₀. -/
theorem original_empty_homology_subsingleton (X : TopCat.{0}) [IsEmpty X] (q : ℕ) :
    Subsingleton ((awQChains X).homology q) := by
  letI := original_empty_chain_subsingleton X q
  letI : Subsingleton ((awQChains X).cycles q) :=
    ((ModuleCat.mono_iff_injective ((awQChains X).iCycles q)).mp inferInstance).subsingleton
  exact ((ModuleCat.epi_iff_surjective ((awQChains X).homologyπ q)).mp inferInstance).subsingleton

theorem original_empty_open_homology (Y : TopCat.{0}) (q : ℕ) :
    Subsingleton ((awQChains (TopCat.of (∅ : Set Y))).homology q) :=
  original_empty_homology_subsingleton _ q

#print axioms original_empty_open_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
