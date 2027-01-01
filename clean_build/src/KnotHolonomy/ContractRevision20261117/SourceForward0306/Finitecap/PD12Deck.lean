import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12Coefficients
import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapMembraneCycle SC20Actual CurrentCoefficients

theorem scalarConjugation_involutive {V : Type} [AddCommGroup V] [Module ℚ V]
    (z : ℂ ⊗[ℚ] V) : tensorFirstConjugation (tensorFirstConjugation z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem scalarConjugation_natural {V W : ModuleCat.{0} ℚ} (f : V ⟶ W)
    (z : complexify.obj V) :
    tensorFirstConjugation (complexify.map f z) =
      complexify.map f (tensorFirstConjugation z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The same positive deck map that moves the original membrane sheets. -/
def originalPositiveDeck : TopCat.of (Filled x d n) ⟶ TopCat.of (Filled x d n) :=
  TopCat.ofHom (capFilledPositiveDeckMap x d n hn)

def originalRationalDeck (k : ℕ) := (rationalH k).map (originalPositiveDeck x d n hn)
def originalComplexDeck (k : ℕ) := (complexH k).map (originalPositiveDeck x d n hn)

/-- Scalar conjugation on actual complex singular homology, transported
through the proved tensor/simplex/coefficient comparison. -/
def originalConjugation (k : ℕ) :
    (complexH k).obj (TopCat.of (Filled x d n)) →ₛₗ[starRingEnd ℂ]
      (complexH k).obj (TopCat.of (Filled x d n)) :=
  ((originalOrdinaryHomologyIso x d n k).hom.hom.comp tensorFirstConjugation).comp
    (originalOrdinaryHomologyIso x d n k).inv.hom

theorem originalConjugation_extension (k : ℕ)
    (z : complexify.obj ((rationalH k).obj (TopCat.of (Filled x d n)))) :
    originalConjugation x d n k ((originalOrdinaryHomologyIso x d n k).hom z) =
      (originalOrdinaryHomologyIso x d n k).hom (tensorFirstConjugation z) := by
  let e := originalOrdinaryHomologyIso x d n k
  change e.hom (tensorFirstConjugation (e.inv (e.hom z))) = e.hom (tensorFirstConjugation z)
  have hz : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  rw [hz]

theorem originalConjugation_tmul (k : ℕ) (c : ℂ)
    (z : (rationalH k).obj (TopCat.of (Filled x d n))) :
    originalConjugation x d n k
      ((originalOrdinaryHomologyIso x d n k).hom (c ⊗ₜ[ℚ] z)) =
    (originalOrdinaryHomologyIso x d n k).hom (star c ⊗ₜ[ℚ] z) := by
  rw [originalConjugation_extension, tensorFirstConjugation_tmul]

theorem originalConjugation_involutive (k : ℕ)
    (z : (complexH k).obj (TopCat.of (Filled x d n))) :
    originalConjugation x d n k (originalConjugation x d n k z) = z := by
  let e := originalOrdinaryHomologyIso x d n k
  have he : e.hom (e.inv z) = z := by simp [← ModuleCat.comp_apply]
  rw [← he, originalConjugation_extension, originalConjugation_extension,
    scalarConjugation_involutive]

theorem originalDeck_extension (k : ℕ)
    (z : complexify.obj ((rationalH k).obj (TopCat.of (Filled x d n)))) :
    originalComplexDeck x d n hn k ((originalOrdinaryHomologyIso x d n k).hom z) =
      (originalOrdinaryHomologyIso x d n k).hom
        (complexify.map (originalRationalDeck x d n hn k) z) :=
  ConcreteCategory.congr_hom
    (tensorSingularHomologyIso_natural (originalPositiveDeck x d n hn) k).symm z

theorem originalDeck_conjugation (k : ℕ)
    (z : (complexH k).obj (TopCat.of (Filled x d n))) :
    originalComplexDeck x d n hn k (originalConjugation x d n k z) =
      originalConjugation x d n k (originalComplexDeck x d n hn k z) := by
  let e := originalOrdinaryHomologyIso x d n k
  have he : e.hom (e.inv z) = z := by simp [← ModuleCat.comp_apply]
  rw [← he, originalConjugation_extension, originalDeck_extension,
    originalDeck_extension, originalConjugation_extension, scalarConjugation_natural]

/-- The eta convention is explicit: conjugation takes eta to star eta. -/
theorem originalConjugation_eta (k : ℕ) (η : ℂ)
    (z : (complexH k).obj (TopCat.of (Filled x d n)))
    (hz : originalComplexDeck x d n hn k z = η • z) :
    originalComplexDeck x d n hn k (originalConjugation x d n k z) =
      star η • originalConjugation x d n k z := by
  rw [originalDeck_conjugation, hz]
  exact (originalConjugation x d n k).map_smulₛₗ η z

#print axioms originalConjugation
#print axioms originalConjugation_involutive
#print axioms originalDeck_conjugation
#print axioms originalConjugation_eta

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
