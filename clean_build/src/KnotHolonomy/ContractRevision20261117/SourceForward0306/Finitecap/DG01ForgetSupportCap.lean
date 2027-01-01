import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01AbsoluteCapHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01MixedPairingNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap

abbrev forgetChain (P : TopPair.{0}) := (TopPair.toSSetPair.obj P).chainComplexπ coeff
abbrev forgetQ (P : TopPair.{0}) := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (forgetChain P).op

theorem absolute_cap_forget_support (P : TopPair.{0}) (A : (dualQ P).homology 2)
    (Z : (awQChains P.right).homology 4) :
    Absolute.capH24 P.right ((HomologicalComplex.homologyMap (forgetQ P) 2).hom A) Z =
    capH24 P A ((HomologicalComplex.homologyMap (forgetChain P) 4).hom Z) := by
  obtain ⟨a,ha,rfl⟩ := (dualQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
  obtain ⟨z,hz,rfl⟩ := (awQChains P.right).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
  have h1 := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (forgetQ P) a 3 (by simp) ha
  have h2 := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (forgetChain P) z 3 (by simp) hz
  have h1' : (HomologicalComplex.homologyMap (forgetQ P) 2).hom (relCoclass P a ha) =
      Absolute.relCoclass P.right (((forgetQ P).f 2).hom a) _ := h1
  have h2' : (HomologicalComplex.homologyMap (forgetChain P) 4).hom (Absolute.relCy4 P.right z hz) =
      relCy4 P (((forgetChain P).f 4).hom z) _ := h2
  change Absolute.capH24 P.right ((HomologicalComplex.homologyMap (forgetQ P) 2).hom (relCoclass P a ha)) (Absolute.relCy4 P.right z hz) =
    capH24 P (relCoclass P a ha) ((HomologicalComplex.homologyMap (forgetChain P) 4).hom (Absolute.relCy4 P.right z hz))
  rw [h1',h2']
  change Absolute.capH24 P.right (Absolute.relCoclass _ _ _) (Absolute.relCy4 _ _ _) =
    capH24 P (relCoclass _ _ _) (relCy4 _ _ _)
  rw [Absolute.capH24_representatives,capH24_representatives]
  have hw := ConcreteCategory.congr_hom (relativeAWChains_π P 2 2 a) z
  change relativeAWChains P 2 2 a ((pairπ P 4).hom z) =
    rationalAWChains P.right 2 2 (pairπ P 2 ≫ a) z at hw
  obtain hh : ∀ (v w : (awQChains P.right).X 2) (hv hw'), v = w →
      cyclass _ v hv = cyclass _ w hw' := by
    intro v w hv hw' he; subst w; rfl
  exact hh _ _ _ _ hw.symm

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- No preferred fundamental cycle has been assumed: project ANY absolute double
four-class to the complementary pair and excise to the original cap. -/
theorem original_double_abs_cap_excised (A : (dualQ (actualDoublePair x d n hn)).homology 2)
    (Z : (awQChains (doubleTop x d n hn)).homology 4) :
    Absolute.capH24 (doubleTop x d n hn)
      ((HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom A) Z =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (capH24 (actualCapPair x d n hn)
        ((HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom A)
        ((originalFirstCopyHomologyIso x d n hn 4).inv.hom
          ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z))) := by
  exact (absolute_cap_forget_support (actualDoublePair x d n hn) A Z).trans (original_excised_cap x d n hn A _)

#print axioms absolute_cap_forget_support
#print axioms original_double_abs_cap_excised
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
