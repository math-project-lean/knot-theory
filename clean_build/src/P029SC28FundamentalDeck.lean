import P029SC28PhysicalPointSeparator
import P029SC28FixedAxisLocalDegree
import P029SC28DeckCohomology

/-! The exact original PD11/PD12 physical fundamental class is fixed by
its literal positive deck. No choice of another class is made. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
open CategoryTheory Set Function
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients ComplexCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

namespace DoubleDeck

theorem originalFixedPoint_rational_deck :
    ∀ z : PD05.supportH 4 ({fixedDoublePoint x d n hn} : Set (GC01.ActualAuxiliaryDouble x d n hn)),
      (LocalDegree.localRationalEnd (homeomorph x d n hn) (fixedDoublePoint x d n hn)
        (fixedDoublePoint_fixed x d n hn) 4).hom z = z :=
  LocalDegree.rational_fixed_of_integral (homeomorph x d n hn)
    (fixedDoublePoint x d n hn) (fixedDoublePoint_fixed x d n hn) 4
    (originalFixedPoint_integral_deck x d n hn)

theorem originalAbsolute_deck_fixed
    (z : PD06.AbsoluteH (GC01.ActualAuxiliaryDouble x d n hn) 4) :
    (absoluteH x d n hn 4).hom z = z := by
  apply originalFixedPoint_restriction_injective x d n hn
  have h := ConcreteCategory.congr_hom
    (LocalDegree.absoluteRestriction_fixed_natural (homeomorph x d n hn)
      (fixedDoublePoint x d n hn) (fixedDoublePoint_fixed x d n hn) 4) z
  exact h.trans (originalFixedPoint_rational_deck x d n hn _)

theorem originalDoubleFundamental_deck_fixed :
    (absoluteH x d n hn 4).hom (PD11.originalDoubleFundamentalClass x d n hn) =
      PD11.originalDoubleFundamentalClass x d n hn :=
  originalAbsolute_deck_fixed x d n hn _

theorem originalRelativeFundamental_deck_fixed :
    (capH x d n hn 4).hom (PD11.originalRelativeFundamentalClass x d n hn) =
      PD11.originalRelativeFundamentalClass x d n hn :=
  relativeFundamental_fixed_of_double x d n hn (originalDoubleFundamental_deck_fixed x d n hn)

end DoubleDeck

theorem originalComplexFundamental_deck_fixed :
    (HomologicalComplex.homologyMap (complexPositiveChain x d n hn) 4).hom
      (Actual.originalFundamental x d n hn) = Actual.originalFundamental x d n hn := by
  rw [Actual.originalFundamental_scalar]
  have h := ConcreteCategory.congr_hom
    (tensorPairHomologyIso_natural (TopPair.toSSetPair.map (positivePair x d n hn)) 4)
      ((1 : ℂ) ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)
  change (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
      ((1 : ℂ) ⊗ₜ[ℚ] (DoubleDeck.capH x d n hn 4).hom
        (PD11.originalRelativeFundamentalClass x d n hn)) =
    (HomologicalComplex.homologyMap (complexPositiveChain x d n hn) 4).hom
      ((PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
        ((1 : ℂ) ⊗ₜ[ℚ] PD11.originalRelativeFundamentalClass x d n hn)) at h
  exact h.symm.trans (congrArg (fun z =>
    (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom ((1 : ℂ) ⊗ₜ[ℚ] z))
      (DoubleDeck.originalRelativeFundamental_deck_fixed x d n hn))

/-- Actual geometric cohomological pullback corresponds to the inverse
positive base action under the literal original cap operation. -/
theorem D_Z_positive_deck (A : SC28.RelativeSingularCohomology x d n hn) :
    SC28.D_Z x d n hn (ordinaryPositiveCohomology x d n hn 2 A) =
      inverseBaseDeck x d n hn (SC28.D_Z x d n hn A) := by
  apply (positiveHomologyDeck x d n hn).injective
  have h := D_Z_positive_deck_transport x d n hn A
  have hF := originalComplexFundamental_deck_fixed x d n hn
  have hc := congrArg (capH24 (actualCapPair x d n hn)
    ((CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom A)) hF
  exact h.symm.trans (hc.trans (by
    exact ((positiveHomologyDeck x d n hn).apply_symm_apply _).symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
