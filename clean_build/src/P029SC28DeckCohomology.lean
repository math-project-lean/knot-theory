import P029SC28ActualRelativeTerm

/-! The original geometric deck action on the exact P029 ordinary relative
cohomology, and its compatibility with the actual coefficient extension.
The cap transport statement below keeps the pushed physical fundamental
class explicit; it does not assume or silently define its invariance. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open CurrentCoefficients ComplexCap CoefficientBridge

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev positivePair : DG01.actualCapPair x d n hn ⟶ DG01.actualCapPair x d n hn :=
  SC22Deck.positiveTopPairMap x d n hn

abbrev rationalPositiveChain : AD06.relativeOrdinary x d n hn ⟶
    AD06.relativeOrdinary x d n hn :=
  SSetPair.chainComplexMap (TopPair.toSSetPair.map (positivePair x d n hn)) rqCoeff

abbrev complexPositiveChain := pairChainMap (positivePair x d n hn)

abbrev ordinaryPositiveCochain :=
  P022Homological.coefficientDualMap ℂ SC20Actual.complexCoeff (rationalPositiveChain x d n hn)

def ordinaryPositiveCohomology (q : ℕ) :
    (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).homology q →ₗ[ℂ]
    (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).homology q :=
  (HomologicalComplex.homologyMap (ordinaryPositiveCochain x d n hn) q).hom

theorem originalRelativeChainIso_deck :
    complexPositiveChain x d n hn ≫ (PD12.originalRelativeChainIso x d n hn).inv =
      (PD12.originalRelativeChainIso x d n hn).inv ≫
        complexifyChain.map (rationalPositiveChain x d n hn) := by
  apply (cancel_epi (PD12.originalRelativeChainIso x d n hn).hom).mp
  rw [←Category.assoc, Iso.hom_inv_id_assoc]
  have h := tensorPairChainIso_natural (TopPair.toSSetPair.map (positivePair x d n hn))
  change complexifyChain.map (rationalPositiveChain x d n hn) ≫
      (PD12.originalRelativeChainIso x d n hn).hom =
    (PD12.originalRelativeChainIso x d n hn).hom ≫ complexPositiveChain x d n hn at h
  rw [←h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem originalRelativeDualIso_deck :
    ordinaryPositiveCochain x d n hn ≫ (originalRelativeDualIso x d n hn).hom =
      (originalRelativeDualIso x d n hn).hom ≫
        relCochainMap (positivePair x d n hn) :=
  scalarDualIso_natural (PD12.originalRelativeChainIso x d n hn)
    (PD12.originalRelativeChainIso x d n hn)
    (rationalPositiveChain x d n hn) (complexPositiveChain x d n hn)
    (originalRelativeChainIso_deck x d n hn)

theorem originalRelativeCohomologyIso_deck (q : ℕ)
    (A : (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
      (AD06.relativeOrdinary x d n hn)).homology q) :
    (originalRelativeCohomologyIso x d n hn q).hom.hom
        (ordinaryPositiveCohomology x d n hn q A) =
      (HomologicalComplex.homologyMap (relCochainMap (positivePair x d n hn)) q).hom
        ((originalRelativeCohomologyIso x d n hn q).hom.hom A) := by
  have h := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map f)
    (originalRelativeDualIso_deck x d n hn)
  simp only [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h A

theorem positivePair_right :
    (positivePair x d n hn).right = PD12.originalPositiveDeck x d n hn := by
  ext p
  rfl

theorem complexPositiveBaseHomology (u : Homological x d n) :
    (HomologicalComplex.homologyMap
      (cPush ((positivePair x d n hn).right)) 2).hom u =
      positiveHomologyDeck x d n hn u := by
  rw [positivePair_right]
  change (PD12.originalComplexDeck x d n hn 2).hom u = _
  rw [←positiveHomologyDeck_original]
  rfl

/-- Literal cap naturality with the original physical fundamental class.
This is valid prior to the independent orientation-preservation proof. -/
theorem D_Z_positive_deck_transport (A : SC28.RelativeSingularCohomology x d n hn) :
    capH24 (DG01.actualCapPair x d n hn)
      ((originalRelativeCohomologyIso x d n hn 2).hom.hom A)
      ((HomologicalComplex.homologyMap (complexPositiveChain x d n hn) 4).hom
        (Actual.originalFundamental x d n hn)) =
      positiveHomologyDeck x d n hn
        (SC28.D_Z x d n hn (ordinaryPositiveCohomology x d n hn 2 A)) := by
  have h := capH24_natural (positivePair x d n hn)
    ((originalRelativeCohomologyIso x d n hn 2).hom.hom A)
    (Actual.originalFundamental x d n hn)
  have hc := originalRelativeCohomologyIso_deck x d n hn 2 A
  have hc' := congrArg (fun C => capH24 (DG01.actualCapPair x d n hn) C
    (Actual.originalFundamental x d n hn)) hc.symm
  have hm := congrArg (HomologicalComplex.homologyMap
    (cPush ((positivePair x d n hn).right)) 2).hom hc'
  exact h.trans (hm.trans (complexPositiveBaseHomology x d n hn _))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
