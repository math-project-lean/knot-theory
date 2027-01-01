import P029OrdinaryMaps
import P029GlobalDeck
import P029CategoricalNaturality
import P029SC28DeckCohomology

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological P029Compatibility
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

private theorem inverse_action_square {U V : ModuleCat ℂ} (e : U ≅ V)
    (a : U ⟶ U) (b : V ⟶ V) (h : a ≫ e.hom = e.hom ≫ b) :
    e.inv ≫ a = b ≫ e.inv := by
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
    Category.assoc,e.hom_inv_id,Category.comp_id]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn

abbrev absoluteOrdinaryPositiveChain : AD06.absoluteOrdinary x d n hn ⟶ AD06.absoluteOrdinary x d n hn :=
  SSet.chainComplexMap (SC22Deck.positiveSingularPairMap x d n hn).right rationalCoeff

def absoluteOrdinaryPositiveH (q : ℕ) : Module.End ℂ
    ((coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q) :=
  (HomologicalComplex.homologyMap
    (coefficientDualMap ℂ complexCoeff (absoluteOrdinaryPositiveChain x d n hn)) q).hom

theorem relative_chain_deck_square :
    SC22.positiveRelativeChainMap x d n hn ≫ AD06.relativeMap x d n hn =
      AD06.relativeMap x d n hn ≫ P029SC28.rationalPositiveChain x d n hn := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map (SC22Deck.positiveSmoothPairMap x d n hn) ≫
      F.map (filledSmoothBoundaryInclusion x d n hn) =
    F.map (filledSmoothBoundaryInclusion x d n hn) ≫
      F.map (SC22Deck.positiveSingularPairMap x d n hn)
  rw [←F.map_comp,←F.map_comp,SC22Deck.positiveSmoothPairMap_inclusion]

theorem absolute_chain_deck_square :
    SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff ≫
      AD06.absoluteMap x d n hn =
    AD06.absoluteMap x d n hn ≫ absoluteOrdinaryPositiveChain x d n hn := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  have h := congrArg (fun f : filledSmoothBoundaryPair x d n hn ⟶
      TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) => f.right)
    (SC22Deck.positiveSmoothPairMap_inclusion x d n hn)
  change SC22Deck.positiveSmoothMap x d n hn ≫
      (filledSmoothBoundaryInclusion x d n hn).right =
    (filledSmoothBoundaryInclusion x d n hn).right ≫
      (SC22Deck.positiveSingularPairMap x d n hn).right at h
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [←F.map_comp,←F.map_comp,h]

/-- The original cochain bridge respects the actual positive deck map. -/
theorem absoluteAdmissibleEquiv_positive (q : ℕ)
    (a : P029Global.AbsoluteCohomology x d n hn q) :
    absoluteAdmissibleEquiv x d n hn q (absolutePositiveH x d n hn q a) =
      (HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff)) q).hom
        (absoluteAdmissibleEquiv x d n hn q a) :=
  P029Categorical.cohomologyEquiv_natural
    (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff)) q a

theorem absoluteAD06_inverse_positive (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)).homology q) :
    (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
      ((HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff)) q).hom a) =
      absoluteOrdinaryPositiveH x d n hn q
        ((AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom a) := by
  have hs : coefficientDualMap ℂ complexCoeff (absoluteOrdinaryPositiveChain x d n hn) ≫
        coefficientDualMap ℂ complexCoeff (AD06.absoluteMap x d n hn) =
      coefficientDualMap ℂ complexCoeff (AD06.absoluteMap x d n hn) ≫
        coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff) := by
    rw [←coefficientDualMap_comp,←coefficientDualMap_comp,←absolute_chain_deck_square]
  have hh := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map f) hs
  simp only [Functor.map_comp] at hh
  have hi := inverse_action_square (AD06.absoluteComplexCohomologyIso x d n hn raw q)
    (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (absoluteOrdinaryPositiveChain x d n hn)) q)
    (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff)) q) hh
  exact (ConcreteCategory.congr_hom hi a).symm

/-- Equivariance of the literal ordinary integral map. Both sides use the
original positive deck action; no action is defined by transport through DR. -/
theorem absoluteH_positive (q : ℕ) (a : HF x d n hn q) :
    absoluteH x d n hn raw q (absolutePositiveFormH x d n hn q a) =
      absoluteOrdinaryPositiveH x d n hn q (absoluteH x d n hn raw q a) := by
  change (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
    (absoluteAdmissibleEquiv x d n hn q
      (P029Global.absoluteIntegrationH x d n hn q (absolutePositiveFormH x d n hn q a))) = _
  rw [absoluteIntegrationH_positive,absoluteAdmissibleEquiv_positive,absoluteAD06_inverse_positive]
  rfl

/-- The original cochain bridge respects the actual positive deck map. -/
theorem relativeAdmissibleEquiv_positive (q : ℕ)
    (a : P029Global.RelativeCohomology x d n hn q) :
    relativeAdmissibleEquiv x d n hn q (relativePositiveH x d n hn q a) =
      (HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (SC22.positiveRelativeChainMap x d n hn)) q).hom
        (relativeAdmissibleEquiv x d n hn q a) :=
  P029Categorical.cohomologyEquiv_natural
    (coefficientDualMap ℂ complexCoeff (SC22.positiveRelativeChainMap x d n hn)) q a

theorem relativeAD06_inverse_positive (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)).homology q) :
    (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom
      ((HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (SC22.positiveRelativeChainMap x d n hn)) q).hom a) =
      P029SC28.ordinaryPositiveCohomology x d n hn q
        ((AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom a) := by
  have hs : coefficientDualMap ℂ complexCoeff (P029SC28.rationalPositiveChain x d n hn) ≫
        coefficientDualMap ℂ complexCoeff (AD06.relativeMap x d n hn) =
      coefficientDualMap ℂ complexCoeff (AD06.relativeMap x d n hn) ≫
        coefficientDualMap ℂ complexCoeff (SC22.positiveRelativeChainMap x d n hn) := by
    rw [←coefficientDualMap_comp,←coefficientDualMap_comp,←relative_chain_deck_square]
  have hh := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map f) hs
  simp only [Functor.map_comp] at hh
  have hi := inverse_action_square (AD06.relativeComplexCohomologyIso x d n hn raw q)
    (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (P029SC28.rationalPositiveChain x d n hn)) q)
    (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (SC22.positiveRelativeChainMap x d n hn)) q) hh
  exact (ConcreteCategory.congr_hom hi a).symm

/-- Equivariance of the literal ordinary integral map. Both sides use the
original positive deck action; no action is defined by transport through DR. -/
theorem relativeH_positive (q : ℕ) (a : HRel x d n hn q) :
    relativeH x d n hn raw q (relativePositiveFormH x d n hn q a) =
      P029SC28.ordinaryPositiveCohomology x d n hn q (relativeH x d n hn raw q a) := by
  change (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom
    (relativeAdmissibleEquiv x d n hn q
      (P029Global.relativeIntegrationH x d n hn q (relativePositiveFormH x d n hn q a))) = _
  rw [relativeIntegrationH_positive,relativeAdmissibleEquiv_positive,relativeAD06_inverse_positive]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
