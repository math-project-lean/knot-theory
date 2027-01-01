import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualCapExtension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev qChains := ChainComplex (ModuleCat.{0} ℚ) ℕ
abbrev cochainsOf : qChainsᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℕ := TauCeti.ChainComplex.linearYonedaFunctor ℚ values
abbrev cohomFunctor (j : ℕ) := cochainsOf ⋙ HomologicalComplex.homologyFunctor _ _ j

theorem evaluateInverseRestriction {K : qChains} (z : K ⟶ (capRel x d n hn).chainComplex coeff) :
    (originalRelativeH2Iso x d n hn).inv ≫
      (cohomFunctor 2).map (z ≫ firstCopyRelativeChain x d n hn).op =
    (cohomFunctor 2).map z.op := by
  rw [op_comp, Functor.map_comp]
  change (originalRelativeH2Iso x d n hn).inv ≫ (originalRelativeH2Iso x d n hn).hom ≫ _ = _
  exact (originalRelativeH2Iso x d n hn).inv_hom_id_assoc _

theorem relativeChainEvaluation (j : ℕ) (a : DoubleRelativeCochain x d n hn j)
    (z : ((capRel x d n hn).chainComplex coeff).X j) :
    (relativePullback x d n hn j a).hom z =
    a.hom (((firstCopyRelativeChain x d n hn).f j).hom z) := rfl

#print axioms relativeChainEvaluation
#print axioms evaluateInverseRestriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
