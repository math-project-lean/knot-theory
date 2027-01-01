import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalHomotopyInvariant
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalCapHomologyConsumer
noncomputable section
set_option autoImplicit false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier

private theorem support_homology_iso {X : TopCat.{0}} {B U : Set X} (h : B ⊆ U)
    (e : ContinuousMap.HomotopyEquiv B U) (he : e.toFun = subsetEmbedding h) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) coeff k) := by
  let f := TopPair.ofSubsetMap (𝟙 X) h
  have h1 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) coeff i) := by
    exact absoluteSupportEquiv (ContinuousMap.HomotopyEquiv.refl X) i
  have h2 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) coeff i) := by
    have t := absoluteSupportEquiv e i
    rw [he] at t
    exact t
  exact TopPair.isIso_singularHomologyMap_of_isIso coeff f k (h1 k) (h2 k)
    (fun i _ => h1 i) (fun i _ => h2 i)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem original_relative_homology_iso (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff k) := by
  obtain ⟨ε,hε,γ,H,hH,ho,hB,hN,hV,hI,hcov,e,he,f,hf⟩ := actualVerticalEquivalences x d n hn
  let U := range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)
  let F := TopPair.singularHomologyFunctor coeff k
  letI : IsIso (F.map (capSupportMap x d n hn U hB)) := support_homology_iso hB e he k
  letI : IsIso (F.map (doubleSupportMap x d n hn U)) := support_homology_iso hN f hf k
  letI : IsIso (F.map (actualThickenedExcisionMap x d n hn U)) :=
    thickenedHomologyExcision_isIso x d n hn U ho hB k
  haveI : IsIso (F.map (thickenedFirstCopyPair x d n hn U)) := by
    rw [←thickenedFirstCopyPair_factor x d n hn U hB,F.map_comp]
    infer_instance
  haveI : IsIso (F.map (actualFirstCopyPair x d n hn) ≫ F.map (doubleSupportMap x d n hn U)) := by
    rw [← F.map_comp,actualSupportSquare x d n hn U hB,F.map_comp]
    infer_instance
  change IsIso (F.map (actualFirstCopyPair x d n hn))
  exact IsIso.of_isIso_comp_right (F.map (actualFirstCopyPair x d n hn)) (F.map (doubleSupportMap x d n hn U))

def originalFirstCopyHomologyIso (k : ℕ) := by
  letI := original_relative_homology_iso x d n hn k
  exact asIso (TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff k)

open RationalCap
/-- Every relative four-class of the double has its unique excised cap class.
The actual chain-level cap commutes with this comparison, without choosing a fundamental class. -/
theorem original_excised_cap (A : (dualQ (actualDoublePair x d n hn)).homology 2)
    (Z : (relQ (actualDoublePair x d n hn)).homology 4) :
    capH24 (actualDoublePair x d n hn) A Z =
      (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (capH24 (actualCapPair x d n hn)
        ((HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom A)
        ((originalFirstCopyHomologyIso x d n hn 4).inv.hom Z)) := by
  let E := originalFirstCopyHomologyIso x d n hn 4
  have hc := originalCapH24_firstCopy x d n hn A (E.inv.hom Z)
  have hz : E.hom.hom (E.inv.hom Z) = Z := ConcreteCategory.congr_hom E.inv_hom_id Z
  exact (congrArg (capH24 (actualDoublePair x d n hn) A) hz.symm).trans hc

#print axioms original_relative_homology_iso
#print axioms original_excised_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
