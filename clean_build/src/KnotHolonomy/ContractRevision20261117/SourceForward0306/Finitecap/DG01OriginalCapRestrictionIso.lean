import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalHomotopyInvariant
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
private theorem verticalPairIso {X : TopCat.{0}} {B U : Set X} (h : B ⊆ U)
    (e : ContinuousMap.HomotopyEquiv B U) (he : e.toFun = subsetEmbedding h) (j : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (TopPair.ofSubsetMap (𝟙 X) h) j) := by
  apply relativeCohomologyMap_isIso_of_rationalHomology
  intro k
  let f := TopPair.ofSubsetMap (𝟙 X) h
  have h1 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) coeff i) := by
    exact absoluteSupportEquiv (ContinuousMap.HomotopyEquiv.refl X) i
  have h2 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) coeff i) := by
    have t := absoluteSupportEquiv e i
    rw [he] at t
    exact t
  exact TopPair.isIso_singularHomologyMap_of_isIso coeff f k (h1 k) (h2 k)
    (fun i _ => h1 i) (fun i _ => h2 i)

theorem originalCapRestrictionIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (j : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (actualFirstCopyPair x d n hn) j) := by
  obtain ⟨ε,hε,γ,H,hH,ho,hB,hN,hV,hI,hcov,e,he,f,hf⟩ := actualVerticalEquivalences x d n hn
  let U := range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)
  let C {P Q : TopPair.{0}} (g : P ⟶ Q) := TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) g j
  let : IsIso (C (capSupportMap x d n hn U hB)) := verticalPairIso hB e he j
  let : IsIso (C (doubleSupportMap x d n hn U)) := verticalPairIso hN f hf j
  let : IsIso (C (thickenedFirstCopyPair x d n hn U)) := thickenedFirstCopyCohomology_isIso x d n hn U ho hB j
  have sq := actualSupportSquare_cohomology x d n hn U hB j
  have : IsIso (C (doubleSupportMap x d n hn U) ≫ C (actualFirstCopyPair x d n hn)) := by
    rw [show C (doubleSupportMap x d n hn U) ≫ C (actualFirstCopyPair x d n hn) = _ from sq]
    change IsIso (C (thickenedFirstCopyPair x d n hn U) ≫ C (capSupportMap x d n hn U hB))
    infer_instance
  exact IsIso.of_isIso_comp_left (C (doubleSupportMap x d n hn U)) _
#print axioms originalCapRestrictionIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
