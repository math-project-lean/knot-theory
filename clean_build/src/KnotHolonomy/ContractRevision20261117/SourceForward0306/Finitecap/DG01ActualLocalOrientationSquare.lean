import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalRelativeHomologyIso
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualSignedCollarBiSmooth
noncomputable section
set_option autoImplicit false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev capPointPair (p : CapFilledCarrier x d n) := TopPair.ofSubset (X := capTop x d n) ({p}ᶜ)
abbrev doublePointPair (p : CapFilledCarrier x d n) := TopPair.ofSubset (X := doubleTop x d n hn)
    ({inclusion (actualBoundary x d n hn) true p}ᶜ)

def firstCopyLocalPair (p : CapFilledCarrier x d n) : capPointPair x d n p ⟶ doublePointPair x d n hn p :=
  TopPair.ofSubsetMap (firstCopyTop x d n hn) (fun z hz hp =>
    hz (inclusion_injective (actualBoundary x d n hn) true hp))

def capLocalize (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    actualCapPair x d n hn ⟶ capPointPair x d n p :=
  TopPair.ofSubsetMap (𝟙 _) (fun z hz he => hp (he ▸ hz))

def doubleLocalize (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    actualDoublePair x d n hn ⟶ doublePointPair x d n hn p :=
  TopPair.ofSubsetMap (𝟙 _) (fun z hz he =>
    hp ((inclusion_true_mem_actualSecondCopy_iff (hn := hn) p).mp (he ▸ hz)))

theorem pointSupportSquare (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    capLocalize x d n hn p hp ≫ firstCopyLocalPair x d n hn p =
      actualFirstCopyPair x d n hn ≫ doubleLocalize x d n hn p hp := by
  apply TopPair.hom_ext_of_fst
  rfl

private theorem actualDoubleT2 : T2Space (ActualAuxiliaryDouble x d n hn) := by
  let W := actualGC01Data x d n hn
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩ := H
  exact hT

abbrev posRange := range (inclusion (actualBoundary x d n hn) true)
abbrev avoidPoint (p : CapFilledCarrier x d n) : Set (doubleTop x d n hn) := {inclusion (actualBoundary x d n hn) true p}ᶜ
abbrev pointExc (p : CapFilledCarrier x d n) := TopPair.excisionMap (X := doubleTop x d n hn) (posRange x d n hn) (avoidPoint x d n hn p)

def localFactorIso (p : CapFilledCarrier x d n) :
    capPointPair x d n p ≅ TopPair.interPair (X := doubleTop x d n hn) (posRange x d n hn) (avoidPoint x d n hn p) :=
  TopPair.ofSubsetIso (copyRangeHomeomorph (actualBoundary x d n hn) true) (fun z => by
    change z ≠ p ↔ inclusion (actualBoundary x d n hn) true z ≠ inclusion (actualBoundary x d n hn) true p
    exact (Iff.not (inclusion_injective (actualBoundary x d n hn) true).eq_iff).symm)

theorem localFactor_eq (p : CapFilledCarrier x d n) :
    (localFactorIso x d n hn p).hom ≫ pointExc x d n hn p = firstCopyLocalPair x d n hn p := by
  apply TopPair.hom_ext_of_fst; rfl

theorem localized_cover (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    interior (posRange x d n hn) ∪ interior (avoidPoint x d n hn p) = univ := by
  let B := actualBoundary x d n hn
  letI : T2Space (ActualAuxiliaryDouble x d n hn) := actualDoubleT2 x d n hn
  have hv : IsOpen (avoidPoint x d n hn p) := isClosed_singleton.isOpen_compl
  have hi : inclusion B true p ∈ interior (posRange x d n hn) := by
    apply interior_maximal (image_subset_range ..)
      (inclusion_image_open B Bᶜ (actualBoundary_closed x d n hn).isOpen_compl (Subset.rfl) true)
    exact ⟨p,hp,rfl⟩
  rw [hv.interior_eq]; apply eq_univ_of_forall; intro z
  by_cases e : z = inclusion B true p
  · exact Or.inl (e ▸ hi)
  · exact Or.inr e

theorem firstCopyLocal_iso (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (firstCopyLocalPair x d n hn p) coeff k) := by
  let H := TopPair.singularHomologyFunctor coeff k
  haveI : IsIso (H.map (pointExc x d n hn p)) := TopPair.isIso_singularHomologyMap_excisionMap coeff _ _ (localized_cover x d n hn p hp) k
  change IsIso (H.map (firstCopyLocalPair x d n hn p))
  rw [←localFactor_eq x d n hn p,H.map_comp]
  infer_instance

#print axioms pointSupportSquare
#print axioms firstCopyLocal_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
