import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualCoordinateLocalClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalLocalClassReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01 RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev chartExc (p : CapFilledCarrier x d n) := TopPair.excisionMap (X := capTop x d n) (capChartDomain x d n hn p) ({p}ᶜ)

def chartFactor (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    nativeLocalPointPair x d n hn p hp ≅ TopPair.interPair (X := capTop x d n) (capChartDomain x d n hn p) ({p}ᶜ) :=
  TopPair.ofSubsetIso (actualInteriorChartHomeomorph x d n hn p).symm (fun z => by
    let E := actualInteriorChartHomeomorph x d n hn p
    let c := cpPt x d n hn p hp
    change z ≠ E c ↔ (E.symm z).val ≠ p
    constructor
    · intro hz h; apply hz; apply E.symm.injective
      rw [Homeomorph.symm_apply_apply]; exact Subtype.ext h
    · rintro hz h; apply hz
      rw [h,E.symm_apply_apply])

theorem chartFactor_eq (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    (chartFactor x d n hn p hp).hom ≫ chartExc x d n hn p = coordCapLocalMap x d n hn p hp := by
  apply TopPair.hom_ext_of_fst; rfl

theorem chartComplement_cover (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    interior (capChartDomain x d n hn p) ∪ interior ({p}ᶜ) = univ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  have h1 : IsOpen (capChartDomain x d n hn p) :=
    (chartAt (EuclideanHalfSpace 4) p).open_source.inter (actualBoundary_closed x d n hn).isOpen_compl
  have h2 : IsOpen ({p}ᶜ : Set (CapFilledCarrier x d n)) := isClosed_singleton.isOpen_compl
  rw [h1.interior_eq,h2.interior_eq]; apply eq_univ_of_forall; intro z
  by_cases h : z = p
  · exact Or.inl (h ▸ (cpPt x d n hn p hp).property)
  · exact Or.inr h

theorem coordCapLocal_iso (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (coordCapLocalMap x d n hn p hp) coeff k) := by
  let H := TopPair.singularHomologyFunctor coeff k
  haveI : IsIso (H.map (chartExc x d n hn p)) :=
    TopPair.isIso_singularHomologyMap_excisionMap coeff _ _ (chartComplement_cover x d n hn p hp) k
  change IsIso (H.map (coordCapLocalMap x d n hn p hp))
  rw [←chartFactor_eq x d n hn p hp,H.map_comp]
  infer_instance

theorem coordDoubleLocal_iso (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (coordDoubleLocalMap x d n hn p hp) coeff k) := by
  let H := TopPair.singularHomologyFunctor coeff k
  letI : IsIso (H.map (coordCapLocalMap x d n hn p hp)) := coordCapLocal_iso x d n hn p hp k
  letI : IsIso (H.map (firstCopyLocalPair x d n hn p)) := firstCopyLocal_iso x d n hn p hp k
  change IsIso (H.map (coordCapLocalMap x d n hn p hp ≫ firstCopyLocalPair x d n hn p))
  rw [H.map_comp]; infer_instance

#print axioms coordCapLocal_iso
#print axioms coordDoubleLocal_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
