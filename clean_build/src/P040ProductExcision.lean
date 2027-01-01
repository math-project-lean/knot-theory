import P040ProductPositiveSupport

universe uRaw36

/-! Restriction and actual open-tube excision of the independent positive
product support class. No Thom cochain appears in this construction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 DG01 DG01.RationalCap DG07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Y" => doubleTop x d n hn
local instance : CompactSpace Y := actualAuxiliaryDouble_compact x d n hn
local instance : T2Space Y := actualAuxiliaryDouble_hausdorff x d n hn

def originalDiagonal : Set (Y × Y) := {p | p.1 = p.2}

theorem originalDiagonal_closed : IsClosed (originalDiagonal x d n hn) :=
  isClosed_eq continuous_fst continuous_snd

theorem originalDiagonal_compact : IsCompact (originalDiagonal x d n hn) :=
  (originalDiagonal_closed x d n hn).isCompact

def tubeToDiagonalPair (T : Set (Y × Y)) :
    originalProductDiagonalPair x d n hn T ⟶ PD05.supportPair (originalDiagonal x d n hn) :=
  TopPair.excisionMap (X := TopCat.of (Y × Y)) T (originalDiagonal x d n hn)ᶜ

theorem tubeToDiagonal_isIso (T : Set (Y × Y)) (hT : IsOpen T)
    (hdiag : originalDiagonal x d n hn ⊆ T) :
    IsIso (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8) :=
  TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    coeff (X := TopCat.of (Y × Y)) hT (originalDiagonal_closed x d n hn) hdiag 8

def tubeToDiagonalIso (T : Set (Y × Y)) (hT : IsOpen T)
    (hdiag : originalDiagonal x d n hn ⊆ T) :
    (relQ (originalProductDiagonalPair x d n hn T)).homology 8 ≅
      PD05.supportH 8 (originalDiagonal x d n hn) := by
  letI := tubeToDiagonal_isIso x d n hn T hT hdiag
  exact asIso (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8)

theorem tubePointRestriction_factor (T : Set (Y × Y)) (p : Y) :
    originalProductPointRestriction x d n hn T p =
      (PD05.supportRestriction 8 (show ({(p,p)} : Set (Y × Y)) ⊆ originalDiagonal x d n hn by
        intro q hq
        rcases mem_singleton_iff.mp hq with rfl
        rfl)).comp
      (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom := by
  let h : ({(p,p)} : Set (Y × Y)) ⊆ originalDiagonal x d n hn := by
    intro q hq
    rcases mem_singleton_iff.mp hq with rfl
    rfl
  let F := TopPair.singularHomologyFunctor coeff 8
  have e : tubeToDiagonalPair x d n hn T ≫ PD05.supportRestrictPair h =
      subsetMap (originalProductPointInclusion x d n hn T)
        (originalProductPointInclusion_maps x d n hn T p) := by ext <;> rfl
  exact congrArg (fun f => f.hom) ((congrArg F.map e).symm.trans (F.map_comp _ _))

theorem originalPositiveProductClass_exists
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : originalDiagonal x d n hn ⊆ T) :
    ∃ Z : (relQ (originalProductDiagonalPair x d n hn T)).homology 8,
      OriginalPositiveProductClass x d n hn T Z := by
  classical
  obtain ⟨L,hi,hL,hLT,h9,h8,z,hz⟩ := originalPositiveSupportFamily x d n hn raw
    (originalDiagonal x d n hn) T (originalDiagonal_compact x d n hn) hT hdiag
  let hdl : originalDiagonal x d n hn ⊆ L := hi.trans interior_subset
  let a := PD05.supportRestriction 8 hdl z
  have ha := PD05.restricted_positiveReadback 8 _ hdl hz
  let E := tubeToDiagonalIso x d n hn T hT hdiag
  refine ⟨E.inv.hom a, ⟨?_⟩⟩
  intro p
  rw [tubePointRestriction_factor]
  change PD05.supportRestriction 8 _ (E.hom.hom (E.inv.hom a)) = _
  rw [show E.hom.hom (E.inv.hom a) = a from ConcreteCategory.congr_hom E.inv_hom_id a]
  exact ha ⟨(p,p),rfl⟩

#print axioms tubeToDiagonal_isIso
#print axioms tubePointRestriction_factor
#print axioms originalPositiveProductClass_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
