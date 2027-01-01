import P040OriginalProjectionNormalization
import P040OriginalCompactProductFamily

universe uRaw36

/-! An independently selected actual whole-diagonal PD05 family, whose
restrictions can be compared with every compact supported family. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG06Glue PD05
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local notation "T" => originalTube x d n hn raw
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

abbrev OriginalGlobalProductFamily :=
  PositiveCompactProductFamily (TopCat.of (Y × Y)) (originalDiagonal x d n hn) T
    (originalProductOrientation x d n hn)

def originalGlobalProductFamily : OriginalGlobalProductFamily x d n hn raw :=
  Classical.choice (by
    obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalPositiveSupportFamily x d n hn raw
      (originalDiagonal x d n hn) T (originalDiagonal_compact x d n hn)
      (originalTube_open x d n hn raw) (originalTube_diagonal_subset x d n hn raw)
    exact ⟨⟨L,cov,hL,sub,h9,h8,z,hz⟩⟩)

def OriginalGlobalProductFamily.atCompact
    (F : OriginalGlobalProductFamily x d n hn raw) (C : Set Y) :
    OriginalCompactProductFamily x d n hn raw C where
  carrier := F.carrier
  covers := by
    rintro q ⟨p,_,rfl⟩
    exact F.covers rfl
  compact := F.compact
  inside := F.inside
  higher_unique := F.higher_unique
  point_separates := F.point_separates
  fundamental := F.fundamental
  positive := F.positive

def globalFamilyTubeClass (F : OriginalGlobalProductFamily x d n hn raw) :
    (relQ (tubeDiagonalPair T)).homology 8 :=
  (tubeToDiagonalIso x d n hn T (originalTube_open x d n hn raw)
    (originalTube_diagonal_subset x d n hn raw)).inv.hom
      (supportRestriction 8 (F.covers.trans interior_subset) F.fundamental)

theorem globalFamilyTubeClass_ambient (F : OriginalGlobalProductFamily x d n hn raw) :
    (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom
      (globalFamilyTubeClass x d n hn raw F) =
        supportRestriction 8 (F.covers.trans interior_subset) F.fundamental :=
  ConcreteCategory.congr_hom
    (tubeToDiagonalIso x d n hn T (originalTube_open x d n hn raw)
      (originalTube_diagonal_subset x d n hn raw)).inv_hom_id _

theorem globalFamilyTubeClass_positive (F : OriginalGlobalProductFamily x d n hn raw) :
    OriginalPositiveProductClass x d n hn T (globalFamilyTubeClass x d n hn raw F) := by
  refine ⟨fun p => ?_⟩
  rw [tubePointRestriction_factor]
  change supportRestriction 8 _
    ((TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom
      (globalFamilyTubeClass x d n hn raw F)) = _
  rw [globalFamilyTubeClass_ambient]
  exact (restricted_positiveReadback 8 (originalProductOrientation x d n hn)
    (F.covers.trans interior_subset) F.positive) ⟨(p,p),rfl⟩

def globalFamilyCycle (F : OriginalGlobalProductFamily x d n hn raw) :
    (relQ (tubeDiagonalPair T)).cycles 8 :=
  Classical.choose (homologyCycle_exists (tubeDiagonalPair T) (globalFamilyTubeClass x d n hn raw F))

theorem globalFamilyCycle_class (F : OriginalGlobalProductFamily x d n hn raw) :
    ((relQ (tubeDiagonalPair T)).homologyπ 8).hom (globalFamilyCycle x d n hn raw F) =
      globalFamilyTubeClass x d n hn raw F :=
  Classical.choose_spec (homologyCycle_exists (tubeDiagonalPair T) (globalFamilyTubeClass x d n hn raw F))

def globalFamilyRepresentative (F : OriginalGlobalProductFamily x d n hn raw) :
    (awQChains (TopCat.of T)).X 8 :=
  Classical.choose (absoluteRepresentative_exists (tubeDiagonalPair T) (globalFamilyCycle x d n hn raw F))

theorem globalFamilyRepresentative_readback (F : OriginalGlobalProductFamily x d n hn raw) :
    (pairπ (tubeDiagonalPair T) 8).hom (globalFamilyRepresentative x d n hn raw F) =
      ((relQ (tubeDiagonalPair T)).iCycles 8).hom (globalFamilyCycle x d n hn raw F) :=
  Classical.choose_spec (absoluteRepresentative_exists (tubeDiagonalPair T) (globalFamilyCycle x d n hn raw F))

theorem originalProjectionNormalization_of_positive
    (z : (relQ (tubeDiagonalPair T)).cycles 8) (c : (awQChains (TopCat.of T)).X 8)
    (read : (pairπ (tubeDiagonalPair T) 8).hom c = ((relQ (tubeDiagonalPair T)).iCycles 8).hom z)
    (positive : OriginalPositiveProductClass x d n hn T (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z)) :
    projectedRelativeCapClass Y (originalTubeThomCochain x d n hn raw)
      (originalTubeThomCochain_closed x d n hn raw) z c read =
        PD11.originalDoubleFundamentalClass x d n hn := by
  apply originalDouble_homology4_ext x d n hn
  intro p
  have h := projectedRelativeCap_point_readback Y (originalPositiveChart x d n hn)
    (originalPositiveChart_mem x d n hn) (originalTubeBoxGeometry x d n hn raw)
    (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)
    z c read (originalTube_open x d n hn raw) p (originalTube_diagonal x d n hn raw p)
    (positive.original_mu8 p) (by
      let G := (originalTubeBoxGeometry x d n hn raw).normalFiberGeometry Y
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn)
      exact (congrArg (TopPair.singularCohomologyMap (originalNormalFiberPair x d n hn G p) 4).hom
        (originalTubeThomCochain_class x d n hn raw)).trans (originalNormalFiber_class x d n hn raw G p))
  exact h.trans ((originalPositiveChart_same_fundamental x d n hn) ⟨p,mem_univ p⟩).symm

theorem globalFamilyProjection_normalization (F : OriginalGlobalProductFamily x d n hn raw) :
    projectedRelativeCapClass Y (originalTubeThomCochain x d n hn raw)
      (originalTubeThomCochain_closed x d n hn raw)
      (globalFamilyCycle x d n hn raw F) (globalFamilyRepresentative x d n hn raw F)
      (globalFamilyRepresentative_readback x d n hn raw F) =
        PD11.originalDoubleFundamentalClass x d n hn := by
  apply originalProjectionNormalization_of_positive
  rw [globalFamilyCycle_class]
  exact globalFamilyTubeClass_positive x d n hn raw F

#print axioms originalGlobalProductFamily
#print axioms globalFamilyTubeClass_positive
#print axioms globalFamilyProjection_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
