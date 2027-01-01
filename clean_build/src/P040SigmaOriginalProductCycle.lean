import P040SigmaOriginalInputs
import P040SigmaCapClosed

universe uRaw36

/-! The independent TE06 product class is restricted and excised into
the actual original Sigma tube, then represented by a genuine relative
four-cycle and an absolute four-chain with exact quotient readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
attribute [local instance] quotientTopology

section General
variable (Y : TopCat.{0}) [T2Space Y]

def diagonalSupport : Set (Y × Y) := {q | q.1=q.2}
theorem diagonalSupport_closed : IsClosed (diagonalSupport Y) :=
  isClosed_eq continuous_fst continuous_snd

def tubeToDiagonalPair (T : Set (Y × Y)) : tubeDiagonalPair T ⟶ supportPair (diagonalSupport Y) :=
  TopPair.excisionMap (X:=TopCat.of (Y × Y)) T (diagonalSupport Y)ᶜ

def tubeToDiagonalIso (T : Set (Y × Y)) (hT : IsOpen T)
    (hdiag : diagonalSupport Y ⊆ T) (k : ℕ) :
    (relQ (tubeDiagonalPair T)).homology k ≅ supportH k (diagonalSupport Y) := by
  letI : IsIso (TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
      coeff (X:=TopCat.of (Y × Y)) hT (diagonalSupport_closed Y) hdiag k
  exact asIso (TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff k)

theorem diagonalPointSubset (p : Y) : ({(p,p)} : Set (Y × Y)) ⊆ diagonalSupport Y := by
  rintro _ rfl
  rfl

def tubePointRestriction (T : Set (Y × Y)) (p : Y) (k : ℕ) :
    (relQ (tubeDiagonalPair T)).homology k ⟶ supportH k ({(p,p)} : Set (Y × Y)) :=
  TopPair.singularHomologyMap
    (tubeToDiagonalPair Y T ≫ supportRestrictPair (diagonalPointSubset Y p)) coeff k

theorem tubePointRestriction_factor (T : Set (Y × Y)) (p : Y) (k : ℕ) :
    tubePointRestriction Y T p k =
      TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff k ≫
        supportRestrictH k (diagonalPointSubset Y p) :=
  (TopPair.singularHomologyFunctor coeff k).map_comp _ _

end General

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local notation "P" => tubeDiagonalPair T
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

theorem originalSigmaTube_diagonal_subset : diagonalSupport Y ⊆ T := by
  rintro ⟨p,q⟩ hpq
  change p=q at hpq
  subst q
  exact originalSigmaTube_diagonal x d n raw p

def originalSigmaTubeProductClass (F : TE06OriginalPositiveProduct x d n raw) :
    (relQ P).homology 4 :=
  (tubeToDiagonalIso Y T (originalSigmaTube_open x d n raw)
    (originalSigmaTube_diagonal_subset x d n raw) 4).inv.hom
    ((absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom F.productClass)

theorem originalSigmaTubeProductClass_positive
    (F : TE06OriginalPositiveProduct x d n raw) (p : Y) :
    (tubePointRestriction Y T p 4).hom (originalSigmaTubeProductClass x d n raw F) =
      primitivePointOrientation 4 PD04.literalFourClass
        (originalSigmaPositiveProductChart x d n raw)
        (originalSigmaPositiveProductChart_mem x d n raw) (p,p) := by
  let E := tubeToDiagonalIso Y T (originalSigmaTube_open x d n raw)
    (originalSigmaTube_diagonal_subset x d n raw) 4
  rw [tubePointRestriction_factor]
  change supportRestriction 4 (diagonalPointSubset Y p)
    (E.hom.hom (E.inv.hom ((absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom F.productClass))) = _
  rw [show E.hom.hom (E.inv.hom _) = _ from ConcreteCategory.congr_hom E.inv_hom_id _]
  change supportRestriction 4 (diagonalPointSubset Y p)
    (supportRestriction 4 (subset_univ (diagonalSupport Y))
      ((absoluteToUnivSupport (Y × Y) 4).hom.hom F.productClass)) = _
  rw [supportRestriction_comp]
  exact F.positive (p,p)

theorem relativeFourCycle_exists (Q : TopPair.{0}) (Z : (relQ Q).homology 4) :
    ∃ z : (relQ Q).cycles 4, ((relQ Q).homologyπ 4).hom z = Z := by
  obtain ⟨a,ha,h⟩ := HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq
    (relQ Q) 3 (by simp) Z
  exact ⟨(relQ Q).moduleCatCyclesMk a 3 (by simp) ha,h⟩

theorem absoluteFourRepresentative_exists (Q : TopPair.{0}) (z : (relQ Q).cycles 4) :
    ∃ c : (awQChains Q.right).X 4, (pairπ Q 4).hom c = ((relQ Q).iCycles 4).hom z := by
  letI := pairπ_epi Q 4
  exact (ModuleCat.epi_iff_surjective (pairπ Q 4)).mp inferInstance _

def originalSigmaProductCycle (F : TE06OriginalPositiveProduct x d n raw) : (relQ P).cycles 4 :=
  Classical.choose (relativeFourCycle_exists P (originalSigmaTubeProductClass x d n raw F))

theorem originalSigmaProductCycle_class (F : TE06OriginalPositiveProduct x d n raw) :
    ((relQ P).homologyπ 4).hom (originalSigmaProductCycle x d n raw F) =
      originalSigmaTubeProductClass x d n raw F :=
  Classical.choose_spec (relativeFourCycle_exists P (originalSigmaTubeProductClass x d n raw F))

def originalSigmaProductRepresentative (F : TE06OriginalPositiveProduct x d n raw) :
    (awQChains (TopCat.of T)).X 4 :=
  Classical.choose (absoluteFourRepresentative_exists P (originalSigmaProductCycle x d n raw F))

theorem originalSigmaProductRepresentative_readback (F : TE06OriginalPositiveProduct x d n raw) :
    (pairπ P 4).hom (originalSigmaProductRepresentative x d n raw F) =
      ((relQ P).iCycles 4).hom (originalSigmaProductCycle x d n raw F) :=
  Classical.choose_spec (absoluteFourRepresentative_exists P (originalSigmaProductCycle x d n raw F))

def originalSigmaCap (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) : (awQChains (TopCat.of T)).X 2 :=
  (rationalAWChains (TopCat.of T) 2 2 (pairπ P 2 ≫ D.delta)).hom
    (originalSigmaProductRepresentative x d n raw F)

theorem originalSigmaCap_closed (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) :
    ((awQChains (TopCat.of T)).d 2 1).hom (originalSigmaCap x d n raw F D) = 0 :=
  P040SigmaModel.relativeThomCap_closed P D.delta D.closed
    (originalSigmaProductCycle x d n raw F) (originalSigmaProductRepresentative x d n raw F)
    (originalSigmaProductRepresentative_readback x d n raw F)

#print axioms originalSigmaTubeProductClass_positive
#print axioms originalSigmaProductRepresentative_readback
#print axioms originalSigmaCap_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
