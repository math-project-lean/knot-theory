import P040SigmaCompactProductFamily
import P040SigmaProjectedCapSupportReadback
import P040SigmaOriginalProjection
import P040CompactTubeExcision

universe uRaw36

/-! Every original compact support on actual GP03 Sigma has the computed
rank-two Thom cap, using the same TE06 positive product class and the same
named TE07 class. The finite family and all its representatives may vary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
open P040DG06Product P040DG06 P040DG06Glue PD03Reentry1024
attribute [local instance] quotientTopology

section General
variable (Y : TopCat.{0}) [T2Space Y]

theorem compactDiagonal_subset_diagonal (C : Set Y) : compactDiagonal C ⊆ diagonalSupport Y := by
  rintro _ ⟨p,_,rfl⟩
  rfl

theorem tubeCompactSupportAmbient_factor (T : Set (Y × Y)) (C : Set Y) :
    tubeRelativeToSupport Y T C ≫ tubeSupportAmbient Y T C =
      tubeToDiagonalPair Y T ≫ supportRestrictPair (compactDiagonal_subset_diagonal Y C) := by
  apply TopPair.hom_ext_of_fst
  rfl
end General

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

theorem OriginalCompactProductFamily.TE06_readback (C : Set Y)
    (F : OriginalCompactProductFamily x d n raw C)
    (G : TE06OriginalPositiveProduct x d n raw) :
    F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) =
      (absoluteRestriction (Y × Y) 4 (compactDiagonal C)).hom G.productClass := by
  let z := (absoluteToUnivSupport (Y × Y) 4).hom.hom G.productClass
  have hz : positiveReadback (X:=Y × Y) 4 (originalSigmaProductOrientation x d n raw)
      (K:=univ) z := fun p => G.positive p.val
  have hr := restricted_positiveReadback 4 (originalSigmaProductOrientation x d n raw)
    (subset_univ F.carrier) hz
  have he : F.fundamental = supportRestriction 4 (subset_univ F.carrier) z :=
    F.point_separates _ _ (fun p => (F.positive p).trans (hr p).symm)
  change supportRestriction 4 (F.covers.trans interior_subset) F.fundamental =
    supportRestriction 4 (subset_univ (compactDiagonal C)) z
  rw [he,supportRestriction_comp]

def compactFamilyTubeClass (C : Set Y) (hC : IsCompact C) (F : OriginalCompactProductFamily x d n raw C) :
    (relQ (tubeFullSupportPair Y T C)).homology 4 :=
  (tubeSupportIso Y T C (originalSigmaTube_open x d n raw) hC
    (compactDiagonal_inside_tube x d n raw C) 4).inv.hom
    (F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C))

theorem compactFamilyTubeClass_ambient (C : Set Y) (hC : IsCompact C) (F : OriginalCompactProductFamily x d n raw C) :
    (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 4).hom
      (compactFamilyTubeClass x d n raw C hC F) =
        F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) :=
  ConcreteCategory.congr_hom
    (tubeSupportIso Y T C (originalSigmaTube_open x d n raw) hC
      (compactDiagonal_inside_tube x d n raw C) 4).inv_hom_id _

theorem originalSigmaTubeProductClass_ambient (G : TE06OriginalPositiveProduct x d n raw) :
    (TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff 4).hom
      (originalSigmaTubeProductClass x d n raw G) =
        (absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom G.productClass :=
  ConcreteCategory.congr_hom
    (tubeToDiagonalIso Y T (originalSigmaTube_open x d n raw)
      (originalSigmaTube_diagonal_subset x d n raw) 4).inv_hom_id _

theorem originalSigmaTubeProductClass_restrict (C : Set Y) (hC : IsCompact C)
    (G : TE06OriginalPositiveProduct x d n raw)
    (F : OriginalCompactProductFamily x d n raw C) :
    (TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 4).hom
      (originalSigmaTubeProductClass x d n raw G) =
        compactFamilyTubeClass x d n raw C hC F := by
  letI := tubeSupportAmbient_isIso Y T C (originalSigmaTube_open x d n raw) hC
    (compactDiagonal_inside_tube x d n raw C) 4
  apply (ModuleCat.mono_iff_injective
    (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 4)).mp inferInstance
  have h := congrArg (TopPair.singularHomologyFunctor coeff 4).map
    (tubeCompactSupportAmbient_factor Y T C)
  rw [Functor.map_comp,Functor.map_comp] at h
  have hv := ConcreteCategory.congr_hom h (originalSigmaTubeProductClass x d n raw G)
  change (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 4).hom
    ((TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 4).hom
      (originalSigmaTubeProductClass x d n raw G)) =
    supportRestriction 4 (compactDiagonal_subset_diagonal Y C)
      ((TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff 4).hom
        (originalSigmaTubeProductClass x d n raw G)) at hv
  rw [originalSigmaTubeProductClass_ambient] at hv
  have he : supportRestriction 4 (compactDiagonal_subset_diagonal Y C)
      ((absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom G.productClass) =
      (absoluteRestriction (Y × Y) 4 (compactDiagonal C)).hom G.productClass := by
    change supportRestriction 4 _ (supportRestriction 4 _ _) = supportRestriction 4 _ _
    rw [supportRestriction_comp]
  exact hv.trans (he.trans ((OriginalCompactProductFamily.TE06_readback x d n raw C F G).symm.trans
    (compactFamilyTubeClass_ambient x d n raw C hC F).symm))

def originalSigmaCompactCapMap (C : Set Y) (hC : IsCompact C) (D : TE07OriginalNormalizedRankTwo x d n raw) :
    (relQ (tubeFullSupportPair Y T C)).homology 4 →ₗ[ℚ] supportH (X:=Y) 2 C :=
  (TopPair.singularHomologyMap (tubeFirstSupportPair Y T C) coeff 2).hom.comp
    (publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeBaseSupport Y T C)ᶜ
      SC20.actual PD01Data.actual PD02Data.actual 2 D.delta D.closed (tubeOffDiagonal_open Y T)
      (tubeBaseSupport_closed Y T C hC.isClosed).isOpen_compl 2).hom

/-- The genuine rank-two DG06 formula on every original compact support. -/
theorem originalSigmaCompactThomCap_normalization (C : Set Y) (hC : IsCompact C)
    (G : TE06OriginalPositiveProduct x d n raw) (D : TE07OriginalNormalizedRankTwo x d n raw)
    (F : OriginalCompactProductFamily x d n raw C) :
    originalSigmaCompactCapMap x d n raw C hC D (compactFamilyTubeClass x d n raw C hC F) =
      (absoluteRestriction Y 2 C).hom (originalSigmaFundamentalClass x d n raw) := by
  let f := originalSigmaCompactCapMap x d n raw C hC D
  have hr := originalSigmaTubeProductClass_restrict x d n raw C hC G F
  have hc := congrArg (fun v : (relQ (tubeDiagonalPair T)).homology 4 =>
    f ((TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 4).hom v))
      (originalSigmaProductCycle_class x d n raw G)
  have hcap := P040SigmaGlue.projectedRelativeCap_support_readback Y T D.delta D.closed
    (originalSigmaProductCycle x d n raw G) (originalSigmaProductRepresentative x d n raw G)
    (originalSigmaProductRepresentative_readback x d n raw G) C hC.isClosed
  have hn := congrArg (absoluteRestriction Y 2 C).hom
    (originalSigmaProjection_normalization x d n raw G D)
  exact (congrArg f hr).symm.trans (hc.symm.trans (hcap.trans hn))

theorem originalSigmaAllCompactThomCap (C : Set Y) (hC : IsCompact C)
    (D : TE07OriginalNormalizedRankTwo x d n raw) :
    originalSigmaCompactCapMap x d n raw C hC D
      (compactFamilyTubeClass x d n raw C hC (originalCompactProductFamily x d n raw C hC)) =
      (absoluteRestriction Y 2 C).hom (originalSigmaFundamentalClass x d n raw) :=
  originalSigmaCompactThomCap_normalization x d n raw C hC
    (originalTE06PositiveProduct x d n raw) D _

#print axioms OriginalCompactProductFamily.TE06_readback
#print axioms originalSigmaTubeProductClass_restrict
#print axioms originalSigmaCompactThomCap_normalization
#print axioms originalSigmaAllCompactThomCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
