import P040SigmaCupAlgebra
import P040SigmaOriginalProjection

universe uRaw36

/-! The literal named TE07 cocycle, actual TE06 relative product cycle,
and the same original tube give the actual cup pairing in every degree. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
open SC20Actual SC22 SC24 P040SigmaCup P040DG11
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local notation "S" => TopCat.toSSet.obj Y
local notation "P" => tubeDiagonalPair T
local notation "Q" => TopPair.toSSetPair.obj P
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaTubeCross (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val)) : Cochain (Q).right 2 :=
  cochainPullback (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y)))) 2
    (degreeTwoCross Y p a b)

theorem originalSigmaTubeCross_closed (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    cochainD (Q).right 2 (originalSigmaTubeCross x d n raw p a b) = 0 :=
  cochainPullback_closed _ 2 _ (degreeTwoCross_closed Y p a b ha hb)

def originalSigmaThomValue (D : TE07OriginalNormalizedRankTwo x d n raw) :
    RelativeCochain Q 2 := D.delta ≫ PD12.originalRationalValueCast

theorem originalSigmaThomValue_closed (D : TE07OriginalNormalizedRankTwo x d n raw) :
    ((Q).chainComplex rationalCoeff).d 3 2 ≫ originalSigmaThomValue x d n raw D = 0 := by
  change (relQ P).d 3 2 ≫ D.delta ≫ PD12.originalRationalValueCast = 0
  have hd : (relQ P).d 3 2 ≫ D.delta = 0 := D.closed
  simpa only [Category.assoc,zero_comp] using
    congrArg (fun v : (relQ P).X 3 ⟶ coeff => v ≫ PD12.originalRationalValueCast) hd

def originalSigmaTubeThomCross (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val)) : RelativeCochain Q 4 :=
  relativeAWCup Q 2 2 (originalSigmaThomValue x d n raw D)
    (originalSigmaTubeCross x d n raw p a b)

theorem originalSigmaTubeThomCross_closed (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    ((Q).chainComplex rationalCoeff).d 5 4 ≫ originalSigmaTubeThomCross x d n raw D p a b = 0 :=
  finiteRelativeCup_closed Q 2 2 _ _ (originalSigmaThomValue_closed x d n raw D)
    (originalSigmaTubeCross_closed x d n raw p a b ha hb)

def originalSigmaCupEvaluation (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) : ℂ :=
  (cocycleEvaluation 2 (degreeTwoCup S p a b) (degreeTwoCup_closed S p a b ha hb)).hom
    (originalSigmaFundamentalClass x d n raw)

theorem originalSigmaProjection_cup (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (cochainPullback (TopCat.toSSet.map (tubeFirst T)) 2 (degreeTwoCup S p a b)).hom
      (originalSigmaCap x d n raw F D) = originalSigmaCupEvaluation x d n raw p a b ha hb := by
  let z := P040SigmaGlue.relativeCapCycle (TopCat.of T) (P040DG06Glue.tubeOffDiagonal Y T)
    D.delta D.closed (originalSigmaProductCycle x d n raw F)
    (originalSigmaProductRepresentative x d n raw F)
    (originalSigmaProductRepresentative_readback x d n raw F)
  have h := ConcreteCategory.congr_hom
    (cocycleEvaluation_natural (qPush (tubeFirst T)) 2 (degreeTwoCup S p a b)
      (degreeTwoCup_closed S p a b ha hb)
      (cochainPullback_closed _ 2 _ (degreeTwoCup_closed S p a b ha hb)))
    (((awQChains (TopCat.of T)).homologyπ 2).hom z)
  change (cocycleEvaluation 2 (degreeTwoCup S p a b) (degreeTwoCup_closed S p a b ha hb)).hom
      (originalSigmaProjectedCapClass x d n raw F D) = _ at h
  rw [originalSigmaProjection_normalization,cocycleEvaluation_π] at h
  have hcap : ((awQChains (TopCat.of T)).iCycles 2).hom z = originalSigmaCap x d n raw F D := by
    simp only [z,P040SigmaGlue.relativeCapCycle,HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  calc
    _ = ((qPush (tubeFirst T)).f 2 ≫ degreeTwoCup S p a b).hom
        (((awQChains (TopCat.of T)).iCycles 2).hom z) := by
      rw [hcap]
      rfl
    _ = _ := h.symm

theorem originalSigmaCross_on_cap (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (originalSigmaTubeCross x d n raw p a b).hom (originalSigmaCap x d n raw F D) =
      originalSigmaCupEvaluation x d n raw p a b ha hb := by
  have he : TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y)) = pairMap (tubeFirst T) (tubeSecond T) := by
    ext z <;> rfl
  unfold originalSigmaTubeCross
  rw [he,degreeTwoCross_pair_pullback]
  erw [←degreeTwoCupPullbacks_homotopy_on_cycle (originalSigmaProjectionHomotopy x d n raw)
    p a b ha hb (originalSigmaCap x d n raw F D) (originalSigmaCap_closed x d n raw F D)]
  erw [←degreeTwoCup_natural]
  exact originalSigmaProjection_cup x d n raw F D p a b ha hb

theorem originalSigmaTubeThomCross_on_product (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val)) :
    (originalSigmaTubeThomCross x d n raw D p a b).hom
      (((relQ P).iCycles 4).hom (originalSigmaProductCycle x d n raw F)) =
    (originalSigmaTubeCross x d n raw p a b).hom (originalSigmaCap x d n raw F D) := by
  rw [←originalSigmaProductRepresentative_readback]
  change (relativeForget Q 4 (relativeAWCup Q 2 2 _ _)).hom
    (originalSigmaProductRepresentative x d n raw F) = _
  erw [relativeAWCup_forget]
  exact rationalAW_complexCup_evaluation (TopCat.of T) 2 2 (pairπ P 2 ≫ D.delta)
    (originalSigmaTubeCross x d n raw p a b) (originalSigmaProductRepresentative x d n raw F)

theorem originalSigmaTubeCup_evaluation (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (originalSigmaTubeThomCross x d n raw D p a b).hom
      (((relQ P).iCycles 4).hom (originalSigmaProductCycle x d n raw F)) =
      originalSigmaCupEvaluation x d n raw p a b ha hb :=
  (originalSigmaTubeThomCross_on_product x d n raw F D p a b).trans
    (originalSigmaCross_on_cap x d n raw F D p a b ha hb)

#print axioms originalSigmaProjection_cup
#print axioms originalSigmaTubeThomCross_on_product
#print axioms originalSigmaTubeCup_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
