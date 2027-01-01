import P040SigmaAmbientThom
import P040SigmaTubeCupEvaluation
import P040SigmaRelativeCup
import P040SigmaAllCompactCap

universe uRaw36

/-! The actual ambient pairing <delta cup (a cross b), [Sigma x Sigma]>
equals <a cup b, [Sigma]> for all homogeneous pairs of total degree two.
The product class is the same specified TE06 class; delta is the excision
extension of the same independently named TE07 normalized rank-two class. -/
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
local notation "A" => supportPair (diagonalSupport Y)
local notation "Q" => TopPair.toSSetPair.obj A
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaAmbientThomCross (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val)) : RelativeCochain Q 4 :=
  relativeRationalCup A (originalSigmaAmbientThomCochain x d n raw D) (degreeTwoCross Y p a b)

theorem originalSigmaAmbientThomCross_closed (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (relQ A).d 5 4 ≫ originalSigmaAmbientThomCross x d n raw D p a b = 0 :=
  relativeRationalCup_closed A _ (originalSigmaAmbientThomCochain_closed x d n raw D)
    _ (degreeTwoCross_closed Y p a b ha hb)

theorem originalSigmaAmbientThomCross_forget_closed
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (awQChains (TopCat.of (Y × Y))).d 5 4 ≫
      relativeForget Q 4 (originalSigmaAmbientThomCross x d n raw D p a b) = 0 :=
  relativeRationalCup_forget_closed A _ (originalSigmaAmbientThomCochain_closed x d n raw D)
    _ (degreeTwoCross_closed Y p a b ha hb)

/-- Literal ordinary Kronecker evaluation on the specified TE06 product class. -/
def originalSigmaProductCupEvaluation (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) : ℂ :=
  (cocycleEvaluation 4 (relativeForget Q 4 (originalSigmaAmbientThomCross x d n raw D p a b))
    (originalSigmaAmbientThomCross_forget_closed x d n raw D p a b ha hb)).hom F.productClass

theorem originalSigmaProductCup_relative (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    originalSigmaProductCupEvaluation x d n raw F D p a b ha hb =
      (cocycleEvaluation 4 (originalSigmaAmbientThomCross x d n raw D p a b)
        (originalSigmaAmbientThomCross_closed x d n raw D p a b ha hb)).hom
      ((absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom F.productClass) := by
  erw [P040DG06Glue.absoluteRestriction_is_quotient (TopCat.of (Y × Y)) 4 (diagonalSupport Y)]
  exact (ConcreteCategory.congr_hom
    (cocycleEvaluation_natural (forgetChain A) 4 (originalSigmaAmbientThomCross x d n raw D p a b)
      (originalSigmaAmbientThomCross_closed x d n raw D p a b ha hb)
      (originalSigmaAmbientThomCross_forget_closed x d n raw D p a b ha hb)) F.productClass).symm

theorem originalSigmaAmbientThomCross_pull_closed
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    (relQ P).d 5 4 ≫ (pairChainMap (tubeToDiagonalPair Y T)).f 4 ≫
      originalSigmaAmbientThomCross x d n raw D p a b = 0 := by
  rw [←Category.assoc,←(pairChainMap (tubeToDiagonalPair Y T)).comm 5 4,Category.assoc,
    originalSigmaAmbientThomCross_closed x d n raw D p a b ha hb,comp_zero]

theorem originalSigmaAmbientThomCross_restrict_evaluation
    (F : TE06OriginalPositiveProduct x d n raw) (D : TE07OriginalNormalizedRankTwo x d n raw)
    (p : Fin 3) (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    ((pairChainMap (tubeToDiagonalPair Y T)).f 4 ≫
      originalSigmaAmbientThomCross x d n raw D p a b).hom
      (((relQ P).iCycles 4).hom (originalSigmaProductCycle x d n raw F)) =
    (originalSigmaTubeThomCross x d n raw D p a b).hom
      (((relQ P).iCycles 4).hom (originalSigmaProductCycle x d n raw F)) := by
  unfold originalSigmaAmbientThomCross
  rw [relativeRationalCup_pullback]
  obtain ⟨β,hβ⟩ := originalSigmaAmbientThom_degreeOne x d n raw D
  exact relativeRationalCup_gauge P _ D.delta β hβ (originalSigmaTubeCross x d n raw p a b)
    (originalSigmaTubeCross_closed x d n raw p a b ha hb) _
    (ConcreteCategory.congr_hom ((relQ P).iCycles_d 4 3) (originalSigmaProductCycle x d n raw F))

/-- The precise original TE12 evaluation endpoint on the actual Sigma.
The conditional TE07 inlet contains no cap or cup conclusion. -/
theorem original_TE12_call (F : TE06OriginalPositiveProduct x d n raw)
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    originalSigmaProductCupEvaluation x d n raw F D p a b ha hb =
      originalSigmaCupEvaluation x d n raw p a b ha hb := by
  have hc : (TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff 4).hom
      (((relQ P).homologyπ 4).hom (originalSigmaProductCycle x d n raw F)) =
      (absoluteRestriction (Y × Y) 4 (diagonalSupport Y)).hom F.productClass := by
    rw [originalSigmaProductCycle_class]
    exact originalSigmaTubeProductClass_ambient x d n raw F
  have he := ConcreteCategory.congr_hom
    (cocycleEvaluation_natural (pairChainMap (tubeToDiagonalPair Y T)) 4
      (originalSigmaAmbientThomCross x d n raw D p a b)
      (originalSigmaAmbientThomCross_closed x d n raw D p a b ha hb)
      (originalSigmaAmbientThomCross_pull_closed x d n raw D p a b ha hb))
    (((relQ P).homologyπ 4).hom (originalSigmaProductCycle x d n raw F))
  change (cocycleEvaluation 4 (originalSigmaAmbientThomCross x d n raw D p a b)
      (originalSigmaAmbientThomCross_closed x d n raw D p a b ha hb)).hom
      ((TopPair.singularHomologyMap (tubeToDiagonalPair Y T) coeff 4).hom
        (((relQ P).homologyπ 4).hom (originalSigmaProductCycle x d n raw F))) = _ at he
  rw [hc,cocycleEvaluation_π] at he
  exact (originalSigmaProductCup_relative x d n raw F D p a b ha hb).trans
    (he.trans ((originalSigmaAmbientThomCross_restrict_evaluation x d n raw F D p a b ha hb).trans
      (originalSigmaTubeCup_evaluation x d n raw F D p a b ha hb)))

#print axioms originalSigmaProductCup_relative
#print axioms originalSigmaAmbientThomCross_restrict_evaluation
#print axioms original_TE12_call
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
