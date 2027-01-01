import P040SigmaAmbientCupEvaluation

universe uRaw36

/-! The narrow original TE12 receiving call, quantified over all actual
homogeneous natural-number degrees whose sum is two. Only the named TE07
normalized class and independently fixed TE06 product class are inputs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 SC20Actual SC22 SC24
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "S" => TopCat.toSSet.obj (sigmaTop x d n raw)

def originalSigmaProductCupEvaluationDegrees
    (F : TE06OriginalPositiveProduct x d n raw) (D : TE07OriginalNormalizedRankTwo x d n raw)
    (p q : ℕ) (total : p+q=2) (a : Cochain S p) (b : Cochain S q)
    (ha : cochainD S p a = 0) (hb : cochainD S q b = 0) : ℂ := by
  have hq : q=2-p := by omega
  subst q
  exact originalSigmaProductCupEvaluation x d n raw F D ⟨p,by omega⟩ a b ha hb

def originalSigmaCupEvaluationDegrees
    (p q : ℕ) (total : p+q=2) (a : Cochain S p) (b : Cochain S q)
    (ha : cochainD S p a = 0) (hb : cochainD S q b = 0) : ℂ := by
  have hq : q=2-p := by omega
  subst q
  exact originalSigmaCupEvaluation x d n raw ⟨p,by omega⟩ a b ha hb

/-- Exact actual-surface endpoint: <delta cup (a cross b),[Sigma x Sigma]>
= <a cup b,[Sigma]>, in every homogeneous degree pair with p+q=2. -/
theorem original_TE12_call_all_degrees
    (F : TE06OriginalPositiveProduct x d n raw) (D : TE07OriginalNormalizedRankTwo x d n raw)
    (p q : ℕ) (total : p+q=2) (a : Cochain S p) (b : Cochain S q)
    (ha : cochainD S p a = 0) (hb : cochainD S q b = 0) :
    originalSigmaProductCupEvaluationDegrees x d n raw F D p q total a b ha hb =
      originalSigmaCupEvaluationDegrees x d n raw p q total a b ha hb := by
  have hq : q=2-p := by omega
  subst q
  exact original_TE12_call x d n raw F D ⟨p,by omega⟩ a b ha hb

/-- The canonical TE06 product supplied from the actual positive finite
support family feeds exactly the same receiver. -/
theorem original_TE12_canonical_call_all_degrees
    (D : TE07OriginalNormalizedRankTwo x d n raw)
    (p q : ℕ) (total : p+q=2) (a : Cochain S p) (b : Cochain S q)
    (ha : cochainD S p a = 0) (hb : cochainD S q b = 0) :
    originalSigmaProductCupEvaluationDegrees x d n raw (originalTE06PositiveProduct x d n raw)
      D p q total a b ha hb = originalSigmaCupEvaluationDegrees x d n raw p q total a b ha hb :=
  original_TE12_call_all_degrees x d n raw (originalTE06PositiveProduct x d n raw)
    D p q total a b ha hb

#print axioms original_TE12_call_all_degrees
#print axioms original_TE12_canonical_call_all_degrees
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
