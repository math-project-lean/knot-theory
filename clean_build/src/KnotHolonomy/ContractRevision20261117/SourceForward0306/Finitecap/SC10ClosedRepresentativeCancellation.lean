import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10RelativeWedgeTraceZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10FilledLeibnizClosedSlots
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10FilledConjugationD
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10OriginalFilledFirstIntegral
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC09
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "F" => OmegaF x d n hn
local notation "TF" => (actualSC09 x d n hn).TF
local notation "D" => dFilled x d n hn

theorem filledFirstProduct_leftExact_trace_zero (i : Fin 4) (a : Erel x d n hn i.val)
    (b : F (3-i.val)) (hb : D (3-i.val) b = 0) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact TF (originalFilledFirstProduct x d n hn i.succ (D i.val a.val)
      (leftExactReindex IF i b)) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let A := smoothFirstConj IF i.val a.val
  have h := filledClosedRight_leibniz IF i A b hb
  change _ = filledWedgeFour IF i.succ (nativeD IF i.val (smoothFirstConj IF i.val a.val))
    (leftExactReindex IF i b) at h
  rw [nativeD_smoothFirstConj IF i.val a.val] at h
  have H := firstRelativeProductThree_cancellation x d n hn i a b
  exact (congrArg (fun u : F 4 => TF u) h.symm).trans H

theorem filledFirstProduct_rightExact_trace_zero (i : Fin 4) (a : Erel x d n hn i.val)
    (b : F (3-i.val)) (ha : D i.val a.val = 0) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact TF (originalFilledFirstProduct x d n hn i.castSucc a.val
      (rightExactReindex IF i (D (3-i.val) b))) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let A := smoothFirstConj IF i.val a.val
  have hA : nativeD IF i.val A = 0 := by
    change nativeD IF i.val (smoothFirstConj IF i.val a.val) = _
    rw [nativeD_smoothFirstConj IF i.val a.val]
    change smoothFirstConj IF (i.val+1) (D i.val a.val) = _
    rw [ha]
    apply Subtype.ext
    funext p
    exact smoothFirstConj_zero_at IF (i.val+1) (0 : F (i.val+1)) p rfl
  have h := filledClosedLeft_leibniz IF i A b hA
  let product := originalFilledFirstProduct x d n hn i.castSucc a.val
    (rightExactReindex IF i (D (3-i.val) b))
  have hc : TF (((-1 : ℂ)^i.val) • product) = 0 :=
    (congrArg (fun u : F 4 => TF u) h.symm).trans (firstRelativeProductThree_cancellation x d n hn i a b)
  have H : (-1 : ℂ)^i.val * TF product = 0 := by
    rw [map_smul] at hc
    exact hc
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms filledFirstProduct_leftExact_trace_zero
#print axioms filledFirstProduct_rightExact_trace_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
