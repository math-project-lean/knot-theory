import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10OriginalFilledFirstIntegral
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeWedgeNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeWedgeZeros
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualZeroExtension
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC02 SC03 SC04 SC08 SC09 GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "F" => OmegaF x d n hn
local notation "K" => OmegaC x d n hn
local notation "R" => filledInteriorRestriction x d n hn

/-- The representative restriction is not merely a quotient equality:
it is exactly the previously checked first-slot wedge and conjugation. -/
theorem filledFirstProduct_restrict (i : Fin 5) (a : F i.val) (b : F (4-i.val)) :
    R 4 (originalFilledFirstProduct x d n hn i a b) =
      firstPairingWedge₄ x d n hn i (retainedConj x d n hn i.val (R i.val a))
        (R (4-i.val) b) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let h := capInterior_inclusion_smooth x d n hn
  let PB := nativeSmoothPullback IF IM h
  let Ret := toRetainedOrdinary x d n hn
  change Ret 4 (PB 4 (filledWedgeFour IF i (smoothFirstConj IF i.val a) b)) = _
  rw [nativePullback_filledWedgeFour IF IM h, nativePullback_smoothFirstConj IF IM h]
  apply Subtype.ext
  funext p
  fin_cases i <;> rfl

theorem originalFilledFirstValue_Z (i : Fin 5) (a : K i.val) (b : F (4-i.val)) :
    originalFilledFirstValue x d n hn i (zeroExtendRelative x d n hn i.val a) b =
      originalMixedScale n * (actualSC02 x d n hn).Tplus
        (compactWedge₄ x d n hn i (mixedCompactConjForm x d n hn i.val a) (R (4-i.val) b)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let Z := zeroExtendRelative x d n hn i.val a
  let A := originalFilledFirstProduct x d n hn i Z.val b
  let c := compactWedge₄ x d n hn i (mixedCompactConjForm x d n hn i.val a) (R (4-i.val) b)
  obtain ⟨S,hS,hSM,hz⟩ := zeroExtend_hasCompactInteriorBound x d n hn i.val a
  have hzero (q : Fc) (hq : q ∉ S) : A.val q = 0 :=
    filledWedgeFour_zero_left IF i _ _ q (smoothFirstConj_zero_at IF _ Z.val q (hz q hq))
  have hR : R 4 A = c.val := by
    rw [filledFirstProduct_restrict x d n hn i Z.val b,zeroExtend_restrict_ordinary x d n hn i.val a]
    rfl
  exact congrArg (fun u : ℂ => originalMixedScale n * u)
    ((actualSC09 x d n hn).supportedTrace A c hR S hS hSM hzero)

#print axioms filledFirstProduct_restrict
#print axioms originalFilledFirstValue_Z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
