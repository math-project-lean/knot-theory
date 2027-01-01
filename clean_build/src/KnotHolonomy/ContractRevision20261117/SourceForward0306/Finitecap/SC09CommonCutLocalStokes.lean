import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualTFLocalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualBoundaryLocalStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualInteriorLocalStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09BoundaryWeightReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeDClosedSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem commonCut_localStokes (label : CommonLabel x d n hn) (β : OmegaF x d n hn 3)
    (w : Fc → ℝ) (hw : letI := capFilledChartedSpace x d n hn
      ContMDiff IF 𝓘(ℝ,ℝ) ∞ w) (hSupp : tsupport w ⊆ actualCutCover x d n hn label) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact actualTF x d n hn (dFilled x d n hn 3 (smoothWeight IF 3 w hw β)) =
      traceAtCommonBoundaryLabel x d n hn label w hw.continuous hSupp (tangentialTrace x d n hn 3 β) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let β' := smoothWeight IF 3 w hw β
  let K := tsupport w
  let p := termCenter x d n hn label
  have hc : IsCompact K := isClosed_closure.isCompact
  have hS : K ⊆ (extChartAt IF p).source := hSupp.trans (termCenter_source x d n hn label)
  have hz : ∀ q ∉ K, β'.val q = 0 := pointWeight_zero_off_support IF 3 w β.val
  have hzD : ∀ q ∉ K, (dFilled x d n hn 3 β').val q = 0 :=
    nativeD_zero_off_closed IF 3 β' K isClosed_closure hz
  rw [actualTF_supported_chart x d n hn p (dFilled x d n hn 3 β') K hc hS hzD]
  cases label with
  | inl b =>
    change (∫ z in (extChartAt IF b.val).target, filledSignedCoefficient x d n hn b.val
      (dFilled x d n hn 3 β') z) = _
    rw [actualBoundary_localStokes x d n hn b β' K hc hS hz,
      boundary_weight_readback x d n hn b β w hw]
    rfl
  | inr a =>
    change (∫ z in (extChartAt IF a).target, filledSignedCoefficient x d n hn a
      (dFilled x d n hn 3 β') z) = 0
    exact actualInterior_supportedLocalStokes x d n hn a β' K hc hS (fun z hz => (hSupp hz).2) hz

#print axioms commonCut_localStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
