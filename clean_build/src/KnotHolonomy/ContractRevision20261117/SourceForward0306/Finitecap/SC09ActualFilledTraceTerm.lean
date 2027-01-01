import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledChartGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OutwardFirstCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ChartLinearTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeChartCoefficient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "AF" => OmegaF x d n hn 4

def filledSignedCoefficient (p : Fc) : AF →ₗ[ℂ] (E4 → ℂ) := by
  letI := capFilledChartedSpace x d n hn
  exact (weightCoefficient (filledSign x d n p)).comp (nativeChartCoefficient IF 4 p filledFrame)

def filledWeightedCoefficient (p : Fc) (w : Fc → ℝ) : AF →ₗ[ℂ] (E4 → ℂ) := by
  letI := capFilledChartedSpace x d n hn
  exact (weightCoefficient (w ∘ (extChartAt IF p).symm)).comp (filledSignedCoefficient x d n hn p)

theorem filledWeighted_integrable (p : Fc) (w : Fc → ℝ)
    (hw : Continuous w) (hS : letI := capFilledChartedSpace x d n hn
      tsupport w ⊆ (extChartAt IF p).source) (a : AF) :
    letI := capFilledChartedSpace x d n hn
    IntegrableOn (filledWeightedCoefficient x d n hn p w a) (extChartAt IF p).target volume := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let e := extChartAt IF p
  have hc : IsCompact (tsupport w) := isClosed_closure.isCompact
  have hsign : ContinuousOn (filledSign x d n p) e.target := by
    intro z hz
    exact tendsto_const_nhds.congr' (filledSign_germ x d n hn p z hz).symm
  have hcoeff : ContinuousOn (filledSignedCoefficient x d n hn p a) e.target :=
    hsign.smul (nativeChartCoefficient_continuousOn IF 4 p filledFrame a)
  exact chart_weight_integrable volume e (filled_extendedTarget_measurable x d n hn p)
    (continuousOn_extChartAt p) (continuousOn_extChartAt_symm p) w hw hc hS _ hcoeff

def filledTraceTerm (p : Fc) (w : Fc → ℝ)
    (hw : Continuous w) (hS : letI := capFilledChartedSpace x d n hn
      tsupport w ⊆ (extChartAt IF p).source) : AF →ₗ[ℂ] ℂ := by
  letI := capFilledChartedSpace x d n hn
  exact chartLinearTrace volume (extChartAt IF p).target
    (filledWeightedCoefficient x d n hn p w) (filledWeighted_integrable x d n hn p w hw hS)

#print axioms filledWeighted_integrable
#print axioms filledTraceTerm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
