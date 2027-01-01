import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09TangentialTraceCoefficient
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
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "EB" => (Fin 3 → ℝ)
local notation "AB" => OmegaB x d n hn 3


def boundarySignedCoefficient (p : Bc) : AB →ₗ[ℂ] (EB → ℂ) := by
  letI := actualBoundaryChartedSpace x d n hn
  exact (weightCoefficient (outwardBoundarySign x d n hn p)).comp
    (nativeChartCoefficient IB 3 p (fun j => Pi.single j (1 : ℝ)))

def boundaryWeightedCoefficient (p : Bc) (w : Bc → ℝ) : AB →ₗ[ℂ] (EB → ℂ) := by
  letI := actualBoundaryChartedSpace x d n hn
  exact (weightCoefficient (w ∘ (extChartAt IB p).symm)).comp (boundarySignedCoefficient x d n hn p)

theorem boundaryWeighted_integrable (p : Bc) (w : Bc → ℝ)
    (hw : Continuous w) (hS : letI := actualBoundaryChartedSpace x d n hn
      tsupport w ⊆ (extChartAt IB p).source) (a : AB) :
    letI := actualBoundaryChartedSpace x d n hn
    IntegrableOn (boundaryWeightedCoefficient x d n hn p w a) (extChartAt IB p).target volume := by
  letI := actualBoundaryChartedSpace x d n hn
  letI : CompactSpace Bc := isCompact_iff_compactSpace.mp (actualBoundary_compact x d n hn)
  let e := extChartAt IB p
  have hc : IsCompact (tsupport w) := isClosed_closure.isCompact
  have hsign : ContinuousOn (outwardBoundarySign x d n hn p) e.target := by
    intro u hu
    have hB : u ∈ (actualBoundaryPartialChart x d n hn p).target := by
      change u ∈ (extChartAt IB p).target at hu
      simp only [extChartAt_target,modelWithCornersSelf_coe_symm,
        modelWithCornersSelf_coe,preimage_id,range_id,inter_univ] at hu
      change u ∈ (actualBoundaryPartialChart x d n hn p).target at hu
      exact hu
    have hg : actualBoundaryCoordinateCalibration x d n hn p =ᶠ[𝓝 u]
        fun _ => actualBoundaryCoordinateCalibration x d n hn p u :=
      actualBoundaryCoordinateCalibration_locallyConstant x d n hn p u hB
    have hG : ContinuousAt (actualBoundaryCoordinateCalibration x d n hn p) u :=
      tendsto_const_nhds.congr' hg.symm
    exact hG.neg.continuousWithinAt
  have hcoeff : ContinuousOn (boundarySignedCoefficient x d n hn p a) e.target :=
    hsign.smul (nativeChartCoefficient_continuousOn IB 3 p (fun j => Pi.single j (1 : ℝ)) a)
  exact chart_weight_integrable volume e (isOpen_extChartAt_target p).measurableSet
    (continuousOn_extChartAt p) (continuousOn_extChartAt_symm p) w hw hc hS _ hcoeff

def boundaryTraceTerm (p : Bc) (w : Bc → ℝ)
    (hw : Continuous w) (hS : letI := actualBoundaryChartedSpace x d n hn
      tsupport w ⊆ (extChartAt IB p).source) : AB →ₗ[ℂ] ℂ := by
  letI := actualBoundaryChartedSpace x d n hn
  exact chartLinearTrace volume (extChartAt IB p).target
    (boundaryWeightedCoefficient x d n hn p w) (boundaryWeighted_integrable x d n hn p w hw hS)

#print axioms boundaryWeighted_integrable
#print axioms boundaryTraceTerm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
