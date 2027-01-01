import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09CommonCutLocalStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativePartitionDecompose
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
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


/-- Stokes on every native smooth three-form on the actual filled cap,
with the outward-first trace on its literal original boundary. -/
theorem actualGlobalBoundaryStokes (β : OmegaF x d n hn 3) :
    actualTF x d n hn (dFilled x d n hn 3 β) =
      actualTB x d n hn (tangentialTrace x d n hn 3 β) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let data := selectedCommonCut x d n hn
  let localForm := fun i : data.1 => smoothWeight IF 3 (data.2.weight i) (data.2.smooth i) β
  have hOne (p : Fc) : ∑ i : data.1, data.2.weight i p = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using data.2.sumsToOne p (mem_univ _)
  have hβ : (∑ i : data.1, localForm i) = β :=
    native_smoothPartition_decompose IF 3 data.2.weight data.2.smooth hOne β
  have hp (i : data.1) : actualTF x d n hn (dFilled x d n hn 3 (localForm i)) =
      traceAtCommonBoundaryLabel x d n hn (data.2.label i) (data.2.weight i)
        (data.2.smooth i).continuous (data.2.subordinate i) (tangentialTrace x d n hn 3 β) :=
    commonCut_localStokes x d n hn (data.2.label i) β _ (data.2.smooth i) (data.2.subordinate i)
  calc
    _ = ∑ i : data.1, actualTF x d n hn (dFilled x d n hn 3 (localForm i)) := by
      rw [← hβ, map_sum,map_sum]
    _ = ∑ i : data.1, traceAtCommonBoundaryLabel x d n hn (data.2.label i) (data.2.weight i)
        (data.2.smooth i).continuous (data.2.subordinate i) (tangentialTrace x d n hn 3 β) :=
      Finset.sum_congr rfl (fun i _ => hp i)
    _ = _ := by
      unfold actualTB
      rw [LinearMap.sum_apply]

#print axioms actualGlobalBoundaryStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
