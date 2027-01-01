import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualBoundaryTraceTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeSmoothWeight
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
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

theorem boundary_weight_readback (p : Bc) (β : OmegaF x d n hn 3)
    (w : Fc → ℝ) (hw : letI := capFilledChartedSpace x d n hn
      ContMDiff IF 𝓘(ℝ,ℝ) ∞ w) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let β' := smoothWeight IF 3 w hw β
    exact boundarySignedCoefficient x d n hn p (tangentialTrace x d n hn 3 β') =
      boundaryWeightedCoefficient x d n hn p (w ∘ Subtype.val) (tangentialTrace x d n hn 3 β) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let β' := smoothWeight IF 3 w hw β
  let a := (tangentialTrace x d n hn 3 β).val
  let v : Bc → ℝ := w ∘ Subtype.val
  have hraw : (tangentialTrace x d n hn 3 β').val = pointWeight IB 3 v a := rfl
  funext u
  let frame : Fin 3 → (Fin 3 → ℝ) := fun j => Pi.single j 1
  let e := extChartAt IB p
  let s := outwardBoundarySign x d n hn p u
  change s • nativeCoordinate IB 3 (tangentialTrace x d n hn 3 β').val p u frame =
    v (e.symm u) • (s • nativeCoordinate IB 3 a p u frame)
  rw [hraw,pointWeight_coordinate]
  exact smul_comm s (v (e.symm u)) (nativeCoordinate IB 3 a p u frame)

#print axioms boundary_weight_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
