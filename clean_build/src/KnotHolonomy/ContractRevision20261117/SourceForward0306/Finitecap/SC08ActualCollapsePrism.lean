import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRelativeCollapse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualModelRange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualCochainMapsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc08PrismFilledGr : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance sc08PrismFilledMod : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module

def collapseEndpoint (k : ℕ) : OmegaF x d n hn k →ₗ[ℂ] OmegaF x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let P := actualCollapseGeometry x d n hn
  have hp : ContMDiff ((IF).prod IR) IF ∞ P.collapse := P.smooth
  exact nativeSmoothPullback IF IF (hp.comp (smoothTimeSlice IF 1)) k

def actualCollapsePrism :
    EndpointCochainHomotopy (V := VF) (W := VF) (dFilled x d n hn) (dFilled x d n hn)
      (collapseEndpoint x d n hn) (fun _ => LinearMap.id) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let P := actualCollapseGeometry x d n hn
  have hp : ContMDiff ((IF).prod IR) IF ∞ P.collapse := P.smooth
  let H := smoothHomotopyOperator IF actualHalfspace_range_convex actualHalfspace_range_closed hp
    (show ContMDiff IF IF ∞ (id : Fc → Fc) from contMDiff_id)
    (hp.comp (smoothTimeSlice IF 1)) P.start (fun _ => rfl)
  refine ⟨H.lower, ?_, ?_⟩
  · rw [← nativePullback_id (M := Fc) IF 0]
    exact H.degreeZero
  · intro k
    rw [← nativePullback_id (M := Fc) IF (k+1)]
    exact H.degreeSucc k

#print axioms actualCollapsePrism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
