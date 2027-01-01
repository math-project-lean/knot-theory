import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualCollapsePrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08PrismSupportAndBoundary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "K" => (actualCollapsePrism x d n hn)
local notation "P" => (actualCollapseGeometry x d n hn)

theorem actualPrism_zero_on_B (k : ℕ) (a : OmegaF x d n hn (k+1))
    (b : Fc) (hb : b ∈ Bc) : ((K).lower k a).val b = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hs : ContMDiff ((IF).prod IR) IF ∞ (P).collapse := (P).smooth
  exact prism_zero_at_stationary_point IF hs actualHalfspace_range_convex actualHalfspace_range_closed
    k a b ((P).fixBoundary b hb)

theorem actualPrism_tangential_zero (k : ℕ) (a : OmegaF x d n hn (k+1)) :
    tangentialTrace x d n hn k ((K).lower k a) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  apply Subtype.ext
  funext b
  let L : (Fin 3 → ℝ) →L[ℝ] E4 :=
    mfderiv IB IF (Subtype.val : Boundary x d n hn → Fc) b
  have h := congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A.compContinuousLinearMap L)
    (actualPrism_zero_on_B x d n hn k a b.val b.property)
  exact h.trans (by apply ContinuousAlternatingMap.ext; intro v; rfl)

theorem actualPrism_hasCompactInteriorBound (k : ℕ) (a : OmegaF x d n hn (k+1))
    {A : Set Fc} (hA : IsCompact A) (hAO : A ⊆ (Oc : Set Fc))
    (hz : ∀ p ∉ A, a.val p = 0) :
    ∃ S : Set Fc, IsCompact S ∧ S ⊆ (Oc : Set Fc) ∧
      ∀ p ∉ S, ((K).lower k a).val p = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hs : ContMDiff ((IF).prod IR) IF ∞ (P).collapse := (P).smooth
  let S := trackSet (P).collapse A
  have hS : IsCompact S ∧ S ⊆ (Oc : Set Fc) := collapse_compact_bound x d n hn hA hAO
  refine ⟨S,hS.1,hS.2,?_⟩
  intro p hp
  exact prism_of_pointwise_zero IF hs actualHalfspace_range_convex actualHalfspace_range_closed
    k a p (fun s hs' => hz _ (fun h => hp (mem_trackSet.mpr ⟨s,hs',h⟩)))

#print axioms actualPrism_tangential_zero
#print axioms actualPrism_hasCompactInteriorBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
