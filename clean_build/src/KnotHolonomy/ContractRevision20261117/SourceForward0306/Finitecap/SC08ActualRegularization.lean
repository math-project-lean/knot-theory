import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08CollapseEndpointVanishes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SupportedFilled
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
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

theorem collapseEndpoint_supported (k : ℕ) (a : Erel x d n hn k) :
    supportedInside x d n hn k (collapseEndpoint x d n hn k a.val) := by
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  obtain ⟨U,hU,hB,hzero⟩ := collapseEndpoint_zero_near_boundary x d n hn k a
  have hinside (p : Fc) : p ∉ Bc ↔ p ∈ Oc := by simp [actualBoundary]
  exact ⟨Uᶜ,hU.isClosed_compl.isCompact,fun {p} hp => (hinside p).mp (fun hpb => hp (hB hpb)),
    fun p hp => hzero p (not_not.mp hp)⟩

def regularizeFilled (k : ℕ) : Erel x d n hn k →ₗ[ℂ] filledCompact x d n hn k :=
  ((collapseEndpoint x d n hn k).comp (Erel x d n hn k).subtype).codRestrict
    (filledCompact x d n hn k) (collapseEndpoint_supported x d n hn k)

def regularizeCompact (k : ℕ) : Erel x d n hn k →ₗ[ℂ] OmegaC x d n hn k :=
  (restrictSupported x d n hn k).comp (regularizeFilled x d n hn k)

theorem collapseEndpoint_chain (k : ℕ) :
    (dFilled x d n hn k).comp (collapseEndpoint x d n hn k) =
      (collapseEndpoint x d n hn (k+1)).comp (dFilled x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let P := actualCollapseGeometry x d n hn
  have hs : ContMDiff ((IF).prod IR) IF ∞ P.collapse := P.smooth
  exact nativeD_pullback IF IF (hs.comp (smoothTimeSlice IF 1)) k

theorem regularizeCompact_chain (k : ℕ) :
    (dCompact x d n hn k).comp (regularizeCompact x d n hn k) =
      (regularizeCompact x d n hn (k+1)).comp (dRel x d n hn k) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have h1 := LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k)
    (collapseEndpoint x d n hn k a.val)
  have h2 := LinearMap.congr_fun (collapseEndpoint_chain x d n hn k) a.val
  exact h1.trans (congrArg (filledInteriorRestriction x d n hn (k+1)) h2)

#print axioms regularizeCompact_chain
#print axioms collapseEndpoint_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
