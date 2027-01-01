import KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
import KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01FilledInteriorRestriction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114
open SourceCapFilledPositiveDeckHomeomorphism074 SourceCapInteriorPositiveDeckHomeomorphism074
open ActualCapInteriorProductForms075 ActualFilledCapPositiveDeckSmooth075
open ActualCapInteriorCyclicHcComplexRepresentation074 ActualCapInteriorCyclicSmoothAction075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
def positiveDeckF : Fc → Fc := capFilledPositiveDeck x d n
def positiveDeckM : Mc → Mc := capInteriorPositiveDeckHomeomorph x d n hn

theorem positiveDeck_restrict (p : Mc) :
    positiveDeckF x d n p.val = (positiveDeckM x d n hn p).val := rfl

theorem positiveDeckF_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF IF ∞ (positiveDeckF x d n) := by
  letI := capFilledChartedSpace x d n hn
  exact capFilledPositiveDeck_contMDiff x d n hn

theorem positiveDeckM_smooth :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff IM IM ∞ (positiveDeckM x d n hn) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := capInteriorCyclicDiffeomorph x d n hn (Multiplicative.ofAdd (1 : ZMod n))
  have hF : (F : Mc → Mc) = positiveDeckM x d n hn := by
    funext p
    change (capInteriorCyclicHomeomorphRepresentation x d n hn (Multiplicative.ofAdd (1 : ZMod n))) p = _
    rw [capInteriorCyclicHomeomorphRepresentation_positive]
    rfl
  rw [←hF]
  exact F.contMDiff

#print axioms positiveDeck_restrict
#print axioms positiveDeckF_smooth
#print axioms positiveDeckM_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
