import KnotHolonomy.ContractRevision20261114.ActualCapLowerCoefficientEmbedding028
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualSmoothScalarPullback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapInteriorCyclicHcComplexRepresentation074 ActualCapInteriorCyclicSmoothAction075
open ActualCapComplexLinearDifferential030
open ActualCapLowerCoefficientEmbedding028 ActualCapProductGammaRawPullback075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "ρ" => capInteriorCyclicHomeomorphRepresentation x d n hn

theorem actualNativeGammaMap_smooth (g : Multiplicative (ZMod n)) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff I4 I4 ∞ (ρ g⁻¹) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (capInteriorCyclicDiffeomorph x d n hn g⁻¹).contMDiff

def actualNativeGamma (g : Multiplicative (ZMod n)) (k : ℕ) (a : Forms k) : Forms k :=
  nativeScalarPullback x d n hn (ρ g⁻¹) (actualNativeGammaMap_smooth x d n hn g) k a

theorem actualNativeGamma_is_retained_028
    (g : Multiplicative (ZMod n)) (k : ℕ) (a : Forms k) (p : M) :
    capProductGammaRawPullback x d n hn k g (capLowerRawEmbedding x d n hn k a.val) p =
      capLowerRawEmbedding x d n hn k (actualNativeGamma x d n hn g k a).val p := by
  exact (capLowerRawEmbedding_calculus x d n hn k a.val a.property).2.2.1 g p

#print axioms actualNativeGamma_is_retained_028
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
