import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07InteriorFactorizationV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option quotPrecheck false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

def fromRetainedOrdinary (k : ℕ) :
    OmegaO x d n hn k →ₗ[ℂ] ordinaryNativeSubmodule x d n hn k :=
  ((OmegaO x d n hn k).subtype).codRestrict (ordinaryNativeSubmodule x d n hn k) (fun a => by
    rw [ordinaryNativeSubmodule_eq x d n hn k]
    exact a.property)

theorem fromRetained_chain (k : ℕ) :
    (dOrdinaryNative x d n hn k).comp (fromRetainedOrdinary x d n hn k) =
      (fromRetainedOrdinary x d n hn (k+1)).comp (dOrdinary x d n hn k) := by
  ext a : 1
  apply Subtype.ext
  have h := LinearMap.congr_fun (dOrdinaryNative_eq_retained x d n hn k)
    (fromRetainedOrdinary x d n hn k a)
  exact congrArg (fun z : OmegaO x d n hn (k+1) => z.val) h.symm

def endpointPullbackNative (G : ActualPushGeometryV2 x d n hn) (k : ℕ) :
    ordinaryNativeSubmodule x d n hn k →ₗ[ℂ] OmegaF x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeSmoothPullback IM IF (endpointR_smooth x d n hn G) k

theorem endpointPullbackNative_chain (G : ActualPushGeometryV2 x d n hn) (k : ℕ) :
    (dFilled x d n hn k).comp (endpointPullbackNative x d n hn G k) =
      (endpointPullbackNative x d n hn G (k+1)).comp (dOrdinaryNative x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeD_pullback IM IF (endpointR_smooth x d n hn G) k

abbrev restrictionA := filledInteriorRestriction x d n hn

/-- End pullback from the literal interior; it can be evaluated at the
boundary because the map lands in the strict interior even there. -/
def extensionB (G : ActualPushGeometryV2 x d n hn) (k : ℕ) :
    OmegaO x d n hn k →ₗ[ℂ] OmegaF x d n hn k :=
  (endpointPullbackNative x d n hn G k).comp (fromRetainedOrdinary x d n hn k)

theorem extensionB_chain (G : ActualPushGeometryV2 x d n hn) (k : ℕ) :
    (dFilled x d n hn k).comp (extensionB x d n hn G k) =
      (extensionB x d n hn G (k+1)).comp (dOrdinary x d n hn k) := by
  unfold extensionB
  rw [← LinearMap.comp_assoc,endpointPullbackNative_chain,LinearMap.comp_assoc,
    fromRetained_chain,← LinearMap.comp_assoc]

#print axioms extensionB_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
