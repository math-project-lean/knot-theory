import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualEndpointCompositions
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualModelRange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualSpaceTime
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothHomotopyOperator
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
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
local notation "Mc" => (capInteriorOpen x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)


local notation "VO" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sourceOrdV2Gr : ∀ k, AddCommGroup (VO k) := fun k => (OmegaO x d n hn k).addCommGroup
local instance sourceOrdV2Mod : ∀ k, Module ℂ (VO k) := fun k => (OmegaO x d n hn k).module
variable (G : ActualPushGeometryV2 x d n hn)


theorem toRetained_fromRetainedV2 (k : ℕ) (a : OmegaO x d n hn k) :
    toRetainedOrdinary x d n hn k (fromRetainedOrdinary x d n hn k a) = a := Subtype.ext rfl

def ordinarySourceOperatorV2 :
    EndpointCochainHomotopy (V := VO) (W := VO) (dOrdinary x d n hn) (dOrdinary x d n hn)
      (fun k => (restrictionA x d n hn k).comp (extensionB x d n hn G k)) (fun _ => LinearMap.id) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let H := smoothHomotopyOperator IM actualEuclidean_range_convex actualEuclidean_range_closed
    (interiorSpaceTime_smooth x d n hn G)
    (show ContMDiff IM IM ∞ (id : Mc → Mc) from contMDiff_id)
    ((endpointR_smooth x d n hn G).comp (capInterior_inclusion_smooth x d n hn))
    (interiorSpaceTime_start x d n hn G) (interiorSpaceTime_end x d n hn G)
  let p := nativeSmoothPullback IM IM ((endpointR_smooth x d n hn G).comp
    (capInterior_inclusion_smooth x d n hn))
  let Q := nativeSmoothPullback IM IM (show ContMDiff IM IM ∞ (id : Mc → Mc) from contMDiff_id)
  let forward := toRetainedOrdinary x d n hn
  let back := fromRetainedOrdinary x d n hn
  refine ⟨fun k => (forward k).comp ((H.lower k).comp (back (k+1))), ?_, ?_⟩
  · rw [restrictionExtension_native x d n hn G 0]
    ext a : 1
    let X : NativeSmooth (M := Mc) IM 0 := back 0 a
    let U : NativeSmooth (M := Mc) IM 0 := p 0 X
    let V : NativeSmooth (M := Mc) IM 0 := H.lower 0 (back 1 (dOrdinary x d n hn 0 a))
    have hi : Q 0 X = X := LinearMap.congr_fun (nativePullback_id (M := Mc) IM 0) X
    have hD := LinearMap.congr_fun (fromRetained_chain x d n hn 0) a
    have h := LinearMap.congr_fun H.degreeZero X
    change nativeD IM 0 X = back 1 (dOrdinary x d n hn 0 a) at hD
    change U - Q 0 X = H.lower 0 (nativeD IM 0 X) at h
    rw [hi,hD] at h
    have he : U - X = V := h
    have hp : forward 0 X = a := toRetained_fromRetainedV2 x d n hn 0 a
    change forward 0 U - a = forward 0 V
    rw [← hp, ← map_sub, he]
  · intro k
    rw [restrictionExtension_native x d n hn G (k+1)]
    ext a : 1
    let X : NativeSmooth (M := Mc) IM (k+1) := back (k+1) a
    let Y : NativeSmooth (M := Mc) IM k := H.lower k X
    let U : NativeSmooth (M := Mc) IM (k+1) := p (k+1) X
    let V : NativeSmooth (M := Mc) IM (k+1) :=
      H.lower (k+1) (back (k+2) (dOrdinary x d n hn (k+1) a))
    have hi : Q (k+1) X = X := LinearMap.congr_fun (nativePullback_id (M := Mc) IM (k+1)) X
    have hD := LinearMap.congr_fun (fromRetained_chain x d n hn (k+1)) a
    have hDD := LinearMap.congr_fun (dOrdinaryNative_eq_retained x d n hn k) Y
    have h := LinearMap.congr_fun (H.degreeSucc k) X
    change nativeD IM (k+1) X = back (k+2) (dOrdinary x d n hn (k+1) a) at hD
    change U - Q (k+1) X = nativeD IM k Y + H.lower (k+1) (nativeD IM (k+1) X) at h
    rw [hi,hD] at h
    have he : U - X = nativeD IM k Y + V := h
    have hp : forward (k+1) X = a := toRetained_fromRetainedV2 x d n hn (k+1) a
    change forward (k+1) U - a = dOrdinary x d n hn k (forward k Y) + forward (k+1) V
    change dOrdinary x d n hn k (forward k Y) = forward (k+1) (nativeD IM k Y) at hDD
    rw [hDD, ← hp, ← map_sub, ← map_add, he]

#print axioms ordinarySourceOperatorV2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
