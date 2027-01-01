import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SC05OfSupportedFilledLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06FilledCollarProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC06 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

def fillRestrictOpen
    (U : TopologicalSpace.Opens Fc) (k : ℕ) :=
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  nativeSmoothPullback IF IF (contMDiff_subtype_val (n:=∞) (U:=U)) k

def BprojectPullback (A : ActualNativeCollarData x d n hn) (r : ℝ) (k : ℕ) :=
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  nativeSmoothPullback IB IF (filledProjection_smooth x d n hn A (r:=r)) k

theorem boundaryLift_derivative_supported
    (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : 0 < r)
    (k : ℕ) (a : OmegaF x d n hn k) (β : OmegaB x d n hn k)
    (hβ : dBoundary x d n hn k β = 0)
    (ha : fillRestrictOpen x d n hn (filledWindowOpen x d n hn A r) k a =
      BprojectPullback x d n hn A r k β) :
    supportedInside x d n hn (k+1) (dFilled x d n hn k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let U := filledWindowOpen x d n hn A r
  let q := filledProjection x d n hn A (r:=r)
  let i : U → Fc := Subtype.val
  have hi : ContMDiff IF IF ∞ i := contMDiff_subtype_val
  have hq : ContMDiff IF IB ∞ q := filledProjection_smooth x d n hn A
  have H1 := LinearMap.congr_fun (nativeD_pullback IF IF hi k).symm a
  have H2 := LinearMap.congr_fun (nativeD_pullback IB IF hq k) β
  have hD : fillRestrictOpen x d n hn U (k+1) (dFilled x d n hn k a) = 0 := by
    change _ = nativeD (M:=U) IF k (fillRestrictOpen x d n hn U k a) at H1
    change nativeD (M:=U) IF k (BprojectPullback x d n hn A r k β) =
      BprojectPullback x d n hn A r (k+1) (dBoundary x d n hn k β) at H2
    exact H1.trans ((congrArg (nativeD (M:=U) IF k) ha).trans (H2.trans
      ((congrArg (BprojectPullback x d n hn A r (k+1)) hβ).trans (map_zero _))))
  have hinside (p : Fc) : p ∉ Bc ↔ p ∈ Oc := by simp [actualBoundary]
  refine ⟨(U : Set Fc)ᶜ,U.isOpen.isClosed_compl.isCompact,
    fun {p} hp => (hinside p).mp (fun hb => hp (physicalWindowSet_containsBoundary x d n hn A hr hb)), ?_⟩
  intro p hp
  let v : U := ⟨p,not_not.mp hp⟩
  have hv := congrArg (fun z : NativeSmooth (M:=U) IF (k+1) => z.val v) hD
  let D := (dFilled x d n hn k a).val p
  have hL : mfderiv IF IF i v = ContinuousLinearMap.id ℝ E4 := sc08OpenInclusionDeriv IF U v
  change D.compContinuousLinearMap (mfderiv IF IF i v) = 0 at hv
  exact (show D = D.compContinuousLinearMap (ContinuousLinearMap.id ℝ E4) from rfl).trans
    (((congrArg (fun L : E4 →L[ℝ] E4 => D.compContinuousLinearMap L) hL).symm).trans hv)

#print axioms boundaryLift_derivative_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
