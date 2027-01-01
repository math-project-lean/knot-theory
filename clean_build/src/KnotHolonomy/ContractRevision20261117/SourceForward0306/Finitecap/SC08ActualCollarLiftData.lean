import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06FilledSectionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08FilledLiftPositiveWindow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC06 SC05 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)

def actualWindowLift : ∀ k, OmegaB x d n hn k →ₗ[ℂ] OmegaF x d n hn k :=
  Classical.choose (filledSection_with_original_inner_readback x d n hn A hr hp)

theorem actualWindowLift_trace (k : ℕ) (β : OmegaB x d n hn k) :
    tangentialTrace x d n hn k (actualWindowLift x d n hn A hr hp k β) = β :=
  LinearMap.congr_fun ((Classical.choose_spec
    (filledSection_with_original_inner_readback x d n hn A hr hp)).1 k) β

theorem actualWindowLift_inner (k : ℕ) (β : OmegaB x d n hn k) :
    fillRestrictOpen x d n hn (filledWindowOpen x d n hn A (r/2)) k
      (actualWindowLift x d n hn A hr hp k β) = BprojectPullback x d n hn A (r/2) k β :=
  (Classical.choose_spec (filledSection_with_original_inner_readback x d n hn A hr hp)).2 k β

theorem actualWindowLift_D_supported (k : ℕ) (β : OmegaB x d n hn k)
    (hβ : dBoundary x d n hn k β = 0) :
    supportedInside x d n hn (k+1) (dFilled x d n hn k (actualWindowLift x d n hn A hr hp k β)) :=
  boundaryLift_derivative_supported x d n hn A (half_pos hp) k _ β hβ
    (actualWindowLift_inner x d n hn A hr hp k β)

theorem actualWindowLift_positive_readback (k : ℕ) (β : OmegaB x d n hn k) :
    windowRestrict x d n hn A (r:=r/2) (by linarith) k
      (filledInteriorRestriction x d n hn k (actualWindowLift x d n hn A hr hp k β)) =
        originalWindowBoundaryPull x d n hn (r/2) k β :=
  filledLift_matches_actual_positive_window x d n hn A (by linarith) k _ β
    (actualWindowLift_inner x d n hn A hr hp k β)

#print axioms actualWindowLift_trace
#print axioms actualWindowLift_D_supported
#print axioms actualWindowLift_positive_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
