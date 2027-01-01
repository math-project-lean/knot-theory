import P053GlobalActionOrientation
import P037IncomingCalibration
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The actual incoming finite deck preserves the original radial positive
orientation. Its ambient rotation is a square of an invertible real linear
rotation, so its determinant is positive. The global auxiliary action is
literally conjugate to its iterate by the genuine radial diffeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeckOrientation
open P037NativeAtlas P037OriginalFlat P037GlobalCalibration P053GlobalCalibration P037IncomingGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open SourceActualIncomingNativeDeck001 SourceActualIncomingNativeDeckIsotropy001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- The literal original normal rotation has positive real determinant. -/
theorem originalRotation_positive (c : Circle) :
    0 < (incomingMetricRotationIsometry c).toLinearEquiv.toLinearMap.det := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective c
  let a := Circle.exp (t/2)
  have ha : a*a=Circle.exp t := by
    dsimp only [a]
    rw [←Circle.exp_add]
    congr 1
    ring
  have he : (incomingMetricRotationIsometry (Circle.exp t)).toLinearEquiv.toLinearMap =
      (incomingMetricRotationIsometry a).toLinearEquiv.toLinearMap.comp
        (incomingMetricRotationIsometry a).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro v
    change incomingNormalRotation (Circle.exp t) v = incomingNormalRotation a (incomingNormalRotation a v)
    rw [←ha]
    exact actualIncomingNormalRotation_mul a a v
  rw [he,LinearMap.det_comp]
  have hn : (incomingMetricRotationIsometry a).toLinearEquiv.toLinearMap.det ≠ 0 := by
    intro h
    have hi := (incomingMetricRotationIsometry a).toLinearEquiv.det_mul_det_symm
    rw [h,zero_mul] at hi
    exact zero_ne_one hi
  exact mul_self_pos.mpr hn

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)
  (n : ℕ) [NeZero n]

def originalLinearAction (k : ZMod n) : NativeE 4 ≃L[ℝ] NativeE 4 :=
  linearIterate (incomingMetricRotationIsometry (deckCircle n 1)).toContinuousLinearEquiv k.val

theorem originalLinearAction_positive (k : ZMod n) :
    0 < (originalLinearAction n k).toLinearMap.det :=
  linearIterate_positive _ (originalRotation_positive (deckCircle n 1)) k.val

theorem originalLinearAction_conjugacy (k : ZMod n)
    (p : P037IncomingAuxiliary.ActualIncomingNativeCap x d) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    radialDiffeomorph x d β hβ hβw (shortFiniteDiffeomorph x d β hβ hβw n k p) =
      originalLinearAction n k (radialDiffeomorph x d β hβ hβw p) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  have hc : Semiconj (radialHomeomorph x d) (positiveDeck x d n)
      (incomingMetricRotationIsometry (deckCircle n 1)) := nativeRotation_radial x d (deckCircle n 1)
  change radialHomeomorph x d (nativeIterateHomeomorph (positiveDeck x d n) k.val p) = _
  rw [nativeIterateHomeomorph_apply]
  change radialHomeomorph x d ((positiveDeck x d n)^[k.val] p) =
    linearIterate (incomingMetricRotationIsometry (deckCircle n 1)).toContinuousLinearEquiv k.val
      (radialHomeomorph x d p)
  rw [linearIterate_value]
  exact hc.iterate_right k.val p

theorem global_chart :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    ∀ (k : ZMod n) (i j) (z : NativeE 4),
    z ∈ (globalDeckChange (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
      (shortFiniteDiffeomorph x d β hβ hβw n) k i j).source →
    let G := globalDeckChange (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
      (shortFiniteDiffeomorph x d β hβ hβw n) k i j
    0 < coordinateSign (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
        (radialDiffeomorph x d β hβ hβw) j (G z) *
      (fderiv ℝ G z).det *
      coordinateSign (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
        (radialDiffeomorph x d β hβ hβw) i z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  intro k i j z hz
  exact coordinateSign_global_action (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) (shortFiniteDiffeomorph x d β hβ hβw n)
    (originalLinearAction n) (originalLinearAction_conjugacy x d β hβ hβw n)
    (originalLinearAction_positive n) k i j z hz

#print axioms originalRotation_positive
#print axioms global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeckOrientation
