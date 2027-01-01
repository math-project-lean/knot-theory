import P053E29OriginalIncomingDeckOrientation
import P037ActualProductDeckCoordinates
/-! The incoming complete cylinder carries the unchanged original positive
boundary/time orientation. Its true finite deck is compared with the actual
cap tail at time zero by a common real translation of chart labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCylinderOrientation
open P037OriginalFlat P037NativeAtlas P037ActualNative P037ActualProductDeck
open P037GlobalCalibration P037IncomingGeometry P037IncomingShort
open P037IncomingTailCalibration P037ProductCalibration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)
  (n : ℕ) [NeZero n]

include x d β hβ hβw in
theorem global_chart (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k ia ja).source) :
    let G := globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k ia ja
    0 < incomingCylinderSign ja (G z) * (fderiv ℝ G z).det * incomingCylinderSign ia z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  let G := globalDeckChange SphereTimeModel incomingCylinderChartE4
    (incomingCylinderFiniteDiffeomorph n) k ia ja
  let p := (incomingCylinderChartE4 ia).symm z
  have hp := (incomingCylinderChartE4 ia).map_target hz.1.1
  have hip : p.1 ∈ (incomingFixedBoundaryChart ia.1).source := by
    rw [incomingCylinderChartE4_source] at hp
    exact hp.1
  have hjp : incomingBoundaryAction n k p.1 ∈ (incomingFixedBoundaryChart ja.1).source := by
    have h := hz.2
    change incomingCylinderFiniteDiffeomorph n k p ∈ (incomingCylinderChartE4 ja).source at h
    rw [incomingCylinder_action,incomingCylinderChartE4_source] at h
    exact h.1
  let ia' : IncomingChartIndex × ℝ := (ia.1,ia.2+p.2)
  let ja' : IncomingChartIndex × ℝ := (ja.1,ja.2+p.2)
  let q : ShortTail β := (p.1,⟨0,neg_lt_zero.mpr hβ⟩)
  have hv : P037IncomingShort.tailChart x d β hβ ia' q=z := by
    calc
      _ = incomingCylinderChartE4 ia p := by
        rw [P037IncomingTailCalibration.tailChart_value x d β hβ hβw]
        change originalProductCoordinates.symm (incomingFixedBoundaryChart ia.1 p.1,0+(ia.2+p.2)) =
          originalProductCoordinates.symm (incomingFixedBoundaryChart ia.1 p.1,p.2+ia.2)
        congr 1
        apply Prod.ext
        · rfl
        · dsimp;ring
      _ = z := (incomingCylinderChartE4 ia).right_inv hz.1.1
  let H := globalDeckChange (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
    (shortFiniteDiffeomorph x d β hβ hβw n) k (.inr ia') (.inr ja')
  have hH : z ∈ H.source := by
    rw [←hv]
    exact incomingTail_at_source n x d β hβ hβw k ia' ja' q hip hjp
  have he : incomingExpression n k ia' ja'=incomingExpression n k ia ja :=
    P037ProductAction.expression_shift originalProductCoordinates.symm
      (incomingFixedBoundaryChart ia.1) (incomingFixedBoundaryChart ja.1)
      ia.2 ja.2 p.2 (incomingBoundaryAction n k)
  have hval : H z=G z :=
    (incomingTail_value n x d β hβ hβw k ia' ja' z hH).trans
      ((congrFun he z).trans (incomingCylinder_value n k ia ja z hz).symm)
  have hder : fderiv ℝ H z=fderiv ℝ G z :=
    (incomingTail_derivative n x d β hβ hβw k ia' ja' z hH).trans
      ((congrArg (fun f : E4 → E4 => fderiv ℝ f z) he).trans
        (incomingCylinder_derivative n k ia ja z hz).symm)
  have hs : z ∈ (P037IncomingShort.tailChart x d β hβ ia').target := hH.1.1
  have ht : H z ∈ (P037IncomingShort.tailChart x d β hβ ja').target :=
    (P037IncomingCalibration.charts x d β hβ hβw (.inr ja')).map_source hH.2
  have hpos := P037IncomingDeckOrientation.global_chart x d β hβ hβw n k (.inr ia') (.inr ja') z hH
  change 0 < coordinateSign (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ja') (H z) *
      (fderiv ℝ H z).det * coordinateSign (𝓡 4)
      (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia') z at hpos
  rw [coordinateSign_tail x d β hβ hβw ja' (H z) ht,
    coordinateSign_tail x d β hβ hβw ia' z hs,hval,hder] at hpos
  change 0 < (-incomingCylinderSign ja (G z)) * (fderiv ℝ G z).det * (-incomingCylinderSign ia z) at hpos
  simpa only [neg_mul,mul_neg,neg_neg] using hpos

#print axioms global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCylinderOrientation
