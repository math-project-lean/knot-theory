import P037OutgoingSignedChartOrientation
import P037OriginalProductCalibration
import P037OrientedGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OpenPartial P037OutgoingAtlas P037MetricGluing P037Calibration

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "J" => OutgoingNativeProductModel
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => actualGG40SignedTailPosting x d n hn S anchor B
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def coordinateSign : U ⊕ (OutgoingChartIndex x d n hn × ℝ) → E4 → ℝ
  | .inl p => capSign x d n p
  | .inr i => tailSign x d n hn i

theorem coordinateSign_square (i : U ⊕ (OutgoingChartIndex x d n hn × ℝ)) (z : E4) :
    coordinateSign x d n hn i z ^ 2 = 1 := by
  cases i with
  | inl p => exact capSign_square x d n p z
  | inr i => exact tailSign_square x d n hn i z

theorem coordinateSign_locallyConstant (i : U ⊕ (OutgoingChartIndex x d n hn × ℝ)) (z : E4)
    (hz : z ∈ (charts x d n hn S anchor B i).target) :
    ∀ᶠ w in 𝓝 z, coordinateSign x d n hn i w = coordinateSign x d n hn i z := by
  cases i with
  | inl p => exact capSign_locallyConstant x d n hn p z hz
  | inr i => exact tailSign_locallyConstant x d n hn S anchor B i z hz

theorem tail_transition_positive (i j : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ ((tailChart x d n hn S anchor B i).symm.trans
      (tailChart x d n hn S anchor B j)).source) :
    let T := (tailChart x d n hn S anchor B i).symm.trans (tailChart x d n hn S anchor B j)
    0 < tailSign x d n hn j (T z) * (fderiv ℝ T z).det * tailSign x d n hn i z := by
  have h := precompose_positive J J
    (productOpenInclusion 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma)
      (signedTime_nonempty x d n hn S anchor B))
    (P037ActualNative.outgoingCylinderChartE4 x d n hn i)
    (P037ActualNative.outgoingCylinderChartE4 x d n hn j)
    (P037ProductCalibration.outgoingCylinderSign x d n hn i)
    (P037ProductCalibration.outgoingCylinderSign x d n hn j)
    (P037ProductCalibration.outgoingCylinder_positive x d n hn i j) z hz
  simp only [tailSign,P037ProductCalibration.outgoingCylinderSign,neg_mul,mul_neg,neg_neg] at h ⊢
  exact h

include hS in
theorem global_tail_cap_positive (i : OutgoingChartIndex x d n hn × ℝ) (p : U) (z : E4)
    (hz : z ∈ ((charts x d n hn S anchor B (.inr i)).symm.trans
      (charts x d n hn S anchor B (.inl p))).source) :
    let T := (charts x d n hn S anchor B (.inr i)).symm.trans
      (charts x d n hn S anchor B (.inl p))
    0 < capSign x d n p (T z) * (fderiv ℝ T z).det * tailSign x d n hn i z := by
  let e := (overlap x d n hn S anchor B hS).symm
  let f := tailChart x d n hn S anchor B i
  let g := capChart x d n hn p
  have bridge := P037SmoothGluing.reverse_bridge (overlap x d n hn S anchor B hS).toOpenPartialHomeomorph L R
    (overlap_bridge x d n hn S anchor B hS)
  have hs := lifted_cross_source_subset J K e f g R L
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    (leftInclusion_isOpenEmbedding _) bridge hz
  have he := lifted_cross_eqOn J K e f g R L
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    (leftInclusion_isOpenEmbedding _) bridge
  have hd := (Filter.eventuallyEq_of_mem
    (((charts x d n hn S anchor B (.inr i)).symm.trans
      (charts x d n hn S anchor B (.inl p))).open_source.mem_nhds hz) he).fderiv_eq (𝕜 := ℝ)
  change EqOn ((charts x d n hn S anchor B (.inr i)).symm.trans
      (charts x d n hn S anchor B (.inl p))) ((f.symm.trans e).trans g)
      ((charts x d n hn S anchor B (.inr i)).symm.trans
        (charts x d n hn S anchor B (.inl p))).source at he
  change fderiv ℝ ((charts x d n hn S anchor B (.inr i)).symm.trans
      (charts x d n hn S anchor B (.inl p))) z = fderiv ℝ ((f.symm.trans e).trans g) z at hd
  dsimp only
  rw [he hz,hd]
  exact tailToCap_positive x d n hn S anchor B hS i p z hs

include hS in
theorem coordinateSign_positive (i j : U ⊕ (OutgoingChartIndex x d n hn × ℝ)) (z : E4)
    (hz : z ∈ ((charts x d n hn S anchor B i).symm.trans
      (charts x d n hn S anchor B j)).source) :
    let T := (charts x d n hn S anchor B i).symm.trans (charts x d n hn S anchor B j)
    0 < coordinateSign x d n hn j (T z) * (fderiv ℝ T z).det * coordinateSign x d n hn i z := by
  rcases i with p | i <;> rcases j with q | j
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact cap_transition_positive x d n hn p q z hz
  · let e := (charts x d n hn S anchor B (.inr j)).symm.trans
      (charts x d n hn S anchor B (.inl p))
    have he := charts_smooth x d n hn S anchor B hS (.inr j) (.inl p)
    have he' : ContDiffOn ℝ ∞ e.symm e.target := by
      change ContDiffOn ℝ ∞ e.symm e.symm.source
      simp only [e,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
      exact charts_smooth x d n hn S anchor B hS (.inl p) (.inr j)
    have h := inverse_positive e he he' (tailSign x d n hn j) (capSign x d n p)
      (fun z _ => tailSign_square x d n hn j z) (fun z _ => capSign_square x d n p z)
      (global_tail_cap_positive x d n hn S anchor B hS j p) z hz
    simp only [e,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm] at h
    exact h
  · exact global_tail_cap_positive x d n hn S anchor B hS i q z hz
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact tail_transition_positive x d n hn S anchor B i j z hz

def actualCharts :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P037SmoothGluing.coverPartialDiffeomorph (charts x d n hn S anchor B)
    (charts_cover x d n hn S anchor B) (charts_smooth x d n hn S anchor B hS)

def sourceSign (i) (p : (actualCharts x d n hn S anchor B hS i).source) : ℝ :=
  coordinateSign x d n hn i (actualCharts x d n hn S anchor B hS i p.val)

theorem sourceSign_locallyConstant (i) : IsLocallyConstant (sourceSign x d n hn S anchor B hS i) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have h := coordinateSign_locallyConstant x d n hn S anchor B i _
    ((charts x d n hn S anchor B i).map_source p.property)
  have hc : ContinuousAt (fun q : (actualCharts x d n hn S anchor B hS i).source =>
      (charts x d n hn S anchor B i) q.val) p :=
    ((charts x d n hn S anchor B i).continuousOn.continuousAt
      ((charts x d n hn S anchor B i).open_source.mem_nhds p.property)).comp continuous_subtype_val.continuousAt
  exact hc.eventually h

theorem sourceSign_square (i) (p : (actualCharts x d n hn S anchor B hS i).source) :
    sourceSign x d n hn S anchor B hS i p ^ 2 = 1 :=
  coordinateSign_square x d n hn i _

theorem sourceSign_calibrated (i j) (p : N)
    (hi : p ∈ (actualCharts x d n hn S anchor B hS i).source)
    (hj : p ∈ (actualCharts x d n hn S anchor B hS j).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    0 < sourceSign x d n hn S anchor B hS i ⟨p,hi⟩ *
      sourceSign x d n hn S anchor B hS j ⟨p,hj⟩ *
      (fderiv ℝ (P037NativeAtlas.overlap 𝓘(ℝ,E4) (actualCharts x d n hn S anchor B hS) i j)
        (actualCharts x d n hn S anchor B hS i p)).det := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let e := charts x d n hn S anchor B i
  let f := charts x d n hn S anchor B j
  have hz : e p ∈ (e.symm.trans f).source := ⟨e.map_source hi, by change e.symm (e p) ∈ f.source; rw [e.left_inv hi]; exact hj⟩
  have h := coordinateSign_positive x d n hn S anchor B hS i j (e p) hz
  dsimp only at h
  change 0 < coordinateSign x d n hn j (f (e.symm (e p))) *
    (fderiv ℝ (e.symm.trans f) (e p)).det * coordinateSign x d n hn i (e p) at h
  rw [e.left_inv hi] at h
  change 0 < coordinateSign x d n hn i (e p) * coordinateSign x d n hn j (f p) *
    (fderiv ℝ (e.symm.trans f) (e p)).det
  convert h using 1 <;> ring

def calibration :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    P037OrientedGeometry.CalibrationData 𝓘(ℝ,E4) (actualCharts x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact {
    sign := sourceSign x d n hn S anchor B hS
    locally_constant := sourceSign_locallyConstant x d n hn S anchor B hS
    square := sourceSign_square x d n hn S anchor B hS
    calibrated := sourceSign_calibrated x d n hn S anchor B hS }

/-- Literal prescribed physical outgoing cap sign; no replacement orientation. -/
theorem cap_physical_readback (p : U) (z : E4) :
    coordinateSign x d n hn (.inl p) z =
      -GC01.actualFilledCoordinateCalibration x d n p.val ((K).symm z) := rfl

/-- Literal signed-tail product sign. The raw positive cylinder has the opposite
sign because its actual clock is u=-t. -/
theorem signed_tail_physical_readback (i : OutgoingChartIndex x d n hn × ℝ) (z : E4) :
    coordinateSign x d n hn (.inr i) z =
      -outgoingCylinderOrientation x d n hn i.1 (originalProductCoordinates z) := rfl

#print axioms coordinateSign_positive
#print axioms sourceSign_calibrated
#print axioms calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration
