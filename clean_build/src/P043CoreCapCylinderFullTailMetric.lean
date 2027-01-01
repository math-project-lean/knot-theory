import P043RotationClockPosting
import P037ActualBandCoordinates

/-! The preserved metric and physical orientation on the entire short
signed tail. The clock is the actual t=2-u posting, including u≥0. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderFullTail
open P037BandCoordinates P037BandMaps P037MetricGluing P037OutgoingCalibration
open Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry

section General
variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
  (gamma : ℝ) (hgamma : 0<gamma)
local notation "J" => I.prod 𝓘(ℝ)
local notation "T" => P043RotationClockPosting.tailToCylinder (Y:=Y) I gamma

include hgamma in
theorem clock_derivative (q : Y×gg40SignedTailTime gamma) (v : E×ℝ) :
    mfderiv J J T q v=(v.1,-v.2) := by
  have he : (T : Y×gg40SignedTailTime gamma→Y×ℝ)=signedToCylinderExtension I gamma hgamma := by
    funext p
    rfl
  rw [he]
  exact signedToCylinderExtension_derivative I gamma hgamma q v

include hgamma in
theorem clock_metric (g : Y→E→L[ℝ]E→L[ℝ]ℝ)
    (q : Y×gg40SignedTailTime gamma) (v w : E×ℝ) :
    realProductForm (g (T q).1) (mfderiv J J T q v) (mfderiv J J T q w)=
      realProductForm (g q.1) v w := by
  rw [clock_derivative I gamma hgamma q v,clock_derivative I gamma hgamma q w]
  change g q.1 v.1 w.1+(-v.2)*(-w.2)=g q.1 v.1 w.1+v.2*w.2
  ring

variable (f : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y×gg40SignedTailTime gamma) E4 ∞)
  (c : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y×ℝ) E4 ∞)

def transition : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  let T0 : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ))
      (Y×gg40SignedTailTime gamma) (Y×ℝ) ∞ :=
    P043RotationClockPosting.tailToCylinder (Y:=Y) I gamma
  exact (f.symm.trans T0).trans c

theorem transition_value (e : Y→BoundaryCoord) (a : ℝ)
    (hf : ∀q,f q=originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀q,c q=originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z∈(transition I gamma f c).source) :
    transition I gamma f c z=reflectedCoordinate 2 z := by
  let q := f.symm z
  have he : f q=z := f.right_inv hz.1.1
  change c (T q)=_
  rw [P043RotationClockPosting.tailToCylinder_value,hc,←he,hf]
  apply originalProductCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,reflectedCoordinate_coordinates,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · dsimp
    ring

theorem transition_derivative (e : Y→BoundaryCoord) (a : ℝ)
    (hf : ∀q,f q=originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀q,c q=originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z∈(transition I gamma f c).source) :
    fderiv ℝ (transition I gamma f c) z=tangentReflection.toContinuousLinearMap := by
  have he : (transition I gamma f c : E4→E4)=ᶠ[𝓝 z] reflectedCoordinate 2 := by
    filter_upwards [(transition I gamma f c).open_source.mem_nhds hz] with w hw
    exact transition_value I gamma f c e a hf hc w hw
  exact he.fderiv_eq.trans (tangentReflection_actual z).symm

include hgamma in
theorem transition_metric (g : Y→E→L[ℝ]E→L[ℝ]ℝ)
    (e : Y→BoundaryCoord) (a : ℝ)
    (hf : ∀q,f q=originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀q,c q=originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z∈(transition I gamma f c).source) (v w : E4) :
    chartTensor J (fun p : Y×ℝ=>realProductForm (g p.1)) c
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w)=
    chartTensor J (fun p : Y×gg40SignedTailTime gamma=>realProductForm (g p.1)) f z v w := by
  have hh := chartTensor_cross J J T f c
    (fun p : Y×gg40SignedTailTime gamma=>realProductForm (g p.1))
    (fun p : Y×ℝ=>realProductForm (g p.1))
    (fun p _ u v=>clock_metric I gamma hgamma g p u v) z hz v w
  change chartTensor J _ c (transition I gamma f c z)
    (fderiv ℝ (transition I gamma f c) z v)
    (fderiv ℝ (transition I gamma f c) z w)=_ at hh
  rw [transition_value I gamma f c e a hf hc z hz,
    transition_derivative I gamma f c e a hf hc z hz] at hh
  exact hh
end General

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricWindows001
open Geometry.GG41 Geometry.GG25Canonical P037ActualNative P037ProductCalibration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def incomingTransition (ia : IncomingChartIndex×ℝ) :=
  transition (𝓡 3) B.gamma (P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia)
    (incomingCylinderChartE4 (ia.1,-ia.2))

theorem incoming_value (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source) :
    incomingTransition x d n hn S anchor B ia z=reflectedCoordinate 2 z :=
  transition_value _ _ _ _ (incomingFixedBoundaryChart ia.1) ia.2
    (P037BandCoordinates.incomingTailChart_value x d n hn S anchor B ia)
    (fun _=>by simp only [sub_eq_add_neg];rfl) z hz

theorem incoming_derivative (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source) :
    fderiv ℝ (incomingTransition x d n hn S anchor B ia) z=tangentReflection.toContinuousLinearMap :=
  transition_derivative _ _ _ _ (incomingFixedBoundaryChart ia.1) ia.2
    (P037BandCoordinates.incomingTailChart_value x d n hn S anchor B ia)
    (fun _=>by simp only [sub_eq_add_neg];rfl) z hz

theorem incoming_metric (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : z∈(incomingTransition x d n hn S anchor B ia).source) (v w : E4) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (ia.1,-ia.2)
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w)=
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w :=
  transition_metric _ _ B.gamma_pos _ _ (incomingNativeBoundaryTensor x d S hn)
    (incomingFixedBoundaryChart ia.1) ia.2
    (P037BandCoordinates.incomingTailChart_value x d n hn S anchor B ia)
    (fun _=>by simp only [sub_eq_add_neg];rfl) z hz v w

theorem incoming_calibrated (ia : IncomingChartIndex×ℝ) (z : E4) :
    0 < incomingCylinderSign (ia.1,-ia.2) (reflectedCoordinate 2 z)*
      tangentReflection.toLinearMap.det*(-incomingCylinderSign ia z) :=
  P037BandCoordinates.incomingTransition_calibrated ia z

def outgoingTransition (ia : OutgoingChartIndex x d n hn×ℝ) :=
  transition 𝓘(ℝ,BoundaryCoord) B.gamma (P037OutgoingAtlas.tailChart x d n hn S anchor B ia)
    (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2))

theorem outgoing_value (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source) :
    outgoingTransition x d n hn S anchor B ia z=reflectedCoordinate 2 z :=
  transition_value _ _ _ _ (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _=>rfl) (fun _=>by simp only [sub_eq_add_neg];rfl) z hz

theorem outgoing_derivative (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source) :
    fderiv ℝ (outgoingTransition x d n hn S anchor B ia) z=tangentReflection.toContinuousLinearMap :=
  transition_derivative _ _ _ _ (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _=>rfl) (fun _=>by simp only [sub_eq_add_neg];rfl) z hz

theorem outgoing_metric (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : z∈(outgoingTransition x d n hn S anchor B ia).source) (v w : E4) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (ia.1,-ia.2)
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w)=
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w :=
  transition_metric _ _ B.gamma_pos _ _ (outgoingBoundaryMetric x d n hn B.g)
    (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _=>rfl) (fun _=>by simp only [sub_eq_add_neg];rfl) z hz v w

theorem outgoing_calibrated (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4) :
    0 < outgoingCylinderSign x d n hn (ia.1,-ia.2) (reflectedCoordinate 2 z)*
      tangentReflection.toLinearMap.det*P037OutgoingCalibration.tailSign x d n hn ia z :=
  P037BandCoordinates.outgoingTransition_calibrated x d n hn ia z

#print axioms incoming_metric
#print axioms incoming_calibrated
#print axioms outgoing_metric
#print axioms outgoing_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderFullTail
