import CompensatedPull
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open SourceEndpointContracts

theorem iterate_time {Y : Type*} [TopologicalSpace Y] (f : Y ≃ₜ Y)
    (k : ℕ) (p : Y × ℝ) :
    (nativeIterateHomeomorph (f.prodCongr (Homeomorph.refl ℝ)) k p).2 = p.2 := by
  rw [nativeIterateHomeomorph_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem relabel_zero {J : Type*} (i : J × ℝ) : relabel 0 i = i := by
  simp [relabel]

theorem relabel_add {J : Type*} (a b : ℝ) (i : J × ℝ) :
    relabel b (relabel a i) = relabel (a+b) i := by
  simp [relabel,sub_add_eq_sub_sub]

theorem smooth_clock (a : ℝ) :
    ContDiff ℝ ∞ (fun z : NativeE 4 => (originalProductCoordinates z).2 - a) :=
  originalProductCoordinates.contDiff.snd.sub contDiff_const

def incomingTimes (n : ℕ) [NeZero n] :
    Times incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n) where
  move := incomingMove n
  time := Prod.snd
  cont := continuous_snd
  smooth i := (smooth_clock i.2).contDiffOn
  constant k p := iterate_time (incomingBoundaryPositive n) k.val p
  add _ _ := rfl
  relabel_zero := relabel_zero
  relabel_add := relabel_add

section Outgoing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0<n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingTimes :
    Times (outgoingCylinderChartE4 x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) where
  move := outgoingMove x d n hn
  time := Prod.snd
  cont := continuous_snd
  smooth i := (smooth_clock i.2).contDiffOn
  constant k p := iterate_time (outgoingBoundaryPositive x d n hn) k.val p
  add _ _ := rfl
  relabel_zero := relabel_zero
  relabel_add := relabel_add
end Outgoing

#print axioms incomingTimes
#print axioms outgoingTimes
end Knot036.Atlas
end
