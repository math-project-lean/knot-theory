import GenuinePull
import P053SignedGlobalMultiplier
import CylinderGauge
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

def time {Y : Type*} [TopologicalSpace Y] (a : ℝ) : (Y × ℝ) ≃ₜ (Y × ℝ) :=
  (Homeomorph.refl Y).prodCongr (timeTranslation a)

theorem time_read {Y : Type*} [TopologicalSpace Y] (a : ℝ) (y : Y × ℝ) :
    time a y = (y.1, y.2 + a) := rfl

def relabel {J : Type*} (a : ℝ) (i : J × ℝ) : J × ℝ := (i.1,i.2 - a)

theorem time_commute {Y : Type*} [TopologicalSpace Y] (a : ℝ) (f : Y ≃ₜ Y)
    (k : ℕ) (p : Y × ℝ) :
    nativeIterateHomeomorph (f.prodCongr (Homeomorph.refl ℝ)) k (time a p) =
    time a (nativeIterateHomeomorph (f.prodCongr (Homeomorph.refl ℝ)) k p) := by
  have hc : Function.Commute ⇑(f.prodCongr (Homeomorph.refl ℝ)) ⇑(time (Y := Y) a) := fun _ => rfl
  rw [nativeIterateHomeomorph_apply,nativeIterateHomeomorph_apply]
  exact hc.iterate_left k p

def incomingMove (n : ℕ) [NeZero n] (a : ℝ) :
    Move incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n) where
  h := time a
  r := relabel a
  source i p := by
    rw [incomingCylinderChartE4_source,incomingCylinderChartE4_source,
      (incomingCylinderChart_exact _ _).1,(incomingCylinderChart_exact _ _).1]
    rfl
  target i := rfl
  chart i p := by
    change originalProductCoordinates.symm (incomingFixedBoundaryChart i.1 p.1, p.2+a+(i.2-a)) =
      originalProductCoordinates.symm (incomingFixedBoundaryChart i.1 p.1,p.2+i.2)
    rw [show p.2+a+(i.2-a)=p.2+i.2 by ring]
  proj i z := by
    change ((incomingFixedBoundaryChart i.1).symm (originalProductCoordinates z).1,
      (originalProductCoordinates z).2 - (i.2-a)) =
      ((incomingFixedBoundaryChart i.1).symm (originalProductCoordinates z).1,
      (originalProductCoordinates z).2 - i.2 + a)
    rw [show (originalProductCoordinates z).2 - (i.2-a) = (originalProductCoordinates z).2 - i.2 + a by ring]
  comm k p := time_commute a (incomingBoundaryPositive n) k.val p

open SourceEndpointContracts
section Outgoing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0<n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingMove (a : ℝ) :
    Move (outgoingCylinderChartE4 x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) where
  h := time a
  r := relabel a
  source i p := by
    rw [outgoingCylinderChartE4_source,outgoingCylinderChartE4_source,
      (outgoingCylinderChart_exact _ _ _ _ _ _).1,(outgoingCylinderChart_exact _ _ _ _ _ _).1]
    rfl
  target i := rfl
  chart i p := by
    change originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn i.1 p.1, p.2+a+(i.2-a)) =
      originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn i.1 p.1,p.2+i.2)
    rw [show p.2+a+(i.2-a)=p.2+i.2 by ring]
  proj i z := by
    change ((outgoingFixedBoundaryChart x d n hn i.1).symm (originalProductCoordinates z).1,
      (originalProductCoordinates z).2 - (i.2-a)) =
      ((outgoingFixedBoundaryChart x d n hn i.1).symm (originalProductCoordinates z).1,
      (originalProductCoordinates z).2 - i.2 + a)
    rw [show (originalProductCoordinates z).2 - (i.2-a) = (originalProductCoordinates z).2 - i.2 + a by ring]
  comm k p := time_commute a (outgoingBoundaryPositive x d n hn) k.val p
end Outgoing

#print axioms incomingMove
#print axioms outgoingMove
end Knot036.Atlas
end
