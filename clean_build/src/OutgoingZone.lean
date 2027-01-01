import MatchedCapCharts
import PhysicalGradient
import OutgoingScatter
import CapsFromCylinder
import FlatSymbol

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9600
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Outgoing

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff SourceCapFilledChartedSpace
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource P043RotationPartialCopy NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C₀" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j
local notation "CN" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "QCap" q => P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor B D26 q
local notation "QCyl" q => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor B D26 q

open P043RotationRestrictedCore
local notation "Ix" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS
local notation "Jx" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "NChart" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "ZChart" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "ng" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "zg" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "τ[" i "," j "]" => cylinderToCap[i.1,j.1]

theorem outgoing_zone : letI := CS; ∀ p ∈ (F).source,
    ∃ (i : Ix) (j : Jx) (z : E4) (T : E4 ≃L[ℝ] E4),
      (D j.1).symm z = p ∧ z ∈ (ZChart j).target ∧ z ∈ (τ[i,j]).source ∧
      τ[i,j] z ∈ (NChart i).target ∧ 0 < T.toLinearMap.det ∧
      fderiv ℝ (τ[i,j]) z = T.toContinuousLinearMap ∧
      ∀ᶠ y in 𝓝 z, ∀ v w, (ng).tensor i (τ[i,j] y)
        (fderiv ℝ (τ[i,j]) y v) (fderiv ℝ (τ[i,j]) y w) = (zg).tensor j y v w := by
  letI := CS
  intro p hp
  obtain ⟨a,b,T,hb,ha,_,_,_,ht,hd,hm⟩ := matched_charts_inverse x d n hn S hS anchor B p hp
  let z := D b p
  let φ := cylinderToCap[a,b]
  have hz : z ∈ (D b).target := (D b).map_source hb
  have he : (D b).symm z = p := (D b).left_inv hb
  have hφ : z ∈ φ.source := by
    refine ⟨hz,?_⟩
    change (D b).symm z ∈ (F).source ∧ (F) ((D b).symm z) ∈ (C a).source
    rw [he]
    exact ⟨hp,ha⟩
  have hq : φ z ∈ (C a).target := (C a).map_source hφ.2.2
  let i : Ix := pointIndex (𝓡 4) (CN) a (φ z) hq
  let j : Jx := pointIndex J D b z hz
  have hi : φ z ∈ (NChart i).target := by
    k036_done pointIndex_target (𝓡 4) (CN) (outgoingCapFiniteDiffeomorph x d S hS anchor hn B)
      (P043OutgoingPhysical.base_zero x d n hn S anchor B hS)
      (P043OutgoingPhysical.base_add x d n hn S anchor B hS)
      (P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS) a (φ z) hq
  have hj : z ∈ (ZChart j).target := by
    k036_done pointIndex_target J D (outgoingCylinderFiniteDiffeomorph x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn) b z hz
  refine ⟨i,j,z,T.symm,he,hj,hφ,hi,ht,hd z hφ,?_⟩
  filter_upwards [φ.open_source.mem_nhds hφ] with y hy
  intro v w
  have heq := hm y hy v w
  have H : (ng).tensor i (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) = (zg).tensor j y v w := by
    rw [show fderiv ℝ φ y = T.symm.toContinuousLinearMap from hd y hy]
    k036_done heq
  exact H

#print axioms outgoing_zone
end Knot036.Back.Outgoing
end
