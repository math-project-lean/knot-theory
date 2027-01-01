import FibrePair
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

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Col" => InitialFibre x d S hS hAb anchor


open MeasureTheory
variable (part : AuxiliaryComponent) (q : ℕ)
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G part
local notation "E" => P053E29Cap.Core x d S hS hAb anchor D26 hn G part q
local notation "F" => nativePairingField x d S hS hAb anchor D26 hn G part q 0

def active (a : E) (p : Carrier x d hn part) : Prop :=
  ∃ i z, z ∈ (A).domain i ∧ (A).projection i z = p ∧ a.val.val i z ≠ 0

local notation "P" => active x d n hn S hS hAb anchor G D26 part q

theorem inactive_left (a b : E) (p : Carrier x d hn part) (hp : ¬(P) a p) :
    (F) a b p = 0 := by
  obtain ⟨i,z,hz,h⟩ := (A).covers p
  have he : a.val.val i z = 0 := by
    by_contra h₁
    exact hp ⟨i,z,hz,h,h₁⟩
  rw [←h,field_zero_read x d n hn S hS hAb anchor G D26 part q a b i z hz,he]
  exact valuePair_zero_left _ _

theorem inactive_right (a b : E) (p : Carrier x d hn part) (hp : ¬(P) b p) :
    (F) a b p = 0 := by
  obtain ⟨i,z,hz,h⟩ := (A).covers p
  have he : b.val.val i z = 0 := by
    by_contra h₁
    exact hp ⟨i,z,hz,h,h₁⟩
  rw [←h,field_zero_read x d n hn S hS hAb anchor G D26 part q a b i z hz,he]
  exact valuePair_zero_right _ _

theorem active_bounded (t : Carrier x d hn part → ℝ) (ht : Continuous t) (a : E) :
    ∃ r : ℝ, ∀ p, (P) a p → |t p| ≤ r := by
  obtain ⟨K,hK,h⟩ := core_compactlySupported a.val
  obtain ⟨r,hr⟩ := (hK.image ht.abs).bddAbove
  refine ⟨r,?_⟩
  rintro p ⟨i,z,hz,he,hne⟩
  exact hr ⟨p, he ▸ (show (A).projection i z ∈ K by
    by_contra hnK
    exact hne (h i z hz hnK)),rfl⟩

#print axioms inactive_left
#print axioms inactive_right
#print axioms active_bounded
end Knot036.Atlas
end
