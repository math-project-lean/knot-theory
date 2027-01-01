import TailEntry
import OriginalTargetTail
import CylinderTravelEscape
import K036TargetReadbacks
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import TargetOffCap
import SourceOffCap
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


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "NC" => P037OrientedGeometry.charts (𝓡 4) N₀ cal
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
local notation "base" => shortFiniteDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le n

local notation "cap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3

local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "TZ" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

local notation "W" => travels x d n hn S hS hAb anchor G D26 δ
local notation "BLaw" => NativeAdjointLaws (C).atlas (C).atlasLaws (C).colour (C).adjoint

theorem source_vanish (BL : BLaw) (a : (C).SourceCore) :
    ∀ᶠ k : ℕ in atTop, runLinear (TC) ((((W) BL).R k).u a) = (0 : (cap).SourceCore) := by
  filter_upwards [source_escape x d n hn S hS hAb anchor G D26 δ BL a (M₀)] with k hk
  k036_done source_zero x d n hn S hS hAb anchor G D26 δ ((((W) BL).R k).u a) hk

theorem target_vanish (BL : BLaw) (b : (C).TargetCore) :
    ∀ᶠ k : ℕ in atTop, ∀ a : (cap).TargetCore,
      ⟪(NativeGraph.piece (C) BL).tgt (((W) BL).undoT k (runLinear (TZ) a)),
        (NativeGraph.piece (C) BL).tgt b⟫_ℝ = 0 := by
  filter_upwards [target_escape x d n hn S hS hAb anchor G D26 δ BL b (M₀)] with k hk
  intro a
  have hl := low_on_channel x d n hn S hS hAb anchor G D26 δ (M₀) (runLinear (TZ) a) (target_low x d n hn S hS hAb anchor G D26 δ a)
  k036_done hk (runLinear (TZ) a) hl

#print axioms source_vanish
#print axioms target_vanish

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "NC" => P043OutgoingPhysical.oldCharts x d n hn S anchor G hS
local notation "ncv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor G hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn G

local notation "cap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3

local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "TZ" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

local notation "W" => travels x d n hn S hS hAb anchor G D26 δ
local notation "BLaw" => NativeAdjointLaws (C).atlas (C).atlasLaws (C).colour (C).adjoint

theorem source_vanish (BL : BLaw) (a : (C).SourceCore) :
    ∀ᶠ k : ℕ in atTop, runLinear (TC) ((((W) BL).R k).u a) = (0 : (cap).SourceCore) := by
  filter_upwards [source_escape x d n hn S hS hAb anchor G D26 δ BL a (M₀)] with k hk
  k036_done source_zero x d n hn S hS hAb anchor G D26 δ ((((W) BL).R k).u a) hk

theorem target_vanish (BL : BLaw) (b : (C).TargetCore) :
    ∀ᶠ k : ℕ in atTop, ∀ a : (cap).TargetCore,
      ⟪(NativeGraph.piece (C) BL).tgt (((W) BL).undoT k (runLinear (TZ) a)),
        (NativeGraph.piece (C) BL).tgt b⟫_ℝ = 0 := by
  filter_upwards [target_escape x d n hn S hS hAb anchor G D26 δ BL b (M₀)] with k hk
  intro a
  have hl := low_on_channel x d n hn S hS hAb anchor G D26 δ (M₀) (runLinear (TZ) a) (target_low x d n hn S hS hAb anchor G D26 δ a)
  k036_done hk (runLinear (TZ) a) hl

#print axioms source_vanish
#print axioms target_vanish

end Outgoing
end Knot036.Atlas
end
