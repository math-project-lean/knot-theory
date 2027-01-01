import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import PointGap
import TargetOffCap
import CapSourceRead

/-! The actual cap-to-cylinder differential gap vanishes off the original
posting domain. The source has a zero germ and the target has zero value in
the same native chart. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9800
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Filter Function Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity NativeFiniteJets
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Knot036.Atlas

private theorem observed_zero (D : OriginalNativeAnalyticChannel) (i : D.atlas.Chart)
    (z : D.atlas.Model) (t : D.TargetCore) (h0 : t.1.val i z = 0)
    (h2 : t.2.val.val i z = 0) : Knot036.Cutoff.observe D i z t = 0 := by
  change (t.1.val i z Fin.elim0, t.2.val.val i z) = (0, 0)
  rw [h0, h2, ContinuousMultilinearMap.zero_apply]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (δ : ℝ)

local notation "M₀" => 2 + 2 * B.gamma / 3

namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "K" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "Kt" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "π₀" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "Ξ" => P043IncomingCylinderAtlas.charts n
local notation "Ξ₀" => P043IncomingCylinderAtlas.oldCharts
local notation "Δ" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "stamp₀" => Knot036.Atlas.Incoming.stamp


/-- The incoming source/target error has no zero-order energy outside the native posting. -/
theorem cap_gap_outside
    (BL : NativeAdjointLaws (ZU).atlas (ZU).atlasLaws (ZU).colour (ZU).adjoint)
    (s : (NU).SourceCore) (t : (NU).TargetCore) : letI := CS
    ∀ p : IncomingCylinder, p ∉ (F).source →
      targetEnergy ZU 0 (nativeCore ZU BL (runLinear K s) - runLinear Kt t) (π₀ p) = 0 := by
  letI := CS
  intro p hp
  have hTime : 2 + B.gamma ≤ p.2 := by
    apply le_of_not_gt
    intro h
    exact hp ((congrArg (fun U : Set (IncomingCylinder) => p ∈ U)
      (P043RotationIncomingCylinderPosting.toCap_source x d n S hn anchor B)).mpr h)
  obtain ⟨i,hi⟩ := (Δ).chart_cover p
  let z := Ξ i p
  have hz : z ∈ (Ξ i).target := (Ξ i).map_source hi
  have hinv : (Ξ₀ i.1).symm z = p := (Ξ i).left_inv hi
  have hStamp : stamp₀ i z = p.2 := congrArg Prod.snd hinv
  have hHigh : M₀ < stamp₀ i z := by
    rw [hStamp]
    have hpos₀ : 0 < B.gamma := B.gamma_pos
    linarith only [hTime, hpos₀]
  have hClock : ContinuousOn (stamp₀ i) (Ξ i).target :=
    continuous_snd.comp_continuousOn (Ξ i).symm.toOpenPartialHomeomorph.continuousOn
  have hTail : ∀ᶠ y in 𝓝 z, M₀ < stamp₀ i y :=
    (hClock.continuousAt ((Ξ i).open_target.mem_nhds hz)).tendsto (Ioi_mem_nhds hHigh)
  let a : (ZU).SourceCore := runLinear K s
  let b : (ZU).TargetCore := runLinear Kt t
  have hRead := toCylinder_source_read x d n hn S hS hAb anchor B D26 δ s
  have hs : a.val i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(Ξ i).open_target.mem_nhds hz, hTail] with y hy hyTail
    k036_done Knot036.Atlas.Incoming.returned_low x d n hn S hS hAb anchor B D26
      1 (oldN s) a hRead i y hy hyTail
  have ht := Knot036.Atlas.Incoming.target_low x d n hn S hS hAb anchor B D26 δ t i z hz hHigh
  have hObs : Knot036.Cutoff.observe ZU i z b = 0 :=
    observed_zero ZU i z b ht.1 ht.2
  have hNative := Knot036.Cutoff.native_vanish ZU BL i z a b hz hs hObs
  have hProjection : (ZU).atlas.projection i z = π₀ p :=
    (P043IncomingCylinderChannel.original_projection x d n hn S hS hAb anchor B D26 δ (-δ) i z).trans
      (congrArg π₀ hinv)
  k036_done (congrArg (targetEnergy ZU 0 (nativeCore ZU BL a - b)) hProjection).symm.trans hNative

#print axioms cap_gap_outside

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "K" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "Kt" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "oldN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "π₀" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "Ξ" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Ξ₀" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "Δ" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "stamp₀" => Knot036.Atlas.Outgoing.stamp x d n hn


/-- The outgoing source/target error has no zero-order energy outside the native posting. -/
theorem cap_gap_outside
    (BL : NativeAdjointLaws (ZU).atlas (ZU).atlasLaws (ZU).colour (ZU).adjoint)
    (s : (NU).SourceCore) (t : (NU).TargetCore) : letI := CS
    ∀ p : OutgoingCylinder x d n, p ∉ (F).source →
      targetEnergy ZU 0 (nativeCore ZU BL (runLinear K s) - runLinear Kt t) (π₀ p) = 0 := by
  letI := CS
  intro p hp
  have hTime : 2 + B.gamma ≤ p.2 := by
    apply le_of_not_gt
    intro h
    exact hp ((congrArg (fun U : Set (OutgoingCylinder x d n) => p ∈ U)
      (P043RotationOutgoingCylinderPosting.toCap_source x d n hn S anchor B hS)).mpr h)
  obtain ⟨i,hi⟩ := (Δ).chart_cover p
  let z := Ξ i p
  have hz : z ∈ (Ξ i).target := (Ξ i).map_source hi
  have hinv : (Ξ₀ i.1).symm z = p := (Ξ i).left_inv hi
  have hStamp : stamp₀ i z = p.2 := congrArg Prod.snd hinv
  have hHigh : M₀ < stamp₀ i z := by
    rw [hStamp]
    have hpos₀ : 0 < B.gamma := B.gamma_pos
    linarith only [hTime, hpos₀]
  have hClock : ContinuousOn (stamp₀ i) (Ξ i).target :=
    continuous_snd.comp_continuousOn (Ξ i).symm.toOpenPartialHomeomorph.continuousOn
  have hTail : ∀ᶠ y in 𝓝 z, M₀ < stamp₀ i y :=
    (hClock.continuousAt ((Ξ i).open_target.mem_nhds hz)).tendsto (Ioi_mem_nhds hHigh)
  let a : (ZU).SourceCore := runLinear K s
  let b : (ZU).TargetCore := runLinear Kt t
  have hRead := toCylinder_source_read x d n hn S hS hAb anchor B D26 δ s
  have hs : a.val i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(Ξ i).open_target.mem_nhds hz, hTail] with y hy hyTail
    k036_done Knot036.Atlas.Outgoing.returned_low x d n hn S hS hAb anchor B D26
      1 (oldN s) a hRead i y hy hyTail
  have ht := Knot036.Atlas.Outgoing.target_low x d n hn S hS hAb anchor B D26 δ t i z hz hHigh
  have hObs : Knot036.Cutoff.observe ZU i z b = 0 :=
    observed_zero ZU i z b ht.1 ht.2
  have hNative := Knot036.Cutoff.native_vanish ZU BL i z a b hz hs hObs
  have hProjection : (ZU).atlas.projection i z = π₀ p :=
    (P043OutgoingCylinderChannel.original_projection x d n hn S hS hAb anchor B D26 δ (-δ) i z).trans
      (congrArg π₀ hinv)
  k036_done (congrArg (targetEnergy ZU 0 (nativeCore ZU BL a - b)) hProjection).symm.trans hNative

#print axioms cap_gap_outside

end Outgoing


end Knot036.Back
end
