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
import GlobalOrderedBack
import ScatterRead
import CapSourceRead
import LocalTargetBack
import NativeTargetBack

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
local notation "fZ" => P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor B
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j
local notation "oldN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26
local notation "CN" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "QCap" q => P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor B D26 q
local notation "QCyl" q => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor B D26 q


theorem outgoing_scatter (q : ℕ) (s : QCap q) (r : QCyl q)
    (h : oldZ r = runLinear (scatter q) (oldN s)) :
    letI := CS
    ∀ (i : P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS)
      (j : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : E4),
      z ∈ (P043OutgoingCylinderAtlas.charts x d n hn j).target →
      z ∈ (cylinderToCap[i.1,j.1]).source →
      cylinderToCap[i.1,j.1] z ∈ (P043OutgoingPhysical.charts x d n hn S anchor B hS i).target →
      ∀ v : Fin q → E4,
        r.val j z v = fZ ((D j.1).symm z) • s.val i (cylinderToCap[i.1,j.1] z)
          (fun a => fderiv ℝ (cylinderToCap[i.1,j.1]) z (v a)) := by
  letI := CS
  intro i j z hz hφ hi v
  let φ := cylinderToCap[i.1,j.1]
  let u := fun a : Fin q => fderiv ℝ φ z (v a)
  let a := fZ ((D j.1).symm z)
  have hCylinder := Atlas.Outgoing.old_read x d n hn S hS hAb anchor B D26 q r j z hz
  have hCylinderAt := congrArg (fun L : NativeOrdered 4 q Col => L v) hCylinder
  have hCopy := congrArg
    (fun t : P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor q =>
      t.val j.1 z v) h
  have hScatter := scatter_read x d n hn S hS hAb anchor B q (oldN s) i.1 j.1 z hφ v
  let act := P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn B
  have hZero := P043OutgoingPhysical.base_zero x d n hn S anchor B hS
  have hAdd := P043OutgoingPhysical.base_add x d n hn S anchor B hS
  have hType := P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
  have hCap := P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26
    (𝓡 4) CN (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS)
    act hZero hAdd hType (P043OutgoingPhysical.coverData x d n hn S anchor B hS) s i (φ z) hi
  have hCapAt : (oldN s).val i.1 (φ z) u = s.val i (φ z) u := by
    k036_done congrArg (fun L : NativeOrdered 4 q Col => L u) hCap
  have hScaled := congrArg (fun value : Col => a • value) hCapAt
  k036_done hCylinderAt.symm.trans (hCopy.trans (hScatter.trans hScaled))

#print axioms outgoing_scatter

end Knot036.Back.Outgoing
end
