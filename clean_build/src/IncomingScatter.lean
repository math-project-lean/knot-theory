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

/-! Read the incoming refined cylinder field in the original radial
coordinates of the physical cap. -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9600
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationNativeCoordinates NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "fZ" => P043RotationPhysicalCutoff.fIncoming x d n S hn anchor B
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) SphereTimeModel C D F i j


/-- The refined cylinder copy in the actual one-chart physical incoming cap coordinates. -/
theorem incoming_scatter (q : ℕ)
    (s : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 q)
    (r : P043RotationCylinderRefinementEnergy.Incoming.QuotientCore
      x d n hn S hS hAb anchor B D26 q)
    (h : oldZ r = runLinear (scatter q) (oldN s)) :
    letI := CS
    ∀ (i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart)
      (j : P043IncomingCylinderAtlas.ChartIndex) (z : E4),
      z ∈ (P043IncomingCylinderAtlas.charts n j).target →
      z ∈ (cylinderToCap[i,j.1]).source → ∀ v : Fin q → E4,
        let φ : E4 → E4 := fun y => localToGlobal (𝓡 4) C L i (cylinderToCap[i,j.1] y)
        r.val j z v = fZ ((D j.1).symm z) • s.val () (φ z)
          (fun a => fderiv ℝ φ z (v a)) := by
  letI := CS
  intro i j z hz hφ v
  let Ψ := cylinderToCap[i,j.1]
  let Λ := localToGlobal (𝓡 4) C L i
  let φ : E4 → E4 := fun y => Λ (Ψ y)
  have hTarget : Ψ z ∈ (C i).target := (C i).map_source hφ.2.2
  have hΛ : Ψ z ∈ Λ.source :=
    (congrArg (fun U : Set E4 => Ψ z ∈ U) (localToGlobal_source (𝓡 4) C L i)).mpr hTarget
  have hDiffΨ : DifferentiableAt ℝ Ψ z :=
    (Ψ.contMDiffOn_toFun.contDiffOn.contDiffAt (Ψ.open_source.mem_nhds hφ)).differentiableAt
      (by simp)
  have hDiffΛ : DifferentiableAt ℝ Λ (Ψ z) :=
    (Λ.contMDiffOn_toFun.contDiffOn.contDiffAt (Λ.open_source.mem_nhds hΛ)).differentiableAt
      (by simp)
  have hDerivative : fderiv ℝ φ z =
      (fderiv ℝ Λ (Ψ z)).comp (fderiv ℝ Ψ z) :=
    fderiv_comp z hDiffΛ hDiffΨ
  let inputs : Fin q → E4 := fun a => fderiv ℝ Ψ z (v a)
  have hSlots :
      (fun a => fderiv ℝ Λ (Ψ z) (inputs a)) =
        (fun a => fderiv ℝ φ z (v a)) :=
    funext (fun a => (congrArg (fun T : E4 →L[ℝ] E4 => T (v a)) hDerivative).symm)
  have hRef := Knot036.Atlas.Incoming.old_read x d n hn S hS hAb anchor B D26 q r j z hz
  have hOld := congrArg (fun T : NativeOrdered 4 q Col => T v) hRef
  have hPost := congrArg
    (fun T : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor q => T.val j.1 z v) h
  have hRead := scatter_read x d n hn S hS hAb anchor B q (oldN s) i j.1 z hφ v
  have hCap : (oldN s).val i (Ψ z) inputs =
      s.val () (φ z) (fun a => fderiv ℝ Λ (Ψ z) (inputs a)) := by
    k036_done pullFamily_read x d S hS hAb anchor (𝓡 4) C L (s.val ()) i (Ψ z) hTarget inputs
  have hInputs := congrArg (fun w : Fin q → E4 => s.val () (φ z) w) hSlots
  have hScale := congrArg (fun a : Col => fZ ((D j.1).symm z) • a) (hCap.trans hInputs)
  k036_done hOld.symm.trans (hPost.trans (hRead.trans hScale))


#print axioms incoming_scatter
end Knot036.Back.Incoming
end
