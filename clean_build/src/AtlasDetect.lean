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
import PostedReturn
import LocalTargetBack
import NativeTargetBack
import OldCylinderDual
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000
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
  let _ := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData
variable (w : Paired x d n S hn anchor)

private theorem circleRead {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {a b c : V} {f g : ℝ} (ha : a = g ^ 2 • c) (hb : b = f ^ 2 • c)
    (hfg : f ^ 2 + g ^ 2 = 1) : a + b = c := by
  rw [ha, hb, ← add_smul, add_comm, hfg, one_smul]

namespace Incoming

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .incomingCylinder j
local notation "Y" => IncomingCylinder
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "act" => incomingCylinderFiniteDiffeomorph n
local notation "az" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "aa" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ao" => P043PhysicalCylinderProjection.Incoming.orbit_type n

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "dep" => deep
local notation "go" => gIncoming x d n S hn anchor w.B
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
local notation "cvZ" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)


local notation "knownA" => P043OriginalIncomingCylinderLocal.known x d n


local notation "dZ" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "fZ" => fIncoming x d n S hn anchor w.B

theorem deep_or_small (p : Y) (hp : p ∈ knownA) : p.2 < 2 ∨ ∃ q : dep, q.val = p := by
  by_cases ht : p.2 < 2
  · exact Or.inl ht
  right
  have ht₁ : (1 : ℝ) < p.2 := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_of_not_gt ht)
  have hreg := hp.resolve_left ht
  exact ⟨⟨p,fun h => hreg ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n p.1).mpr h),ht₁⟩,rfl⟩

theorem old_injective (r : ℕ) :
    Function.Injective (@P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S _ hS hAb anchor w.B D26 r) := by
  k036_done Knot036.Back.Local.ordered_injective x d S hS hAb anchor D26 (I₀) (oldC) (cvZ)
    (act) (az) (aa) (ao) (dZ) r

theorem detect_old {r : ℕ} (s t : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = (TT) ((oldZ) t) p v) :
    s = t := by
  apply old_injective x d n hn S hS hAb anchor D26 w r
  exact P043NativeLocalTensorCore.core_ext_on_tangent x d S hS hAb anchor (I₀) (oldC) (cvZ) knownA
    (P043OriginalIncomingCylinderCore.chart_dense x d n S hS anchor hn w)
    _ _ (fun p hp => ContinuousMultilinearMap.ext (h p hp))

private theorem old_sum {r : ℕ} (s t : (ZZ) r) :
    (oldZ) (s+t) = (oldZ) s + (oldZ) t := by
  let E₁ := P043RotationRestrictedCore.equivalence x d S hS hAb anchor
    (I₀) (oldC) (cvZ) (act) (az) (aa) (ao) (q:=r)
  let F₁ := P043RotationLocalCore.equivalence x d S hS hAb anchor D26
    (I₀) (newC) (act) (dZ) (q:=r)
  have he := congrArg (fun a => E₁.symm (Subtype.val a)) (F₁.symm.map_add s t)
  have hf := E₁.symm.map_add (F₁.symm s).val (F₁.symm t).val
  k036_done he.trans hf

private theorem old_zero (r : ℕ) : (oldZ) (0 : (ZZ) r) = 0 := by
  let E₁ := P043RotationRestrictedCore.equivalence x d S hS hAb anchor
    (I₀) (oldC) (cvZ) (act) (az) (aa) (ao) (q:=r)
  let F₁ := P043RotationLocalCore.equivalence x d S hS hAb anchor D26
    (I₀) (newC) (act) (dZ) (q:=r)
  have he := congrArg (fun a => E₁.symm (Subtype.val a)) F₁.symm.map_zero
  have hf := E₁.symm.map_zero
  k036_done he.trans hf

theorem detect_zero {r : ℕ} (s : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = 0) :
    s = 0 := by
  apply detect_old x d n hn S hS hAb anchor D26 w s 0
  intro p hp v
  have hz := old_zero x d n hn S hS hAb anchor D26 w r
  have he := congrArg (fun y => (TT) y p v) hz
  refine Eq.trans ?_ he.symm
  p053_kernel_application (h p hp v) []

theorem detect_sum {r : ℕ} (s t u : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = (go) p ^ 2 • (TT) ((oldZ) u) p v)
    (k : ∀ p v, (TT) ((oldZ) t) p v = (fZ) p ^ 2 • (TT) ((oldZ) u) p v) :
    s+t = u := by
  apply detect_old x d n hn S hS hAb anchor D26 w (s+t) u
  intro p hp v
  have h₀ := congrArg (fun y => (TT) y p v) (old_sum x d n hn S hS hAb anchor D26 w s t)
  have hu := incoming_circle x d n S hn anchor w.B p
  refine h₀.trans ?_
  p053_kernel_application (circleRead (h p hp v) (k p v) hu) []

#print axioms deep_or_small
#print axioms old_injective
#print axioms detect_old
#print axioms detect_zero
#print axioms detect_sum

end Incoming

namespace Outgoing

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .outgoingCylinder j
local notation "Y" => OutgoingCylinder x d n
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "act" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "az" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "aa" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ao" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "dep" => deep x d n
local notation "go" => gOutgoing x d n S hn anchor w.B
local notation "ZZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "cvZ" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)


local notation "knownA" => P043OriginalOutgoingCylinderLocal.known x d n


local notation "dZ" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "fZ" => fOutgoing x d n S hn anchor w.B

theorem deep_or_small (p : Y) (hp : p ∈ knownA) : p.2 < 2 ∨ ∃ q : dep, q.val = p := by
  by_cases ht : p.2 < 2
  · exact Or.inl ht
  right
  have ht₁ : (1 : ℝ) < p.2 := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_of_not_gt ht)
  have hreg := hp.resolve_left ht
  exact ⟨⟨p,hreg,ht₁⟩,rfl⟩

theorem old_injective (r : ℕ) :
    Function.Injective (@P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S _ hS hAb anchor w.B D26 r) := by
  k036_done Knot036.Back.Local.ordered_injective x d S hS hAb anchor D26 (I₀) (oldC) (cvZ)
    (act) (az) (aa) (ao) (dZ) r

theorem detect_old {r : ℕ} (s t : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = (TT) ((oldZ) t) p v) :
    s = t := by
  apply old_injective x d n hn S hS hAb anchor D26 w r
  exact P043NativeLocalTensorCore.core_ext_on_tangent x d S hS hAb anchor (I₀) (oldC) (cvZ) knownA
    (P043OriginalOutgoingCylinderCore.chart_dense x d n S hS anchor hn w)
    _ _ (fun p hp => ContinuousMultilinearMap.ext (h p hp))

private theorem old_sum {r : ℕ} (s t : (ZZ) r) :
    (oldZ) (s+t) = (oldZ) s + (oldZ) t := by
  let E₁ := P043RotationRestrictedCore.equivalence x d S hS hAb anchor
    (I₀) (oldC) (cvZ) (act) (az) (aa) (ao) (q:=r)
  let F₁ := P043RotationLocalCore.equivalence x d S hS hAb anchor D26
    (I₀) (newC) (act) (dZ) (q:=r)
  have he := congrArg (fun a => E₁.symm (Subtype.val a)) (F₁.symm.map_add s t)
  have hf := E₁.symm.map_add (F₁.symm s).val (F₁.symm t).val
  k036_done he.trans hf

private theorem old_zero (r : ℕ) : (oldZ) (0 : (ZZ) r) = 0 := by
  let E₁ := P043RotationRestrictedCore.equivalence x d S hS hAb anchor
    (I₀) (oldC) (cvZ) (act) (az) (aa) (ao) (q:=r)
  let F₁ := P043RotationLocalCore.equivalence x d S hS hAb anchor D26
    (I₀) (newC) (act) (dZ) (q:=r)
  have he := congrArg (fun a => E₁.symm (Subtype.val a)) F₁.symm.map_zero
  have hf := E₁.symm.map_zero
  k036_done he.trans hf

theorem detect_zero {r : ℕ} (s : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = 0) :
    s = 0 := by
  apply detect_old x d n hn S hS hAb anchor D26 w s 0
  intro p hp v
  have hz := old_zero x d n hn S hS hAb anchor D26 w r
  have he := congrArg (fun y => (TT) y p v) hz
  refine Eq.trans ?_ he.symm
  p053_kernel_application (h p hp v) []

theorem detect_sum {r : ℕ} (s t u : (ZZ) r)
    (h : ∀ p, p ∈ knownA → ∀ v, (TT) ((oldZ) s) p v = (go) p ^ 2 • (TT) ((oldZ) u) p v)
    (k : ∀ p v, (TT) ((oldZ) t) p v = (fZ) p ^ 2 • (TT) ((oldZ) u) p v) :
    s+t = u := by
  apply detect_old x d n hn S hS hAb anchor D26 w (s+t) u
  intro p hp v
  have h₀ := congrArg (fun y => (TT) y p v) (old_sum x d n hn S hS hAb anchor D26 w s t)
  have hu := outgoing_circle x d n S hn anchor w.B p
  refine h₀.trans ?_
  p053_kernel_application (circleRead (h p hp v) (k p v) hu) []

#print axioms deep_or_small
#print axioms old_injective
#print axioms detect_old
#print axioms detect_zero
#print axioms detect_sum

end Outgoing

end Knot036.Atlas
end
