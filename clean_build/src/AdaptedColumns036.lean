import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
import RestrictedAxis036
import SplittingColumns036
import BlockSign036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import FiniteCoordinates036
import ConeChange036
import PhasePower036
import CoarseGerm036
import SiteAnchor036
import SubtypeRoots036
import NaturalFrame036
import ChartRepresentation036
import ConeSlope036
import AreaDomain036
import TangentLocal036
import TangentPush036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 935000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001




open Manifold
open scoped Manifold
open GP031050
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

local notation "Nat0" => TE09ActualNormal.normalAtlas x d n S hn w.Q.D7

local instance : T2Space (Σx) := inferInstanceAs (T2Space ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion))
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : ChartedSpace TE09.Plane (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance (s : Σx) : AddCommGroup (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (AddCommGroup (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))
local instance (s : Σx) : Module ℝ (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (Module ℝ (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))



local notation "G₃" => GP03.actual x d n S hn w.Q.D7
local notation "O₄" => TE09NormalDensity.actualAmbientOrientation x d n S hn w.Q.D7 (G₃)

private theorem mapped_basis_ray (T : Axis2 ≃ₗ[ℝ] Axis2) (R : (Fin 2 → Axis2) → Prop)
    (h : R (fun i => T (EuclideanSpace.basisFun (Fin 2) ℝ i))) :
    R ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map T) := by
  have he : (⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map T) : Fin 2 → Axis2) =
      (fun i => T (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    funext i
    exact Module.Basis.map_apply _ _ _
  exact (congrArg R he).mpr h

private theorem oriented_split_columns {F : Type*} [AddCommGroup F] [Module ℝ F]
    (split : (Axis2 × F) ≃ₗ[ℝ] Plane) (T : Axis2 ≃ₗ[ℝ] Axis2)
    (N : Axis2 ≃ₗ[ℝ] F) (U : Axis2 →L[ℝ] Plane) (V : F →ₗ[ℝ] Plane)
    (P : (Fin 4 → Plane) → Prop)
    (hs : ∀ v w, split (v, w) = U v + V w)
    (hp : let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          P ⇑((((e.map T).prod (e.map N)).map split).reindex finSumFinEquiv)) :
    ∃ L : TangentMat,
      (∀ v, L (axisBase v) = U (T v)) ∧
      (∀ v, L (axisNorm v) = V (N v)) ∧
      P (fun i => L (unit i)) := by
  obtain ⟨L,hA,hN,hD⟩ := splitting_columns split T N
  refine ⟨L, ?_, ?_, (congrArg P hD).mpr hp⟩
  · intro v
    rw [hA, hs, map_zero, add_zero]
  · intro v
    rw [hN, hs, map_zero, zero_add]

set_option maxHeartbeats 2400000 in
theorem oriented_columns (j : (Nat0).Index) (y : Σx) (hy : y ∈ ((Nat0).chart j).base.source) :
    let c := (Nat0).chart j
    let k : TE09.SmoothBaseChart (Σx) := ⟨c.base, c.base_smooth⟩
    ∃ L : TangentMat,
      (∀ v, L (axisBase v) = surface_lift x d n S y (tag_back k y v)) ∧
      (∀ v, L (axisNorm v) = GP041070.normalOrthogonalLift x d n S y ((c.frame y).symm v)) ∧
      0 < (O₄).topForm y.val (fun i => L (unit i)) := by
  let c := (Nat0).chart j
  let k : TE09.SmoothBaseChart (Σx) := ⟨c.base, c.base_smooth⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let split := GP041070.tangentNormalSplitting x d n S hn w.Q.D7 (G₃) y
  let T := (tag_back k y).toLinearEquiv
  let R := GP031059.actualSigmaRay x d S.completion
    (GP031044Record.actual_same_completion x d n S) y
  have hBase := TE09ActualNormal.normalAtlas_base_calibrated x d n S hn w.Q.D7 j y hy
  have hRay := mapped_basis_ray T R hBase
  have hPos := TE09ActualNormal.positive_ambient_adaptedBasis x d n S hn w.Q.D7 j y hy
    (e.toBasis.map T) hRay
  let P : (Fin 4 → Plane) → Prop := fun b => 0 < (O₄).topForm y.val b
  have hs := GP041070.tangentNormalSplitting_apply x d n S hn w.Q.D7 (G₃) y
  k036_done oriented_split_columns split T (c.frame y).symm (surface_lift x d n S y)
    (GP041070.normalOrthogonalLift x d n S y) P hs hPos

#print axioms oriented_columns
end Knot036.Chart
end
