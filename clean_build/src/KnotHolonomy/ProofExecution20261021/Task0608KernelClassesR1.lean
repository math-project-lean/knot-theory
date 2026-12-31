import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel
import KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
import KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology
import KnotHolonomy.Dots.Development.FlatCorrespondence.OriginalDeRhamEquivalence
import Mathlib.MeasureTheory.Function.L2Space

/-!
6.8 actual kernel classes: mutable implementation of the fixed preformal model.

The legacy LocalWeakPrimitive import supplies only the exact ballMean Data used
by the frozen ScalarG closure. No source-only local_weak_primitive theorem is
consumed below. Its finite proof remains a separate implementation obligation.
The Prop definitions forwardClassGoal/closedForwardClassGoal record the exact
intended target; declaring them does not assert their truth.

No final Phi is implemented here: it belongs to the Root whole module and may
consume the Measure module. This module never imports Measure.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration
open FlatCorrespondence RepresentationDeformation
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.Task0608KernelClasses

def fixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop :=
  (
    S.Countable ∧
    (∀ p : Complement K,
      0 < Rgeom p ∧
      Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (Rgeom p) ⊆
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p) ∧
    (∀ i : S,
      let p := i.val
      let R := Rgeom p
      let r := R / 2
      let κ := fun q : Complement K =>
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
          (complementCoordinates K z0 q)
      let U := (complementSimplyConnectedOpenCover K).baseSet
        ((complementSimplyConnectedOpenCover K).indexAt p)
      let W :=
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R
      0 < r ∧ r < R ∧
      D.baseSet i =
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
      p ∈ D.baseSet i ∧ D.baseSet i ⊆ W ∧ IsOpen W ∧ IsSimplyConnected W ∧
      IsCompact
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ∧
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ⊆ U ∧
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ''
        D.baseSet i = Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
      (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R,
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x ∈ U ∧
        κ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x) =
          x + κ p) ∧
      (∀ q : Complement K,
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p q) = q)) ∧
    (∀ i j : S, ∀ q : Complement K,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val q =
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 j.val q +
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 j.val -
            _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 i.val)) ∧
    (∀ t : Finset S, t.Nonempty → (⋂ i ∈ t, D.baseSet i).Nonempty →
      IsSimplyConnected (⋂ i ∈ t, D.baseSet i))
  )

theorem fixedGeometry_value_rfl
    (K : Representative)
    (z0 : Circle)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) :
    fixedGeometry K z0 Rgeom S D =
      (
  (
    S.Countable ∧
    (∀ p : Complement K,
      0 < Rgeom p ∧
      Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (Rgeom p) ⊆
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p) ∧
    (∀ i : S,
      let p := i.val
      let R := Rgeom p
      let r := R / 2
      let κ := fun q : Complement K =>
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
          (complementCoordinates K z0 q)
      let U := (complementSimplyConnectedOpenCover K).baseSet
        ((complementSimplyConnectedOpenCover K).indexAt p)
      let W :=
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R
      0 < r ∧ r < R ∧
      D.baseSet i =
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
      p ∈ D.baseSet i ∧ D.baseSet i ⊆ W ∧ IsOpen W ∧ IsSimplyConnected W ∧
      IsCompact
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
          Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ∧
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ⊆ U ∧
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ''
        D.baseSet i = Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
      (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R,
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x ∈ U ∧
        κ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x) =
          x + κ p) ∧
      (∀ q : Complement K,
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p q) = q)) ∧
    (∀ i j : S, ∀ q : Complement K,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val q =
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 j.val q +
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 j.val -
            _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 i.val)) ∧
    (∀ t : Finset S, t.Nonempty → (⋂ i ∈ t, D.baseSet i).Nonempty →
      IsSimplyConnected (⋂ i ∈ t, D.baseSet i))
  ) : Prop) := rfl



def weakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop :=
  (
    let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r)
    let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
    AEStronglyMeasurable Q μ ∧ Integrable (fun x => ‖Q x‖ ^ 2) μ ∧
    ∀ (k : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r →
      (∫ x, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂μ) =
        -(∫ x, inner ℝ (a k x) v * φ x ∂μ)
  )

theorem weakPrimitive_value_rfl
    (r : ℝ)
    (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) :
    weakPrimitive r a Q =
      (
  (
    let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r)
    let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
    AEStronglyMeasurable Q μ ∧ Integrable (fun x => ‖Q x‖ ^ 2) μ ∧
    ∀ (k : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r →
      (∫ x, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂μ) =
        -(∫ x, inner ℝ (a k x) v * φ x ∂μ)
  ) : Prop) := rfl



def nativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop :=
  (
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nq hNq =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
    (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
    ∀ i : S,
      let R := Rgeom i.val
      let a :=
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
          K z0 A hA hreg hflat b i.val Nq
      let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R)
      let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
      (∀ k : Fin 3, AEStronglyMeasurable (a k) μ ∧
        Integrable (fun x => ‖a k x‖ ^ 2) μ) ∧
      (∀ (k l : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R →
        (∫ x, inner ℝ (a l x) v * fderiv ℝ φ x (e k) ∂μ) =
          (∫ x, inner ℝ (a k x) v * fderiv ℝ φ x (e l) ∂μ))
  )

theorem nativeWitness_value_rfl
    (K : Representative)
    (nu : ℝ)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u =
      (
  (
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nq hNq =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
    (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
    ∀ i : S,
      let R := Rgeom i.val
      let a :=
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
          K z0 A hA hreg hflat b i.val Nq
      let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R)
      let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
      (∀ k : Fin 3, AEStronglyMeasurable (a k) μ ∧
        Integrable (fun x => ‖a k x‖ ^ 2) μ) ∧
      (∀ (k l : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R →
        (∫ x, inner ℝ (a l x) v * fderiv ℝ φ x (e k) ∂μ) =
          (∫ x, inner ℝ (a k x) v * fderiv ℝ φ x (e l) ∂μ))
  ) : Prop) := rfl



def fixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop :=
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hAr hflat
    let Upar := complementParallelFrame K A hA hAr hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)) ∧
    (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
      complementTransportedFrame K A hA hAr hflat b
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val) p = R i p * B i) ∧
    (∀ (i j : S) (p : Complement K),
      representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
      (adjointBundleCore D P0 rho).coordChange i j p =
        (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
      ∀ v : su2, (adjointBundleCore D P0 rho).coordChange i j p v =
        adjointLinear ((R j p)⁻¹ * R i p) v)
  )

theorem fixedFrames_value_rfl
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) :
    fixedFrames K A hA hreg hflat b S D B =
      (
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hAr hflat
    let Upar := complementParallelFrame K A hA hAr hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)) ∧
    (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
      complementTransportedFrame K A hA hAr hflat b
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val) p = R i p * B i) ∧
    (∀ (i j : S) (p : Complement K),
      representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
      (adjointBundleCore D P0 rho).coordChange i j p =
        (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
      ∀ v : su2, (adjointBundleCore D P0 rho).coordChange i j p v =
        adjointLinear ((R j p)⁻¹ * R i p) v)
  ) : Prop) := rfl



def realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop :=
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let Z := adjointBundleCore D P0 rho
    let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
    fun c =>
      ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
        (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
        nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
        ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
          (∀ i : S, weakPrimitive (Rgeom i.val / 2)
            (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
              K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
          (normalize = true → ∀ i : S,
            _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
              (Rgeom i.val / 2) (Q i) = 0) ∧
          ∃ qhat : S → Complement K → su2,
            (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
              (fun p => J
                (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
                  (B i : Matrix2)
                  (Q i
                    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
                      K z0 i.val p))))) ∧
            ∃ hshift : ∀ i j : S, IsLocallyConstant
                (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
                  _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveShift Z qhat i j x.val),
              _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalDeRhamToGroupH1
                K A hA hAr hflat b P0 c =
              groupCohomology.H1π (adjointRep rho)
                (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveMonodromyCocycle
                  D P0 rho qhat hshift)
  )

theorem realizes_value_rfl
    (normalize : Bool)
    (K : Representative)
    (nu : ℝ)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    realizes normalize K nu z0 A hA hreg hflat b Rgeom S D B u =
      (
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let Z := adjointBundleCore D P0 rho
    let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
    fun c =>
      ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
        (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
        nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
        ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
          (∀ i : S, weakPrimitive (Rgeom i.val / 2)
            (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
              K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
          (normalize = true → ∀ i : S,
            _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
              (Rgeom i.val / 2) (Q i) = 0) ∧
          ∃ qhat : S → Complement K → su2,
            (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
              (fun p => J
                (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
                  (B i : Matrix2)
                  (Q i
                    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
                      K z0 i.val p))))) ∧
            ∃ hshift : ∀ i j : S, IsLocallyConstant
                (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
                  _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveShift Z qhat i j x.val),
              _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalDeRhamToGroupH1
                K A hA hAr hflat b P0 c =
              groupCohomology.H1π (adjointRep rho)
                (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveMonodromyCocycle
                  D P0 rho qhat hshift)
  ) : let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop) := rfl



def forwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop :=
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
    ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
      (D : SimplyConnectedOpenCover (Complement K) S),
      fixedGeometry K z0 Rgeom S D ∧
      ∃ Bframe : S → SU2,
        fixedFrames K A hA hreg hflat b S D Bframe ∧
        ∃ L : T.ker →ₗ[ℝ]
            _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
          (∀ u : T.ker,
            realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
          (∀ (u : T.ker)
            (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
            realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
          (∀ (u : T.ker)
            (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
            realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
          (∀ (u : T.ker)
            (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA)
            (NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
            (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB),
            (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
              _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
                ((NB p).2 v) = B.val p v) →
            _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB =
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
                _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                  K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) →
            L u =
              (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms
                K A hA hAr).mkQ B)
  )

theorem forwardClassGoal_value_rfl
    (K : Representative)
    {nu : ℝ}
    (hnu : 0 < nu)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K) :
    forwardClassGoal K (nu := nu) hnu z0 A hA hreg hflat b =
      (
  (
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
    ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
      (D : SimplyConnectedOpenCover (Complement K) S),
      fixedGeometry K z0 Rgeom S D ∧
      ∃ Bframe : S → SU2,
        fixedFrames K A hA hreg hflat b S D Bframe ∧
        ∃ L : T.ker →ₗ[ℝ]
            _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
          (∀ u : T.ker,
            realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
          (∀ (u : T.ker)
            (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
            realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
          (∀ (u : T.ker)
            (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
            realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
          (∀ (u : T.ker)
            (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA)
            (NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
            (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB),
            (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
              _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
                ((NB p).2 v) = B.val p v) →
            _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB =
              (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
                _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                  K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) →
            L u =
              (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms
                K A hA hAr).mkQ B)
  ) : Prop) := rfl



def closedForwardClassGoal : Prop :=
  (
    ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
      (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (hA : ∀ p v, A p v ∈ su2)
      (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
      (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
      forwardClassGoal K hnu z0 A hA hreg hflat b
  )

theorem closedForwardClassGoal_value_rfl :
    closedForwardClassGoal =
      (
  (
    ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
      (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (hA : ∀ p v, A p v ∈ su2)
      (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
      (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
      forwardClassGoal K hnu z0 A hA hreg hflat b
  ) : Prop) := rfl



abbrev NativeR3 : Type :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3

theorem NativeR3_value_rfl :
    NativeR3 =
      (
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 : Type) := rfl



abbrev NativeHSU2 : Type :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2

theorem NativeHSU2_value_rfl :
    NativeHSU2 =
      (
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 : Type) := rfl



def WeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

   Σ Q : S → NativeR3 → NativeHSU2,
    { qhat : S → Complement K → su2 //
     (∀ i : S, weakPrimitive (Rgeom i.val / 2)
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
     (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
      (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
       (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
     (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
      primitiveShift Z qhat i j x.val)) }

theorem WeakFamily_value_rfl
    (K : Representative)
    (nu : ℝ)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (Bframe : S → SU2)
    (Nq : NativeField K) :
    WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq =
      (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

   Σ Q : S → NativeR3 → NativeHSU2,
    { qhat : S → Complement K → su2 //
     (∀ i : S, weakPrimitive (Rgeom i.val / 2)
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
     (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
      (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
       (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
     (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
      primitiveShift Z qhat i j x.val)) } : Type) := rfl



def familyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

  (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
   (groupCohomology.H1π (adjointRep rho)
    (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))

theorem familyClass_value_rfl
    (K : Representative)
    (nu : ℝ)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (Bframe : S → SU2)
    (Nq : NativeField K)
    (F : WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
    familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F =
      (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

  (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
   (groupCohomology.H1π (adjointRep rho)
    (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2)) : (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
 ComplementOriginalNativeDeRhamH1 K A hA hAr)) := rfl



def localPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → NativeHSU2) : Prop :=
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

  AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
  ∀ i : S, weakPrimitive (Rgeom i.val / 2)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
   (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
  ((complementTransportedFrame K A hA hAr hflat b
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
  (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))

theorem localPotential_value_rfl
    (K : Representative)
    (nu : ℝ)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (Bframe : S → SU2)
    (Nq : NativeField K)
    (f : Complement K → NativeHSU2) :
    localPotential K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq f =
      (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := (by simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg);
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho

  AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
  ∀ i : S, weakPrimitive (Rgeom i.val / 2)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
   (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
  ((complementTransportedFrame K A hA hAr hflat b
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
  (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x))) : Prop) := rfl



theorem NativeR3_whole_rfl :
    NativeR3 =
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := rfl

theorem NativeHSU2_whole_rfl :
    NativeHSU2 =
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := rfl

/- Plain-text integration snippet only. No Lean process was run. -/
-- Required direct import: Mathlib.LinearAlgebra.LinearPMap
-- Insert inside the consumer namespace. R := ℝ gives the fixed 6.8 dictionary.

universe uR uE

section DomainKernelDictionary

variable {R : Type uR} [Ring R]
  {E : Type uE} [AddCommGroup E] [Module R E]

private def domainKernelMap (T : E →ₗ.[R] E) : T.toFun.ker →ₗ[R] T.ker where
  toFun x := ⟨(x.val : E),
    (LinearPMap.mem_ker_iff (f := T)).mpr ⟨x.val, rfl, x.property⟩⟩
  map_add' x y := Subtype.ext rfl
  map_smul' r x := Subtype.ext rfl

private theorem domainKernelMap_value_rfl
    (T : E →ₗ.[R] E) :
    domainKernelMap T =
      ({

  toFun x := ⟨(x.val : E),
    (LinearPMap.mem_ker_iff (f := T)).mpr ⟨x.val, rfl, x.property⟩⟩
  map_add' x y := Subtype.ext rfl
  map_smul' r x := Subtype.ext rfl
} : T.toFun.ker →ₗ[R] T.ker) := rfl


private theorem domainKernelMap_coe (T : E →ₗ.[R] E) (x : T.toFun.ker) :
    ((domainKernelMap T x : T.ker) : E) = (x.val : E) := rfl

private theorem domainKernelMap_injective (T : E →ₗ.[R] E) :
    Function.Injective (domainKernelMap T) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : T.ker => (z : E)) h

private theorem domainKernelMap_surjective (T : E →ₗ.[R] E) :
    Function.Surjective (domainKernelMap T) := by
  intro y
  obtain ⟨w, hw, hwzero⟩ :=
    (LinearPMap.mem_ker_iff (f := T)).mp y.property
  refine ⟨⟨w, hwzero⟩, ?_⟩
  apply Subtype.ext
  exact hw.symm

private noncomputable def domainKernelInverse (T : E →ₗ.[R] E)
    (y : T.ker) : T.toFun.ker :=
  let w : T.domain :=
    Classical.choose ((LinearPMap.mem_ker_iff (f := T)).mp y.property)
  ⟨w, (Classical.choose_spec
    ((LinearPMap.mem_ker_iff (f := T)).mp y.property)).2⟩

private theorem domainKernelInverse_value_rfl
    (T : E →ₗ.[R] E)
    (y : T.ker) :
    domainKernelInverse T y =
      (
  let w : T.domain :=
    Classical.choose ((LinearPMap.mem_ker_iff (f := T)).mp y.property)
  ⟨w, (Classical.choose_spec
    ((LinearPMap.mem_ker_iff (f := T)).mp y.property)).2⟩ : T.toFun.ker) := rfl


private theorem domainKernelMap_inverse (T : E →ₗ.[R] E) (y : T.ker) :
    domainKernelMap T (domainKernelInverse T y) = y := by
  apply Subtype.ext
  exact (Classical.choose_spec
    ((LinearPMap.mem_ker_iff (f := T)).mp y.property)).1.symm

private theorem domainKernelInverse_map (T : E →ₗ.[R] E)
    (x : T.toFun.ker) : domainKernelInverse T (domainKernelMap T x) = x := by
  apply domainKernelMap_injective T
  exact domainKernelMap_inverse T (domainKernelMap T x)

-- Public interface if the downstream Root module needs this exact dictionary.
-- All preceding support declarations remain private in the consumer file.
noncomputable def domainKernelEquiv (T : E →ₗ.[R] E) :
    T.toFun.ker ≃ₗ[R] T.ker :=
  LinearEquiv.ofBijective (domainKernelMap T)
    ⟨domainKernelMap_injective T, domainKernelMap_surjective T⟩

theorem domainKernelEquiv_value_rfl
    (T : E →ₗ.[R] E) :
    domainKernelEquiv T =
      (
  LinearEquiv.ofBijective (domainKernelMap T)
    ⟨domainKernelMap_injective T, domainKernelMap_surjective T⟩ : T.toFun.ker ≃ₗ[R] T.ker) := rfl


theorem domainKernelEquiv_coe (T : E →ₗ.[R] E) (x : T.toFun.ker) :
    ((domainKernelEquiv T x : T.ker) : E) = (x.val : E) := rfl

private theorem domainKernelEquiv_symm_eq_inverse (T : E →ₗ.[R] E)
    (y : T.ker) : (domainKernelEquiv T).symm y = domainKernelInverse T y := by
  apply domainKernelMap_injective T
  calc
    domainKernelMap T ((domainKernelEquiv T).symm y) = y :=
      (domainKernelEquiv T).apply_symm_apply y
    _ = domainKernelMap T (domainKernelInverse T y) :=
      (domainKernelMap_inverse T y).symm

theorem partial_kernel_iff_zero_graph (T : E →ₗ.[R] E) (x : E) :
    x ∈ T.ker ↔ (x, 0) ∈ T.graph := by
  constructor
  · intro hx
    obtain ⟨w, hw, hwzero⟩ :=
      (LinearPMap.mem_ker_iff (f := T)).mp hx
    exact (LinearPMap.mem_graph_iff T).mpr ⟨w, hw.symm, hwzero⟩
  · intro hx
    obtain ⟨w, hw, hwzero⟩ :=
      (LinearPMap.mem_graph_iff T).mp hx
    exact (LinearPMap.mem_ker_iff (f := T)).mpr ⟨w, hw.symm, hwzero⟩

end DomainKernelDictionary

/-
Draft source text for the active 6.8 carrier/sector dictionary.
No Lean parser, compiler, probe, registration or kernel audit was run.
Intended imports:
  Mathlib.LinearAlgebra.LinearPMap
  Mathlib.Algebra.Module.Equiv.Basic
  Mathlib.Tactic.Abel
Insert inside the main Classes namespace. No original Phi is constructed here.
-/

section KernelSectorAlgebra

universe uSectorR uSectorE
variable {R : Type uSectorR} [CommRing R]
variable {E : Type uSectorE} [AddCommGroup E] [Module R E]

/-- The scalar sector remains a submodule of the ambient carrier E. -/
def scalarSector (T : E →ₗ.[R] E) (P : E →ₗ[R] E) : Submodule R E :=
  T.ker ⊓ LinearMap.ker (P - LinearMap.id)

theorem scalarSector_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E) :
    scalarSector T P =
      (
  T.ker ⊓ LinearMap.ker (P - LinearMap.id) : Submodule R E) := rfl


/-- The complementary sector remains a submodule of the same carrier E. -/
def oneFormSector (T : E →ₗ.[R] E) (P : E →ₗ[R] E) : Submodule R E :=
  T.ker ⊓ LinearMap.ker P

theorem oneFormSector_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E) :
    oneFormSector T P =
      (
  T.ker ⊓ LinearMap.ker P : Submodule R E) := rfl


theorem mem_scalarSector_iff (T : E →ₗ.[R] E) (P : E →ₗ[R] E) (x : E) :
    x ∈ scalarSector T P ↔ x ∈ T.ker ∧ P x = x := by
  change (x ∈ T.ker ∧ (P - (LinearMap.id : E →ₗ[R] E)) x = 0) ↔
    (x ∈ T.ker ∧ P x = x)
  simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem mem_oneFormSector_iff (T : E →ₗ.[R] E) (P : E →ₗ[R] E) (x : E) :
    x ∈ oneFormSector T P ↔ x ∈ T.ker ∧ P x = 0 := by
  rfl

/-- Actual restriction of P to the ambient kernel and scalar sector. -/
def kernelScalarProjection (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    T.ker →ₗ[R] scalarSector T P where
  toFun u := ⟨P (u : E), (mem_scalarSector_iff T P _).mpr
    ⟨hpres (u : E) u.property, hidem (u : E)⟩⟩
  map_add' u v := by
    apply Subtype.ext
    exact P.map_add (u : E) (v : E)
  map_smul' r u := by
    apply Subtype.ext
    exact P.map_smul r (u : E)

theorem kernelScalarProjection_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    kernelScalarProjection T P hidem hpres =
      ({

  toFun u := ⟨P (u : E), (mem_scalarSector_iff T P _).mpr
    ⟨hpres (u : E) u.property, hidem (u : E)⟩⟩
  map_add' u v := by
    apply Subtype.ext
    exact P.map_add (u : E) (v : E)
  map_smul' r u := by
    apply Subtype.ext
    exact P.map_smul r (u : E)
} : T.ker →ₗ[R] scalarSector T P) := rfl


/-- Actual restriction of id-P to the same ambient kernel. -/
def kernelOneFormProjection (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    T.ker →ₗ[R] oneFormSector T P where
  toFun u := ⟨(u : E) - P (u : E), (mem_oneFormSector_iff T P _).mpr
    ⟨T.ker.sub_mem u.property (hpres (u : E) u.property), by
      rw [P.map_sub, hidem]
      exact sub_self (P (u : E))⟩⟩
  map_add' u v := by
    apply Subtype.ext
    change ((u : E) + (v : E)) - P ((u : E) + (v : E)) =
      ((u : E) - P (u : E)) + ((v : E) - P (v : E))
    rw [P.map_add]
    abel
  map_smul' r u := by
    apply Subtype.ext
    change r • (u : E) - P (r • (u : E)) =
      r • ((u : E) - P (u : E))
    rw [P.map_smul, smul_sub]

theorem kernelOneFormProjection_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    kernelOneFormProjection T P hidem hpres =
      ({

  toFun u := ⟨(u : E) - P (u : E), (mem_oneFormSector_iff T P _).mpr
    ⟨T.ker.sub_mem u.property (hpres (u : E) u.property), by
      rw [P.map_sub, hidem]
      exact sub_self (P (u : E))⟩⟩
  map_add' u v := by
    apply Subtype.ext
    change ((u : E) + (v : E)) - P ((u : E) + (v : E)) =
      ((u : E) - P (u : E)) + ((v : E) - P (v : E))
    rw [P.map_add]
    abel
  map_smul' r u := by
    apply Subtype.ext
    change r • (u : E) - P (r • (u : E)) =
      r • ((u : E) - P (u : E))
    rw [P.map_smul, smul_sub]
} : T.ker →ₗ[R] oneFormSector T P) := rfl


/-- The sector split is a linear map; no cohomology or analytic domain is changed. -/
def kernelSectorSplit (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    T.ker →ₗ[R] (scalarSector T P × oneFormSector T P) :=
  (kernelScalarProjection T P hidem hpres).prod
    (kernelOneFormProjection T P hidem hpres)

theorem kernelSectorSplit_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    kernelSectorSplit T P hidem hpres =
      (
  (kernelScalarProjection T P hidem hpres).prod
    (kernelOneFormProjection T P hidem hpres) : T.ker →ₗ[R] (scalarSector T P × oneFormSector T P)) := rfl


/-- The inverse sector map is addition in E, with the original kernel proof. -/
def kernelSectorJoin (T : E →ₗ.[R] E) (P : E →ₗ[R] E) :
    (scalarSector T P × oneFormSector T P) →ₗ[R] T.ker where
  toFun w := ⟨(w.1 : E) + (w.2 : E), T.ker.add_mem
    ((mem_scalarSector_iff T P _).mp w.1.property).1
    ((mem_oneFormSector_iff T P _).mp w.2.property).1⟩
  map_add' w z := by
    apply Subtype.ext
    change ((w.1 : E) + (z.1 : E)) + ((w.2 : E) + (z.2 : E)) =
      ((w.1 : E) + (w.2 : E)) + ((z.1 : E) + (z.2 : E))
    abel
  map_smul' r w := by
    apply Subtype.ext
    change r • (w.1 : E) + r • (w.2 : E) =
      r • ((w.1 : E) + (w.2 : E))
    exact (smul_add r (w.1 : E) (w.2 : E)).symm

theorem kernelSectorJoin_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E) :
    kernelSectorJoin T P =
      ({

  toFun w := ⟨(w.1 : E) + (w.2 : E), T.ker.add_mem
    ((mem_scalarSector_iff T P _).mp w.1.property).1
    ((mem_oneFormSector_iff T P _).mp w.2.property).1⟩
  map_add' w z := by
    apply Subtype.ext
    change ((w.1 : E) + (z.1 : E)) + ((w.2 : E) + (z.2 : E)) =
      ((w.1 : E) + (w.2 : E)) + ((z.1 : E) + (z.2 : E))
    abel
  map_smul' r w := by
    apply Subtype.ext
    change r • (w.1 : E) + r • (w.2 : E) =
      r • ((w.1 : E) + (w.2 : E))
    exact (smul_add r (w.1 : E) (w.2 : E)).symm
} : (scalarSector T P × oneFormSector T P) →ₗ[R] T.ker) := rfl


@[simp] theorem kernelScalarProjection_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    (kernelScalarProjection T P hidem hpres u : E) = P (u : E) := rfl

@[simp] theorem kernelOneFormProjection_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    (kernelOneFormProjection T P hidem hpres u : E) =
      (u : E) - P (u : E) := rfl

@[simp] theorem kernelSectorSplit_fst_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    ((kernelSectorSplit T P hidem hpres u).1 : E) = P (u : E) := rfl

@[simp] theorem kernelSectorSplit_snd_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    ((kernelSectorSplit T P hidem hpres u).2 : E) =
      (u : E) - P (u : E) := rfl

@[simp] theorem kernelSectorJoin_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (w : scalarSector T P × oneFormSector T P) :
    (kernelSectorJoin T P w : E) = (w.1 : E) + (w.2 : E) := rfl

theorem kernelSectorJoin_split
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    kernelSectorJoin T P (kernelSectorSplit T P hidem hpres u) = u := by
  apply Subtype.ext
  change P (u : E) + ((u : E) - P (u : E)) = (u : E)
  abel

theorem kernelSectorSplit_join
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker)
    (w : scalarSector T P × oneFormSector T P) :
    kernelSectorSplit T P hidem hpres (kernelSectorJoin T P w) = w := by
  have hs : P (w.1 : E) = (w.1 : E) :=
    ((mem_scalarSector_iff T P _).mp w.1.property).2
  have hq : P (w.2 : E) = 0 :=
    ((mem_oneFormSector_iff T P _).mp w.2.property).2
  apply Prod.ext
  · apply Subtype.ext
    change P ((w.1 : E) + (w.2 : E)) = (w.1 : E)
    rw [P.map_add, hs, hq, add_zero]
  · apply Subtype.ext
    change ((w.1 : E) + (w.2 : E)) - P ((w.1 : E) + (w.2 : E)) =
      (w.2 : E)
    rw [P.map_add, hs, hq, add_zero]
    abel

/-- The actual ambient-kernel sector equivalence used before H0 and class maps. -/
def kernelSectorEquiv (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    T.ker ≃ₗ[R] (scalarSector T P × oneFormSector T P) where
  __ := kernelSectorSplit T P hidem hpres
  invFun := kernelSectorJoin T P
  left_inv := kernelSectorJoin_split T P hidem hpres
  right_inv := kernelSectorSplit_join T P hidem hpres

theorem kernelSectorEquiv_value_rfl
    (T : E →ₗ.[R] E)
    (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) :
    kernelSectorEquiv T P hidem hpres =
      ({

  __ := kernelSectorSplit T P hidem hpres
  invFun := kernelSectorJoin T P
  left_inv := kernelSectorJoin_split T P hidem hpres
  right_inv := kernelSectorSplit_join T P hidem hpres
} : T.ker ≃ₗ[R] (scalarSector T P × oneFormSector T P)) := rfl


@[simp] theorem kernelSectorEquiv_fst_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    ((kernelSectorEquiv T P hidem hpres u).1 : E) = P (u : E) := rfl

@[simp] theorem kernelSectorEquiv_snd_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker) (u : T.ker) :
    ((kernelSectorEquiv T P hidem hpres u).2 : E) =
      (u : E) - P (u : E) := rfl

@[simp] theorem kernelSectorEquiv_symm_coe
    (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker)
    (w : scalarSector T P × oneFormSector T P) :
    ((kernelSectorEquiv T P hidem hpres).symm w : E) =
      (w.1 : E) + (w.2 : E) := rfl

end KernelSectorAlgebra

section ActualKernelSectorDictionary

open _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection

/-- The qualified compact-core split preserves the actual partial-map kernel. -/
theorem actual_scalarProjection_mem_kernel
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : H K nu) (hu : u ∈ (minimalHessian K hnu z0 A hA hreg).ker) :
    scalarProjectionH K nu u ∈ (minimalHessian K hnu z0 A hA hreg).ker := by
  apply (partial_kernel_iff_zero_graph
    (minimalHessian K hnu z0 A hA hreg) (scalarProjectionH K nu u)).2
  exact _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests.scalar_projection_zero_graph
    K hnu z0 A hA hreg hflat u
    ((partial_kernel_iff_zero_graph (minimalHessian K hnu z0 A hA hreg) u).1 hu)

/-- SAME-H scalar/one-form decomposition; no cohomology comparison is asserted. -/
def actualKernelSectorEquiv
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) :
    (minimalHessian K hnu z0 A hA hreg).ker ≃ₗ[ℝ]
      (scalarSector (minimalHessian K hnu z0 A hA hreg)
        (scalarProjectionH K nu).toLinearMap ×
       oneFormSector (minimalHessian K hnu z0 A hA hreg)
        (scalarProjectionH K nu).toLinearMap) :=
  kernelSectorEquiv (minimalHessian K hnu z0 A hA hreg)
    (scalarProjectionH K nu).toLinearMap
    (scalarProjectionH_idempotent K nu)
    (actual_scalarProjection_mem_kernel K hnu z0 A hA hreg hflat)

theorem actualKernelSectorEquiv_value_rfl
    (K : Representative)
    {nu : ℝ}
    (hnu : 0 < nu)
    (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) :
    actualKernelSectorEquiv K (nu := nu) hnu z0 A hA hreg hflat =
      (
  kernelSectorEquiv (minimalHessian K hnu z0 A hA hreg)
    (scalarProjectionH K nu).toLinearMap
    (scalarProjectionH_idempotent K nu)
    (actual_scalarProjection_mem_kernel K hnu z0 A hA hreg hflat) : (minimalHessian K hnu z0 A hA hreg).ker ≃ₗ[ℝ]
      (scalarSector (minimalHessian K hnu z0 A hA hreg)
        (scalarProjectionH K nu).toLinearMap ×
       oneFormSector (minimalHessian K hnu z0 A hA hreg)
        (scalarProjectionH K nu).toLinearMap)) := rfl


end ActualKernelSectorDictionary

end KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
