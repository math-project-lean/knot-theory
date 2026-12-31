import KnotHolonomy.ProofExecution20261021.Task0608KernelClassesR1
import KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedGauge
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.Abel
import Batteries.Tactic.OpenPrivate
import KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveClassIndependence
import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringMonodromySection
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCocycleLinearity
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiscreteBundleTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointBundle
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarLocalization
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Group
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import KnotHolonomy.FullContracts20261013.IndexContracts
import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointDiscreteTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointReconstructionSmooth
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalSectionCalculus
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParallelGraph
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameAdjointDerivative
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

/-!
Connected mutable implementation draft for the remaining fixed 6.8 class nodes.
R1 has an actual frozen first PASS and local publication with its exact parent
pin. This constructor still requires its OWN Root gate/registration before execution.

C-LOCAL-E reuses the existing selected public theorem under the exact recorded
1156-byte no-provider contract (8f345333), actual imported artifact 93b36aef,
and stored strict kernel/recursive Std3/noSorry audit. Root confirmed its prior
strict, independent, local-cache completion. The exact evidence is recorded in
temp/n6cc/LOCAL_QUALIFIED_PARENT_REUSE.json; no old proof is recompiled or ported.
This does not retrospectively promote the whole historical module to canonical.

This file will contain the geometry/frames/normalized AE/original forward and
physical weak-class constructions. The final Phi belongs to Rootwhole. No
Measure import cycle or new provider hypothesis is introduced. All new declarations remain hole-free.
-/

noncomputable section
set_option Elab.async false
run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_BODY_BEGIN\n"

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

/-- Elaborate one enclosed declaration without collecting its inner info trees. -/
elab "#n6cc_no_info " "in" stx:command : command => do
  (Lean.Elab.withEnableInfoTree false
    (Lean.Elab.Command.elabCommand stx) :
      Lean.Elab.Command.CommandElabM Unit)

set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation
open _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
open _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

private abbrev R3 : Type := NativeR3
private abbrev HSU2 : Type := NativeHSU2
private abbrev NR3 : Type := NativeR3
private abbrev NHSU2 : Type := NativeHSU2
private abbrev ballMean :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean

#n6cc_no_info in
/-- Exact qualified selected-parent reuse for the fixed Euclidean contract.
The stored full-type/kernel/axiom evidence, rather than import existence, supplies
this parent. The constructor still receives its own whole-contract/current-CI check. -/
private theorem local_weak_primitive :
∀ (R r : ℝ) (a : Fin 3 → R3 → HSU2),
  0 < r → r < R →
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  (∀ i : Fin 3,
    AEStronglyMeasurable (a i) μR ∧
      Integrable (fun x => ‖a i x‖ ^ 2) μR) →
  (∀ (i j : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) R →
    (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
      (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)) →
  ∃ u : R3 → HSU2,
    AEStronglyMeasurable u μr ∧
    Integrable (fun x => ‖u x‖ ^ 2) μr ∧
    ballMean r u = 0 ∧
    ∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) r →
      (∫ x, inner ℝ (u x) v * (fderiv ℝ φ x (e i)) ∂μr) =
        -(∫ x, inner ℝ (a i x) v * φ x ∂μr) := by
  exact _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.local_weak_primitive



/-! Exact R1 Data aliases; these carry no proof of the target predicates. -/

private abbrev cp133_ActualFixedGeometry := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry

#n6cc_no_info in
private theorem cp133_ActualFixedGeometry_whole_value_rfl :
    @cp133_ActualFixedGeometry = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry := rfl

private abbrev cp133_ActualWeakPrimitive := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive

#n6cc_no_info in
private theorem cp133_ActualWeakPrimitive_whole_value_rfl :
    @cp133_ActualWeakPrimitive = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive := rfl

private abbrev cp133_ActualGlobalNativeWitness := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness

#n6cc_no_info in
private theorem cp133_ActualGlobalNativeWitness_whole_value_rfl :
    @cp133_ActualGlobalNativeWitness = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness := rfl

private abbrev cp133_ActualFixedFrames := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames

#n6cc_no_info in
private theorem cp133_ActualFixedFrames_whole_value_rfl :
    @cp133_ActualFixedFrames = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames := rfl

private abbrev cp133_Realizes := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes

#n6cc_no_info in
private theorem cp133_Realizes_whole_value_rfl :
    @cp133_Realizes = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes := rfl

private abbrev cp133_ActualForwardClassGoal := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.forwardClassGoal

#n6cc_no_info in
private theorem cp133_ActualForwardClassGoal_whole_value_rfl :
    @cp133_ActualForwardClassGoal = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.forwardClassGoal := rfl

private abbrev cp133_ClosedActualForwardClassGoal := @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.closedForwardClassGoal

#n6cc_no_info in
private theorem cp133_ClosedActualForwardClassGoal_whole_value_rfl :
    @cp133_ClosedActualForwardClassGoal = @_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.closedForwardClassGoal := rfl


/-!
Geometry/frame/native-input integration fragment for the active 6.8 constructor.
Insert INSIDE namespace
  KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.
No Lean/parser/probe/registration was run for this text.

The copied proofs are SOURCE DRAFTS, not imported theorem claims. Their only
private imported proof suppliers below are the four fixed Native1498 helpers,
opened by the same documented Batteries command used in frozen ScalarG.
No manual private-name synthesis, Expr assembly, provider hypothesis or export.
-/

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration
open FlatCorrespondence RepresentationDeformation
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open scoped BigOperators ENNReal Manifold ContDiff InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

open private kphiNativeCenteredPatch_radius
  kphi_original_kernel_native_q
  cp127_actualCoefficients_localL2
  kphiNativeKernel_weakcurl_on_ball
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

#n6cc_no_info in
private theorem chosen_frame_transition_exact
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K) {κ : Type*}
    (D : SimplyConnectedOpenCover (Complement K) κ) :
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hreg hflat
    let Upar := complementParallelFrame K A hA hreg hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hreg hflat b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    ∀ (i j : κ) (x : Complement K),
      representationTransition D P0 rho i j x = (R j x)⁻¹ * R i x ∧
      (adjointBundleCore D P0 rho).coordChange i j x =
        (adjointLinear ((R j x)⁻¹ * R i x)).toContinuousLinearMap ∧
      ∀ v : su2, (adjointBundleCore D P0 rho).coordChange i j x v =
        adjointLinear ((R j x)⁻¹ * R i x) v := by
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let Cpar := complementParallelCover K A hA hreg hflat
  let Upar := complementParallelFrame K A hA hreg hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hreg hflat b
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  change ∀ (i j : κ) (x : Complement K),
    representationTransition D P0 rho i j x = (R j x)⁻¹ * R i x ∧
    (adjointBundleCore D P0 rho).coordChange i j x =
      (adjointLinear ((R j x)⁻¹ * R i x)).toContinuousLinearMap ∧
    ∀ v : su2, (adjointBundleCore D P0 rho).coordChange i j x v =
      adjointLinear ((R j x)⁻¹ * R i x) v
  intro i j x
  have hrep : representationTransition D P0 rho i j x =
      (R j x)⁻¹ * R i x := by
    exact (transportedLocalFrame_representationTransition
      (E := EuclideanSpace ℝ (Fin 3))
      Cpar A Upar hUpar hPDEpar D P0 i j x)
  have hcore : (adjointBundleCore D P0 rho).coordChange i j x =
      (adjointLinear ((R j x)⁻¹ * R i x)).toContinuousLinearMap := by
    change (adjointLinear (representationTransition D P0 rho i j x)).toContinuousLinearMap =
      (adjointLinear ((R j x)⁻¹ * R i x)).toContinuousLinearMap
    rw [hrep]
  refine ⟨hrep, hcore, ?_⟩
  intro v
  exact congrArg (fun L : su2 →L[ℝ] su2 => L v) hcore

#n6cc_no_info in
/-- Native canonical frames differ from the chosen frames by a right SU2 constant per patch. -/
private theorem native_to_chosen_frame_constant_on_patch
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K) {κ : Type*}
    (D : SimplyConnectedOpenCover (Complement K) κ)
    (a : κ → Complement K)
    (hsub : ∀ i, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (a i)) :
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hreg hflat
    let Upar := complementParallelFrame K A hA hreg hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
    let P0 := actualComplementReferencePaths K b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    ∀ i : κ, ∃ B : SU2, ∀ x : Complement K, x ∈ D.baseSet i →
      complementTransportedFrame K A hA hreg hflat b (a i) x = R i x * B := by
  classical
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let Cpar := complementParallelCover K A hA hreg hflat
  let Upar := complementParallelFrame K A hA hreg hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
  let C0 := complementSimplyConnectedOpenCover K
  let P0 := actualComplementReferencePaths K b
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G : κ → Complement K → SU2 :=
    fun i => complementTransportedFrame K A hA hreg hflat b (a i)
  change ∀ i : κ, ∃ B : SU2, ∀ x : Complement K, x ∈ D.baseSet i →
    G i x = R i x * B
  intro i
  by_cases hnonempty : (D.baseSet i).Nonempty
  · obtain ⟨x0, hx0⟩ := hnonempty
    let S : Type := {x : Complement K // x ∈ D.baseSet i}
    let H : S → SU2 := fun x => (R i x.1)⁻¹ * G i x.1
    have hH : IsLocallyConstant H := by
      apply (IsLocallyConstant.iff_eventually_eq H).2
      intro x
      let j := Cpar.indexAt x.1
      have hxj : x.1 ∈ Cpar.baseSet j := Cpar.mem_baseSet_at x.1
      have hR : R i =ᶠ[𝓝 x.1]
          (fun y => Upar j y * ((Upar j x.1)⁻¹ * R i x.1)) :=
        transportedLocalFrame_local_germ (E := ComplementCoordinates)
          Cpar A Upar hUpar hPDEpar D P0 i j ⟨x.property, hxj⟩
      have hG : G i =ᶠ[𝓝 x.1]
          (fun y => Upar j y * ((Upar j x.1)⁻¹ * G i x.1)) := by
        change (transportedLocalFrame (E := ComplementCoordinates)
            Cpar A Upar hUpar hPDEpar C0 P0 (a i)) =ᶠ[𝓝 x.1]
          (fun y => Upar j y * ((Upar j x.1)⁻¹ *
            transportedLocalFrame (E := ComplementCoordinates)
              Cpar A Upar hUpar hPDEpar C0 P0 (a i) x.1))
        exact transportedLocalFrame_local_germ (E := ComplementCoordinates)
          Cpar A Upar hUpar hPDEpar C0 P0 (a i) j ⟨hsub i x.property, hxj⟩
      have hRS : ∀ᶠ y : S in 𝓝 x,
          R i y.1 = Upar j y.1 * ((Upar j x.1)⁻¹ * R i x.1) :=
        hR.comp_tendsto (continuous_subtype_val.tendsto x)
      have hGS : ∀ᶠ y : S in 𝓝 x,
          G i y.1 = Upar j y.1 * ((Upar j x.1)⁻¹ * G i x.1) :=
        hG.comp_tendsto (continuous_subtype_val.tendsto x)
      filter_upwards [hRS, hGS] with y hyR hyG
      change (R i y.1)⁻¹ * G i y.1 = (R i x.1)⁻¹ * G i x.1
      rw [hyR, hyG]
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    letI : PreconnectedSpace S :=
      Subtype.preconnectedSpace
        (IsConnected.isPreconnected
          (IsPathConnected.isConnected ((D.simplyConnected i).isPathConnected)))
    let x0S : S := ⟨x0, hx0⟩
    let B : SU2 := (R i x0)⁻¹ * G i x0
    refine ⟨B, ?_⟩
    intro x hx
    have hratio : (R i x)⁻¹ * G i x = B :=
      hH.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : S) x0S
    have hmul := congrArg (fun z : SU2 => R i x * z) hratio
    simpa only [mul_inv_cancel_left] using hmul
  · refine ⟨1, ?_⟩
    intro x hx
    exact (hnonempty ⟨x, hx⟩).elim


#n6cc_no_info in
private theorem kphi_fixed_native_coordinate_facts
    (K : Representative) (z0 : Circle) (p : Complement K) :
    Continuous (kphiNativeCenteredCoordinates K z0 p) ∧
    ContinuousOn (kphiNativePsi K z0 p) (kphiNativeCenteredPatch K z0 p) ∧
    (∀ q : Complement K,
      kphiNativePsi K z0 p (kphiNativeCenteredCoordinates K z0 p q) = q) ∧
    (∀ x ∈ kphiNativeCenteredPatch K z0 p,
      kphiNativeCenteredCoordinates K z0 p (kphiNativePsi K z0 p x) = x ∧
      kphiNativePsi K z0 p x ∈
        (complementSimplyConnectedOpenCover K).baseSet
          ((complementSimplyConnectedOpenCover K).indexAt p)) := by
  classical
  have hcontinuous : Continuous (kphiNativeCenteredCoordinates K z0 p) :=
    (kphiNativeActualCE.continuous.comp
      (complementCoordinates_contMDiff K z0).continuous).sub continuous_const
  have hdomain : ∀ q : Complement K,
      kphiNativeCenteredCoordinates K z0 p q ∈ kphiNativeCenteredDomain K z0 p := by
    intro q
    change kphiNativeActualCE.symm
      ((kphiNativeActualCE (complementCoordinates K z0 q) -
        kphiNativeChartCenter K z0 p) + kphiNativeChartCenter K z0 p) ∈
      complementCoordinateOpen K z0
    simpa only [sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply] using
      complementCoordinates_mem K z0 q
  have hleft : ∀ q : Complement K,
      kphiNativePsi K z0 p (kphiNativeCenteredCoordinates K z0 p q) = q := by
    intro q
    rw [kphiNativePsi, dif_pos (hdomain q)]
    simp only [kphiNativeCenteredCoordinates, sub_add_cancel,
      ContinuousLinearEquiv.symm_apply_apply]
    change (complementCoordinateDiffeomorph K z0).symm
      ((complementCoordinateDiffeomorph K z0) q) = q
    exact (complementCoordinateDiffeomorph K z0).symm_apply_apply q
  have hpatchdomain : kphiNativeCenteredPatch K z0 p ⊆
      kphiNativeCenteredDomain K z0 p := by
    rintro x ⟨q, hq, rfl⟩
    exact hdomain q
  have hright : ∀ x ∈ kphiNativeCenteredDomain K z0 p,
      kphiNativeCenteredCoordinates K z0 p (kphiNativePsi K z0 p x) = x := by
    intro x hx
    rw [kphiNativePsi, dif_pos hx]
    let y : complementCoordinateOpen K z0 :=
      ⟨kphiNativeActualCE.symm (x + kphiNativeChartCenter K z0 p), hx⟩
    have hy : complementCoordinates K z0
        ((complementCoordinateDiffeomorph K z0).symm y) = y.val :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph K z0).apply_symm_apply y)
    change kphiNativeActualCE (complementCoordinates K z0
      ((complementCoordinateDiffeomorph K z0).symm y)) -
      kphiNativeChartCenter K z0 p = x
    rw [hy]
    simp only [y, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]
  have hcontinuousPsi : ContinuousOn (kphiNativePsi K z0 p)
      (kphiNativeCenteredPatch K z0 p) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let η : kphiNativeCenteredPatch K z0 p → complementCoordinateOpen K z0 :=
      fun x => ⟨kphiNativeActualCE.symm
        ((x : NativeWL1R3) + kphiNativeChartCenter K z0 p), hpatchdomain x.property⟩
    have hη : Continuous η := by
      apply Continuous.subtype_mk
      exact kphiNativeActualCE.symm.continuous.comp
        (continuous_subtype_val.add continuous_const)
    have heq :
        (kphiNativeCenteredPatch K z0 p).domRestrict (kphiNativePsi K z0 p) =
          fun x => (complementCoordinateDiffeomorph K z0).symm (η x) := by
      funext x
      have hxDomain : kphiNativeActualCE.symm
          ((x : NativeWL1R3) + kphiNativeChartCenter K z0 p) ∈
          complementCoordinateOpen K z0 := hpatchdomain x.property
      change
        (if hx : kphiNativeActualCE.symm
            ((x : NativeWL1R3) + kphiNativeChartCenter K z0 p) ∈
            complementCoordinateOpen K z0 then
          (complementCoordinateDiffeomorph K z0).symm
            ⟨kphiNativeActualCE.symm
              ((x : NativeWL1R3) + kphiNativeChartCenter K z0 p), hx⟩
        else p) = (complementCoordinateDiffeomorph K z0).symm (η x)
      rw [dif_pos hxDomain]
    rw [heq]
    exact (complementCoordinateDiffeomorph K z0).symm.continuous.comp hη
  refine ⟨hcontinuous, hcontinuousPsi, hleft, ?_⟩
  intro x hx
  refine ⟨hright x (hpatchdomain hx), ?_⟩
  obtain ⟨q, hq, hqx⟩ := hx
  rw [← hqx, hleft q]
  exact hq

#n6cc_no_info in
private theorem kphi_fixed_native_pullback_facts
    (K : Representative) (z0 : Circle) (p : Complement K)
    (B : Set NativeWL1R3) (hB : B ⊆ kphiNativeCenteredPatch K z0 p) :
    (IsOpen B → IsOpen (kphiNativeCenteredCoordinates K z0 p ⁻¹' B)) ∧
    (IsCompact B → IsCompact (kphiNativeCenteredCoordinates K z0 p ⁻¹' B)) ∧
    (Convex ℝ B → B.Nonempty →
      IsSimplyConnected (kphiNativeCenteredCoordinates K z0 p ⁻¹' B)) ∧
    kphiNativeCenteredCoordinates K z0 p ''
      (kphiNativeCenteredCoordinates K z0 p ⁻¹' B) = B ∧
    (kphiNativeCenteredCoordinates K z0 p ⁻¹' B) ⊆
      (complementSimplyConnectedOpenCover K).baseSet
        ((complementSimplyConnectedOpenCover K).indexAt p) := by
  classical
  obtain ⟨hf, hg, hleft, hright⟩ := kphi_fixed_native_coordinate_facts K z0 p
  let f := kphiNativeCenteredCoordinates K z0 p
  let g := kphiNativePsi K z0 p
  let e : (f ⁻¹' B) ≃ₜ B :=
    { toFun := fun x => ⟨f x, x.property⟩
      invFun := fun y => ⟨g y, by
        change kphiNativeCenteredCoordinates K z0 p
          (kphiNativePsi K z0 p (y : NativeWL1R3)) ∈ B
        rw [(hright y (hB y.property)).1]
        exact y.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact hleft x
      right_inv := by
        intro y
        apply Subtype.ext
        exact (hright y (hB y.property)).1
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hf.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact (hg.mono hB).domRestrict }
  have himage : g '' B = f ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      change kphiNativeCenteredCoordinates K z0 p
        (kphiNativePsi K z0 p x) ∈ B
      rw [(hright x (hB hx)).1]
      exact hx
    · intro hq
      exact ⟨f q, hq, hleft q⟩
  refine ⟨fun hopen => hopen.preimage hf, ?_, ?_, ?_, ?_⟩
  · intro hcompact
    change IsCompact (f ⁻¹' B)
    rw [← himage]
    exact hcompact.image_of_continuousOn (hg.mono hB)
  · intro hconv hne
    letI : ContractibleSpace B := hconv.contractibleSpace hne
    letI : ContractibleSpace (f ⁻¹' B) := e.contractibleSpace
    change SimplyConnectedSpace (f ⁻¹' B)
    infer_instance
  · ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      refine ⟨g x, ?_, (hright x (hB hx)).1⟩
      change kphiNativeCenteredCoordinates K z0 p
        (kphiNativePsi K z0 p x) ∈ B
      rw [(hright x (hB hx)).1]
      exact hx
  · intro q hq
    have hU := (hright (f q) (hB hq)).2
    simpa only [f, hleft q] using hU

#n6cc_no_info in
private theorem kphi_fixed_geometry_cover :
∀ (K : Representative) (z0 : Circle),
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    S.Countable ∧
    (∀ p : Complement K,
      0 < Rgeom p ∧
      Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆
        kphiNativeCenteredPatch K z0 p) ∧
    (∀ i : S,
      let p := i.val
      let R := Rgeom p
      let r := R / 2
      let κ := fun q : Complement K =>
        kphiNativeActualCE (complementCoordinates K z0 q)
      let U := (complementSimplyConnectedOpenCover K).baseSet
        ((complementSimplyConnectedOpenCover K).indexAt p)
      let W := kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.ball (0 : NativeWL1R3) R
      0 < r ∧ r < R ∧
      D.baseSet i = kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.ball (0 : NativeWL1R3) r ∧
      p ∈ D.baseSet i ∧
      D.baseSet i ⊆ W ∧
      IsOpen W ∧ IsSimplyConnected W ∧
      IsCompact (kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.closedBall (0 : NativeWL1R3) R) ∧
      (kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.closedBall (0 : NativeWL1R3) R) ⊆ U ∧
      kphiNativeCenteredCoordinates K z0 p '' D.baseSet i =
        Metric.ball (0 : NativeWL1R3) r ∧
      (∀ x ∈ Metric.closedBall (0 : NativeWL1R3) R,
        kphiNativePsi K z0 p x ∈ U ∧
        κ (kphiNativePsi K z0 p x) = x + κ p) ∧
      (∀ q : Complement K,
        kphiNativePsi K z0 p (kphiNativeCenteredCoordinates K z0 p q) = q)) ∧
    (∀ i j : S, ∀ q : Complement K,
      kphiNativeCenteredCoordinates K z0 i.val q =
        kphiNativeCenteredCoordinates K z0 j.val q +
          (kphiNativeChartCenter K z0 j.val - kphiNativeChartCenter K z0 i.val)) ∧
    (∀ t : Finset S, t.Nonempty →
      (⋂ i ∈ t, D.baseSet i).Nonempty →
      IsSimplyConnected (⋂ i ∈ t, D.baseSet i)) := by
  classical
  intro K z0
  choose R hR hRcompact hpatch using
    fun p : Complement K => kphiNativeCenteredPatch_radius K z0 p
  let V : Complement K → Set (Complement K) := fun p =>
    kphiNativeCenteredCoordinates K z0 p ⁻¹'
      Metric.ball (0 : NativeWL1R3) (R p / 2)
  have hinner : ∀ p : Complement K,
      Metric.ball (0 : NativeWL1R3) (R p / 2) ⊆ kphiNativeCenteredPatch K z0 p := by
    intro p x hx
    apply hpatch p
    exact Metric.mem_closedBall.mpr
      (le_trans (le_of_lt (Metric.mem_ball.mp hx)) (le_of_lt (half_lt_self (hR p))))
  have houter : ∀ p : Complement K,
      Metric.ball (0 : NativeWL1R3) (R p) ⊆ kphiNativeCenteredPatch K z0 p := by
    intro p
    exact Metric.ball_subset_closedBall.trans (hpatch p)
  have hVopen : ∀ p : Complement K, IsOpen (V p) := by
    intro p
    exact (kphi_fixed_native_pullback_facts K z0 p _ (hinner p)).1 Metric.isOpen_ball
  have hVsimply : ∀ p : Complement K, IsSimplyConnected (V p) := by
    intro p
    exact (kphi_fixed_native_pullback_facts K z0 p _ (hinner p)).2.2.1
      (convex_ball _ _) ⟨0, Metric.mem_ball_self (half_pos (hR p))⟩
  have hVcentre : ∀ p : Complement K, p ∈ V p := by
    intro p
    change dist (kphiNativeCenteredCoordinates K z0 p p) 0 < R p / 2
    have hzero : kphiNativeCenteredCoordinates K z0 p p = 0 := sub_self _
    rw [hzero]
    simpa only [dist_self] using half_pos (hR p)
  letI : SecondCountableTopology (Complement K) :=
    (complementCoordinateDiffeomorph K z0).toHomeomorph.isEmbedding.secondCountableTopology
  obtain ⟨S, hScount, hSunion⟩ := TopologicalSpace.isOpen_iUnion_countable V hVopen
  have hcover : ∀ q : Complement K, ∃ p ∈ S, q ∈ V p := by
    intro q
    have hq : q ∈ ⋃ p, V p := Set.mem_iUnion.mpr ⟨q, hVcentre q⟩
    rw [← hSunion] at hq
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hpS, hpV⟩ := Set.mem_iUnion.mp hp
    exact ⟨p, hpS, hpV⟩
  choose idx hidxS hidxV using hcover
  let D : SimplyConnectedOpenCover (Complement K) S :=
    { baseSet := fun i => V i.val
      isOpen_baseSet := fun i => hVopen i.val
      simplyConnected := fun i => hVsimply i.val
      indexAt := fun q => ⟨idx q, hidxS q⟩
      mem_baseSet_at := fun q => hidxV q }
  refine ⟨R, S, D, hScount, ?_, ?_, ?_, ?_⟩
  · exact fun p => ⟨hR p, hpatch p⟩
  · intro i
    dsimp only
    have hi := kphi_fixed_native_pullback_facts K z0 i.val
      (Metric.ball (0 : NativeWL1R3) (R i.val / 2)) (hinner i.val)
    have ho := kphi_fixed_native_pullback_facts K z0 i.val
      (Metric.ball (0 : NativeWL1R3) (R i.val)) (houter i.val)
    have hc := kphi_fixed_native_pullback_facts K z0 i.val
      (Metric.closedBall (0 : NativeWL1R3) (R i.val)) (hpatch i.val)
    refine ⟨half_pos (hR i.val), half_lt_self (hR i.val), rfl,
      hVcentre i.val, ?_, ho.1 Metric.isOpen_ball,
      ho.2.2.1 (convex_ball _ _) ⟨0, Metric.mem_ball_self (hR i.val)⟩,
      hc.2.1 (hRcompact i.val), hc.2.2.2.2, hi.2.2.2.1, ?_, ?_⟩
    · intro q hq
      change dist (kphiNativeCenteredCoordinates K z0 i.val q) 0 < R i.val / 2 at hq
      change dist (kphiNativeCenteredCoordinates K z0 i.val q) 0 < R i.val
      exact lt_trans hq (half_lt_self (hR i.val))
    · intro x hx
      obtain ⟨hcoord, hU⟩ :=
        (kphi_fixed_native_coordinate_facts K z0 i.val).2.2.2 x (hpatch i.val hx)
      refine ⟨hU, ?_⟩
      change kphiNativeActualCE
          (complementCoordinates K z0 (kphiNativePsi K z0 i.val x)) -
        kphiNativeChartCenter K z0 i.val = x at hcoord
      exact sub_eq_iff_eq_add.mp hcoord
    · exact (kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1
  · intro i j q
    dsimp only [kphiNativeCenteredCoordinates]
    abel
  · intro t ht hne
    obtain ⟨i0, hi0⟩ := ht
    let B : Set NativeWL1R3 := ⋂ i ∈ t,
      Metric.ball (kphiNativeChartCenter K z0 i.val -
        kphiNativeChartCenter K z0 i0.val) (R i.val / 2)
    have hEq : (kphiNativeCenteredCoordinates K z0 i0.val ⁻¹' B) =
        ⋂ i ∈ t, D.baseSet i := by
      ext q
      simp only [B, D, V, Set.mem_preimage, Set.mem_iInter, Metric.mem_ball]
      have hshift : ∀ i : S,
          kphiNativeCenteredCoordinates K z0 i0.val q -
            (kphiNativeChartCenter K z0 i.val - kphiNativeChartCenter K z0 i0.val) =
          kphiNativeCenteredCoordinates K z0 i.val q := by
        intro i
        dsimp only [kphiNativeCenteredCoordinates]
        abel
      constructor
      · intro h i hi
        simpa only [dist_eq_norm, hshift i, sub_zero] using h i hi
      · intro h i hi
        simpa only [dist_eq_norm, hshift i, sub_zero] using h i hi
    have hBpatch : B ⊆ kphiNativeCenteredPatch K z0 i0.val := by
      intro x hx
      simp only [B, Set.mem_iInter] at hx
      apply hinner i0.val
      simpa only [sub_self] using hx i0 hi0
    have hBconv : Convex ℝ B :=
      convex_iInter fun i => convex_iInter fun _hi => convex_ball _ _
    have hBne : B.Nonempty := by
      obtain ⟨q, hq⟩ := hne
      refine ⟨kphiNativeCenteredCoordinates K z0 i0.val q, ?_⟩
      change q ∈ kphiNativeCenteredCoordinates K z0 i0.val ⁻¹' B
      rw [hEq]
      exact hq
    rw [← hEq]
    exact (kphi_fixed_native_pullback_facts K z0 i0.val B hBpatch).2.2.1 hBconv hBne

#n6cc_no_info in
private theorem kphi_fixed_geometry_common_q :
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : kphiNativeCanonicalRegularity K A)
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K)
  (Rgeom : Complement K → ℝ)
  (hgeom : ∀ p : Complement K,
    0 < Rgeom p ∧ Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆
      kphiNativeCenteredPatch K z0 p)
  (S : Set (Complement K)),
  ∀ (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph),
  ∃ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
    toH K nu z0 Nq hNq =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
    (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
    (∀ c : S,
      let p := c.val
      let R := Rgeom p
      let a := kphiNativeCoefficients K z0 A hA hreg hflat b p Nq
      let μR : Measure NativeWL1R3 := volume.restrict (Metric.ball (0 : NativeWL1R3) R)
      let e : Fin 3 → NativeWL1R3 := fun i =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
      (∀ i : Fin 3, AEStronglyMeasurable (a i) μR ∧
        Integrable (fun x => ‖a i x‖ ^ 2) μR) ∧
      (∀ (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
        (∫ x, inner ℝ (a j x) v * fderiv ℝ φ x (e i) ∂μR) =
          (∫ x, inner ℝ (a i x) v * fderiv ℝ φ x (e j) ∂μR))) := by
  intro K nu hnu z0 A hA hreg hflat b Rgeom hgeom S u hu
  obtain ⟨Nq, hNq, hRep, hScalar, hGraph, hTests⟩ :=
    kphi_original_kernel_native_q K hnu z0 A hA hreg hflat u hu
  refine ⟨Nq, hNq, hRep, hScalar, ?_⟩
  intro c
  dsimp only
  constructor
  · exact cp127_actualCoefficients_localL2
      K hnu z0 A hA hreg hflat b c.val Nq hNq
      (Rgeom c.val) (hgeom c.val).1 (hgeom c.val).2
  · exact kphiNativeKernel_weakcurl_on_ball
      K hnu z0 A hA hreg hflat b c.val Nq hNq hGraph hScalar
      (Rgeom c.val) (hgeom c.val).1 (hgeom c.val).2

/-! Named shared-Data outputs. These wrappers do not redeclare that Data. -/

#n6cc_no_info in
/-- One actual countable geometry is chosen before all kernel elements. -/
theorem fixed_geometry_exists (K : Representative) (z0 : Circle) :
    ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
      (D : SimplyConnectedOpenCover (Complement K) S),
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
        K z0 Rgeom S D := by
  obtain ⟨Rgeom, S, D, hcount, hR, hEach, htranslation, hfinite⟩ :=
    kphi_fixed_geometry_cover K z0
  refine ⟨Rgeom, S, D, ?_⟩
  exact ⟨hcount, hR, hEach, htranslation, hfinite⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Chosen actual frames and their right constants are fixed before u. -/
theorem fixed_frames_exists
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K) (z0 : Circle)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeometry :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
        K z0 Rgeom S D) :
    ∃ Bframe : S → SU2,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames
        K A hA hreg hflat b S D Bframe := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  have hsub (i : S) :
      D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (ai i) := by
    have hi := hgeometry.2.2.1 i
    dsimp only at hi
    rcases hi with ⟨hr0, hrR, hshape, hcenter, hinnerOuter, hopen, hsimply,
      hcompact, hclosed, himage, hpsi, hleft⟩
    intro p hp
    have hpOuter :
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
          K z0 i.val p ∈ Metric.ball
            (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
            (Rgeom i.val) := by
      exact @hinnerOuter p hp
    have hpClosed :
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
          K z0 i.val p ∈ Metric.closedBall
            (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
            (Rgeom i.val) := by
      exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hpOuter))
    have hpU :
        p ∈ (complementSimplyConnectedOpenCover K).baseSet
          ((complementSimplyConnectedOpenCover K).indexAt i.val) := by
      exact @hclosed p hpClosed
    simpa only [ai,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex] using hpU
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let Cpar : SimplyConnectedOpenCover (Complement K) (Complement K) :=
    complementParallelCover K A hA hAr hflat
  let Upar : Complement K → Complement K → SU2 :=
    complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let P0 : (x : Complement K) → Path.Homotopic.Quotient b x :=
    actualComplementReferencePaths K b
  let R : S → Complement K → SU2 :=
    transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
  let G : S → Complement K → SU2 := fun i =>
    complementTransportedFrame K A hA hAr hflat b (ai i)
  have hconstants : ∀ i : S, ∃ B : SU2, ∀ x : Complement K,
      x ∈ D.baseSet i → G i x = R i x * B := by
    exact @native_to_chosen_frame_constant_on_patch
      K A hA hAr hflat b S D ai hsub
  choose Bframe hBframe using hconstants

  -- Keep the original fixedFrames packing after the typed fact:
  refine ⟨Bframe, ?_⟩
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames]
  refine ⟨hsub, hBframe, ?_⟩
  exact @chosen_frame_transition_exact K A hA hAr hflat b S D

#n6cc_no_info in
/-- SAME Nq supplies all fixed outer-ball coefficient L2 and weakcurl fields. -/
theorem fixed_native_witness
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeometry :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
        K z0 Rgeom S D)
    (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) :
    ∃ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness
        K nu z0 A hA hreg hflat b Rgeom S Nq hNq u := by
  obtain ⟨Nq, hNq, hRep, hScalar, hCoeff⟩ :=
    kphi_fixed_geometry_common_q K hnu z0 A hA hreg hflat b
      Rgeom hgeometry.2.1 S u hu
  refine ⟨Nq, hNq, ?_⟩
  exact ⟨hRep, hScalar, hCoeff⟩




/- Insert INSIDE the parent constructor namespace; no new namespace is opened here. -/
/-
Draft plain text only for the sealed 6.8 AE/class construction.
No actual .lean module is written by this agent; no Lean process has been run.
The parent merges this in the one connected constructor module AFTER its fresh
LOCAL-E and geometry/frame proof bodies. R1 imports are anticipatory until publication.
-/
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
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open FlatCorrespondence RepresentationDeformation
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_FIXED_GEOMETRY_FRAMES_NATIVE\n"

section AEClassConstructionDraft
open private kphiNativeBoundaryRegularity
  native_input_Data_kphiNativeCoordinateVector_whole_rfl
  kphiNativeGaugeAction_matrix
  kphiNativeSU2_matrix_unitary
  cp127ToMatrix_injective
  kphiNativeCenteredPatch_isOpen
  kphiNativePsi_contMDiffAt
  kphiNativeCenteredPatch_subset_domain
  kphiNativeCenteredCoordinates_measurable
  kphiNativePsi_measurable
  kphiNativePsi_centeredCoordinates
  kphiNativeCenteredCoordinates_psi
  cp127_patchedMeasure_map_centered_nativeDensity
  kphiNativeCenteredCoordinates_isOpenMap
  kphi_native_test_products_integrable
  cp127_actualCoefficients_localL2
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput


/- These are exact aliases to public shared Data, not new hypotheses. If the
parent already declares them in its common prologue, omit this alias block. -/


#n6cc_no_info in
private def kphi_patchRepresentative
    {X ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (index : X → ι) (L : ι → ι → X → E →ₗ[ℝ] E)
    (c : ι → ι → X → E) (q : ι → X → E) : ι → X → E :=
  fun i x => L i (index x) x (q (index x) x) + c i (index x) x

#n6cc_no_info in
/-- Exact transition compatibility follows from the existing linear/affine cocycle laws. -/
private theorem kphi_patchRepresentative_compatible
    {X ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ι → Set X) (index : X → ι) (hcover : ∀ x, x ∈ U (index x))
    (L : ι → ι → X → E →ₗ[ℝ] E) (c : ι → ι → X → E)
    (hL : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      (L i j x).comp (L j k x) = L i k x)
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c i k x = L i j x (c j k x) + c i j x)
    (q : ι → X → E) (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    kphi_patchRepresentative index L c q i x =
      L i j x (kphi_patchRepresentative index L c q j x) + c i j x := by
  dsimp only [kphi_patchRepresentative]
  rw [map_add, ← LinearMap.comp_apply, hL i j (index x) x hi hj (hcover x),
    hc i j (index x) x hi hj (hcover x)]
  abel

#n6cc_no_info in
/-- A countable common conull set makes the exact representative equal to each
original local representative almost everywhere; index need not be measurable. -/
private theorem kphi_patchRepresentative_ae
    {X ι E : Type*} [MeasurableSpace X] [Countable ι]
    [AddCommGroup E] [Module ℝ E] (mu : Measure X)
    (U : ι → Set X) (index : X → ι) (hcover : ∀ x, x ∈ U (index x))
    (L : ι → ι → X → E →ₗ[ℝ] E) (c : ι → ι → X → E)
    (q : ι → X → E)
    (hAE : ∀ i j, ∀ᵐ x ∂mu, x ∈ U i → x ∈ U j →
      q i x = L i j x (q j x) + c i j x) (i : ι) :
    ∀ᵐ x ∂mu, x ∈ U i → kphi_patchRepresentative index L c q i x = q i x := by
  have hAll : ∀ᵐ x ∂mu, ∀ i j, x ∈ U i → x ∈ U j →
      q i x = L i j x (q j x) + c i j x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hAE i j))
  filter_upwards [hAll] with x hx
  intro hi
  exact (hx i (index x) hi (hcover x)).symm

#n6cc_no_info in
private theorem kphi_primitiveMonodromyH1_eq_of_localConstants
{X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
{κ : Type*} {b : X} (D : SimplyConnectedOpenCover X κ)
(P0 : (x : X) → Path.Homotopic.Quotient b x)
(ρ : FundamentalGroup X b →* SU2)
(q₁ q₂ : κ → X → su2)
(h₁ : ∀ i j, IsLocallyConstant (fun x : ↥(D.baseSet i ∩ D.baseSet j) =>
  primitiveShift (adjointBundleCore D P0 ρ) q₁ i j x.val))
(h₂ : ∀ i j, IsLocallyConstant (fun x : ↥(D.baseSet i ∩ D.baseSet j) =>
  primitiveShift (adjointBundleCore D P0 ρ) q₂ i j x.val))
(k : κ → X → su2)
(hk : ∀ i, IsLocallyConstant (fun x : ↥(D.baseSet i) => k i x.val))
(hdiff : ∀ i j x, x ∈ D.baseSet i ∩ D.baseSet j →
  primitiveShift (adjointBundleCore D P0 ρ) q₁ i j x -
    primitiveShift (adjointBundleCore D P0 ρ) q₂ i j x =
  k j x - (adjointBundleCore D P0 ρ).coordChange i j x (k i x)) :
groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle D P0 ρ q₁ h₁) =
groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle D P0 ρ q₂ h₂) := by
  classical
  let Z := adjointBundleCore D P0 ρ
  let δ : κ → X → su2 := fun i x => q₁ i x - q₂ i x
  have hδ : ∀ i j, IsLocallyConstant
      (fun x : ↥(D.baseSet i ∩ D.baseSet j) =>
        primitiveShift Z δ i j x.val) := by
    intro i j
    exact primitiveDifference_shift_locallyConstant D P0 ρ q₁ q₂ h₁ h₂ i j
  have hδk (i j : κ) (x : X) (hx : x ∈ D.baseSet i ∩ D.baseSet j) :
      primitiveShift Z δ i j x =
        k j x - Z.coordChange i j x (k i x) := by
    calc
      primitiveShift Z δ i j x =
          primitiveShift Z q₁ i j x - primitiveShift Z q₂ i j x := by
        change (q₁ j x - q₂ j x) -
            Z.coordChange i j x (q₁ i x - q₂ i x) =
          (q₁ j x - Z.coordChange i j x (q₁ i x)) -
            (q₂ j x - Z.coordChange i j x (q₂ i x))
        rw [map_sub]
        abel
      _ = k j x - Z.coordChange i j x (k i x) := hdiff i j x hx
  let S := adjointPrimitiveCore D P0 ρ δ hδ
  let σ : X → S.TotalSpace :=
    fun x => ⟨x, ⟨-k (D.indexAt x) x⟩⟩
  have hσ_chart (i : κ) (x : X) (hx : x ∈ D.baseSet i) :
      ((S.localTriv i (σ x)).2).value = -k i x := by
    change Z.coordChange (D.indexAt x) i x (-k (D.indexAt x) x) -
      primitiveShift Z δ (D.indexAt x) i x = -k i x
    rw [hδk (D.indexAt x) i x ⟨D.mem_baseSet_at x, hx⟩]
    simp only [map_neg]
    abel
  have hσ_continuous : Continuous σ := by
    apply continuous_discreteCurve_of_local_germs S σ continuous_id
    intro x i hx
    change x ∈ D.baseSet i at hx
    have he := locallyConstant_open_germ
      (D.isOpen_baseSet i) (k i) (hk i) hx
    filter_upwards [(D.isOpen_baseSet i).mem_nhds hx, he] with y hyUi hyk
    apply DiscretePrimitiveFiber.ext
    rw [hσ_chart i y hyUi, hσ_chart i x hx]
    exact congrArg (fun v : su2 => -v) hyk
  let σc : C(X, S.TotalSpace) := ⟨σ, hσ_continuous⟩
  have hσc_proj : S.proj ∘ σc = id := by
    funext x
    rfl
  have hzero :
      groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle D P0 ρ δ hδ) = 0 :=
    primitiveMonodromy_H1_zero_of_section D P0 ρ δ hδ σc hσc_proj
  have hlin := primitiveMonodromyH1_combination D P0 ρ q₁ q₂ δ
    h₁ h₂ hδ (1 : ℝ) (-1 : ℝ) (by
      intro i x hx
      simp only [δ, one_smul, neg_one_smul, sub_eq_add_neg])
  rw [hzero, one_smul, neg_one_smul] at hlin
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hlin.symm)

private abbrev cp134WeakGauge (g : SU2) :
    HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
    (g : Matrix2)

#n6cc_no_info in
private theorem cp134WeakGauge_inv_matrix (g : SU2) :
    ((g⁻¹ : SU2) : Matrix2) = Matrix.conjTranspose (g : Matrix2) := by
  have hg := kphiNativeSU2_matrix_unitary g
  have hcancel : (g : Matrix2) * ((g⁻¹ : SU2) : Matrix2) = 1 := by
    change ((g * g⁻¹ : SU2) : Matrix2) = ((1 : SU2) : Matrix2)
    rw [mul_inv_cancel]
  calc
    ((g⁻¹ : SU2) : Matrix2) = (1 : Matrix2) * ((g⁻¹ : SU2) : Matrix2) :=
      (one_mul _).symm
    _ = (Matrix.conjTranspose (g : Matrix2) * (g : Matrix2)) *
        ((g⁻¹ : SU2) : Matrix2) := by rw [hg.1]
    _ = Matrix.conjTranspose (g : Matrix2) *
        ((g : Matrix2) * ((g⁻¹ : SU2) : Matrix2)) := Matrix.mul_assoc _ _ _
    _ = Matrix.conjTranspose (g : Matrix2) := by rw [hcancel, mul_one]

#n6cc_no_info in
private theorem cp134WeakGauge_mul_apply (g h : SU2) (v : HilbertSU2) :
    cp134WeakGauge (g * h) v = cp134WeakGauge g (cp134WeakGauge h v) := by
  have hg := kphiNativeSU2_matrix_unitary g
  have hh := kphiNativeSU2_matrix_unitary h
  have hgh := kphiNativeSU2_matrix_unitary (g * h)
  apply cp127ToMatrix_injective
  change toMatrix (kphiNativeGaugeAction ((g * h : SU2) : Matrix2) v) =
    toMatrix (kphiNativeGaugeAction (g : Matrix2)
      (kphiNativeGaugeAction (h : Matrix2) v))
  rw [kphiNativeGaugeAction_matrix _ hgh.1 hgh.2,
    kphiNativeGaugeAction_matrix _ hg.1 hg.2,
    kphiNativeGaugeAction_matrix _ hh.1 hh.2]
  change ((g : Matrix2) * (h : Matrix2)) * toMatrix v *
      Matrix.conjTranspose ((g : Matrix2) * (h : Matrix2)) =
    (g : Matrix2) * ((h : Matrix2) * toMatrix v * Matrix.conjTranspose (h : Matrix2)) *
      Matrix.conjTranspose (g : Matrix2)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#n6cc_no_info in
private theorem cp134WeakGauge_toActual (g : SU2) (v : HilbertSU2) :
    toActual (cp134WeakGauge g v) = adjointLinear g (toActual v) := by
  have hg := kphiNativeSU2_matrix_unitary g
  apply Subtype.ext
  change toMatrix (kphiNativeGaugeAction (g : Matrix2) v) =
    (g : Matrix2) * toMatrix v * ((g⁻¹ : SU2) : Matrix2)
  rw [kphiNativeGaugeAction_matrix _ hg.1 hg.2,
    cp134WeakGauge_inv_matrix]

#n6cc_no_info in
private theorem cp134WeakGauge_toActual_symm (g : SU2) (v : su2) :
    toActual.symm (adjointLinear g v) =
      cp134WeakGauge g (toActual.symm v) := by
  apply toActual.injective
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (cp134WeakGauge_toActual g (toActual.symm v)).symm

#n6cc_no_info in
private theorem cp134WeakGauge_cancel_apply
    (Ri Bi Gai : SU2) (hGai : Gai = Ri * Bi) (v : HilbertSU2) :
    cp134WeakGauge Bi ((cp134WeakGauge Gai).symm v) =
      (cp134WeakGauge Ri).symm v := by
  apply (cp134WeakGauge Ri).injective
  calc
    cp134WeakGauge Ri (cp134WeakGauge Bi ((cp134WeakGauge Gai).symm v)) =
        cp134WeakGauge (Ri * Bi) ((cp134WeakGauge Gai).symm v) :=
      (cp134WeakGauge_mul_apply Ri Bi _).symm
    _ = cp134WeakGauge Gai ((cp134WeakGauge Gai).symm v) := by rw [← hGai]
    _ = v := (cp134WeakGauge Gai).apply_symm_apply v
    _ = cp134WeakGauge Ri ((cp134WeakGauge Ri).symm v) :=
      ((cp134WeakGauge Ri).apply_symm_apply v).symm

#n6cc_no_info in
private theorem cp134WeakGauge_relative
    (Ri Rj : SU2) (v : HilbertSU2) :
    toActual.symm (adjointLinear (Rj⁻¹ * Ri) (toActual v)) =
      (cp134WeakGauge Rj).symm (cp134WeakGauge Ri v) := by
  rw [cp134WeakGauge_toActual_symm]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  apply (cp134WeakGauge Rj).injective
  rw [← cp134WeakGauge_mul_apply]
  simp only [mul_inv_cancel_left, LinearIsometryEquiv.apply_symm_apply]


#n6cc_no_info in
private theorem kphi_f4_native_ae_on_centered_set_iff
    (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z0 : Circle) (p0 : Complement K)
    (B : Set NativeWL1R3) (hB : MeasurableSet B)
    (hpatch : B ⊆ kphiNativeCenteredPatch K z0 p0)
    (P : Complement K → Prop) :
    (∀ᵐ p ∂(patchedConeMeasure K nu).restrict
        ((kphiNativeCenteredCoordinates K z0 p0) ⁻¹' B), P p) ↔
      ∀ᵐ x ∂(volume : Measure NativeWL1R3).restrict B,
        P (kphiNativePsi K z0 p0 x) := by
  let χ := kphiNativeCenteredCoordinates K z0 p0
  let ψ := kphiNativePsi K z0 p0
  let μV := (patchedConeMeasure K nu).restrict (χ ⁻¹' B)
  let μB := (volume : Measure NativeWL1R3).restrict B
  have hχ : Measurable χ :=
    kphiNativeCenteredCoordinates_measurable K z0 p0
  have hψ : Measurable ψ :=
    kphiNativePsi_measurable K z0 p0
  have hleft : ∀ p : Complement K, ψ (χ p) = p :=
    kphiNativePsi_centeredCoordinates K z0 p0
  have hBΩ : B ⊆ kphiNativeCenteredDomain K z0 p0 :=
    hpatch.trans (kphiNativeCenteredPatch_subset_domain K z0 p0)
  obtain ⟨c, hc, hmap0⟩ :=
    cp127_patchedMeasure_map_centered_nativeDensity K nu z0 p0
  let d : NativeWL1R3 → ℝ≥0∞ := fun x =>
    (c : ℝ≥0∞) * ENNReal.ofReal
      (nativeConeCoordinateDensity K nu z0 (ψ x))
  have hden : Measurable (fun x : NativeWL1R3 =>
      nativeConeCoordinateDensity K nu z0 (ψ x)) :=
    ((nativeConeCoordinateDensity_contMDiff K hnu.ne' z0).continuous.measurable).comp hψ
  have hd : Measurable d := measurable_const.mul hden.ennreal_ofReal
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hd0 : ∀ x : NativeWL1R3, d x ≠ 0 := by
    intro x
    exact mul_ne_zero hc0
      (ENNReal.ofReal_pos.mpr (nativeConeCoordinateDensity_pos K hnu.ne' z0 (ψ x))).ne'
  have hmap : Measure.map χ μV = μB.withDensity d := by
    calc
      Measure.map χ μV =
          (Measure.map χ (patchedConeMeasure K nu)).restrict B :=
        (Measure.restrict_map hχ hB).symm
      _ = ((volume : Measure NativeWL1R3).withDensity d).restrict B := by
        rw [hmap0, Measure.restrict_restrict_of_subset hBΩ]
      _ = μB.withDensity d := restrict_withDensity hB d
  have hback : Measure.map ψ (μB.withDensity d) = μV := by
    rw [← hmap, Measure.map_map hψ hχ]
    rw [show ψ ∘ χ = id from funext hleft, Measure.map_id]
  have hψweighted : Measure.QuasiMeasurePreserving ψ (μB.withDensity d) μV :=
    ⟨hψ, by rw [hback]⟩
  have hψQ : Measure.QuasiMeasurePreserving ψ μB μV :=
    hψweighted.mono_left
      (withDensity_absolutelyContinuous' hd.aemeasurable
        (Filter.Eventually.of_forall hd0))
  have hχQ : Measure.QuasiMeasurePreserving χ μV μB :=
    ⟨hχ, by rw [hmap]; exact withDensity_absolutelyContinuous μB d⟩
  constructor
  · intro h
    exact hψQ.ae h
  · intro h
    have hp : ∀ᵐ p ∂μV, P (ψ (χ p)) := hχQ.ae h
    simpa only [hleft] using hp

#n6cc_no_info in
private theorem kphi_f4_native_coefficients_congr_ae
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (B : Set NativeWL1R3) (hB : MeasurableSet B)
    (hpatch : B ⊆ kphiNativeCenteredPatch K z0 p0)
    (N₁ N₂ : NativeField K)
    (hN : ∀ᵐ p ∂patchedConeMeasure K nu, N₁ p = N₂ p) :
    ∀ i : Fin 3,
      kphiNativeCoefficients K z0 A hA hreg hflat b p0 N₁ i
        =ᵐ[(volume : Measure NativeWL1R3).restrict B]
      kphiNativeCoefficients K z0 A hA hreg hflat b p0 N₂ i := by
  have hpull :
      ∀ᵐ x ∂(volume : Measure NativeWL1R3).restrict B,
        N₁ (kphiNativePsi K z0 p0 x) = N₂ (kphiNativePsi K z0 p0 x) :=
    (kphi_f4_native_ae_on_centered_set_iff K hnu z0 p0 B hB hpatch
      (fun p => N₁ p = N₂ p)).mp (ae_restrict_of_ae hN)
  intro i
  filter_upwards [hpull] with x hx
  simp only [kphiNativeCoefficients, hx]

#n6cc_no_info in
private theorem kphi_f4_native_intrinsic_ae_constant
    (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z0 : Circle) (p0 : Complement K)
    (B : Set NativeWL1R3) (hB : MeasurableSet B)
    (hpatch : B ⊆ kphiNativeCenteredPatch K z0 p0)
    (q : Complement K → su2) (c : NativeWL1HSU2)
    (hq : (fun x => q (kphiNativePsi K z0 p0 x))
      =ᵐ[(volume : Measure NativeWL1R3).restrict B] (fun _ => toActual c)) :
    q =ᵐ[(patchedConeMeasure K nu).restrict
        ((kphiNativeCenteredCoordinates K z0 p0) ⁻¹' B)]
      (fun _ => toActual c) := by
  exact (kphi_f4_native_ae_on_centered_set_iff K hnu z0 p0 B hB hpatch
    (fun p => q p = toActual c)).mpr hq


#n6cc_no_info in
private theorem kphi_f4_translated_local_memLp_two
    (R s : ℝ) (δ center : NativeWL1R3) (f : NativeWL1R3 → NativeWL1HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : NativeWL1R3) R)))
    (h2 : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Metric.ball (0 : NativeWL1R3) R)))
    (hinside : ∀ y ∈ Metric.ball center s, y + δ ∈ Metric.ball (0 : NativeWL1R3) R) :
    MemLp (fun y => f (y + δ)) 2 (volume.restrict (Metric.ball center s)) := by
  classical
  have hbase : MemLp f 2 (volume.restrict (Metric.ball (0 : NativeWL1R3) R)) :=
    (memLp_two_iff_integrable_sq_norm ha).2 h2
  have hext : MemLp ((Metric.ball (0 : NativeWL1R3) R).indicator f) 2
      (volume : Measure NativeWL1R3) :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2 hbase
  have htranslated := hext.comp_measurePreserving
    (measurePreserving_add_right (volume : Measure NativeWL1R3) δ)
  have hlocal : MemLp
      (fun y => (Metric.ball (0 : NativeWL1R3) R).indicator f (y + δ)) 2
      (volume.restrict (Metric.ball center s)) := by
    simpa only [Function.comp_def] using
      (MeasureTheory.MemLp.restrict (Metric.ball center s) htranslated)
  have hAE :
      (fun y => (Metric.ball (0 : NativeWL1R3) R).indicator f (y + δ))
        =ᵐ[volume.restrict (Metric.ball center s)] (fun y => f (y + δ)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    simp only [Set.indicator_of_mem (hinside y hy)]
  exact MeasureTheory.MemLp.ae_eq hAE hlocal

#n6cc_no_info in
private theorem kphi_f4_local_scalar_test_integrable
    (center : NativeWL1R3) (s : ℝ) (f : NativeWL1R3 → NativeWL1HSU2)
    (hf : MemLp f 2 (volume.restrict (Metric.ball center s)))
    (C : NativeWL1HSU2 →L[ℝ] NativeWL1HSU2) (v : NativeWL1HSU2)
    (θ : NativeWL1R3 → ℝ) (hθ : Continuous θ) :
    Integrable (fun y => inner ℝ (C (f y)) v * θ y)
      (volume.restrict (Metric.ball center s)) := by
  let μ : Measure NativeWL1R3 := volume.restrict (Metric.ball center s)
  have hfinite : (volume : Measure NativeWL1R3) (Metric.ball center s) < ⊤ :=
    measure_ball_lt_top
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfinite⟩
  have hf' : MemLp f 2 μ := hf
  have hfi : Integrable f μ := MemLp.integrable (by norm_num) hf'
  have hCf : Integrable (fun y => C (f y)) μ := C.integrable_comp hfi
  have hscalar : Integrable (fun y => inner ℝ (C (f y)) v) μ :=
    hCf.inner_const v
  obtain ⟨M, hM⟩ := (isCompact_closedBall center s).exists_bound_of_continuousOn
    hθ.continuousOn
  have hbound : ∀ᵐ y ∂μ, ‖θ y‖ ≤ M := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    exact hM y (Metric.ball_subset_closedBall hy)
  exact hscalar.mul_bdd hθ.aestronglyMeasurable hbound


#n6cc_no_info in
private theorem kphi_f4_weak_transport_translate_clm
    (R s : ℝ) (δ center : NativeWL1R3) (Q a : NativeWL1R3 → NativeWL1HSU2) (u : NativeWL1R3)
    (C : NativeWL1HSU2 →L[ℝ] NativeWL1HSU2)
    (hinside : ∀ y ∈ Metric.ball center s, y + δ ∈ Metric.ball (0 : NativeWL1R3) R)
    (hweak : ∀ (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
      (∫ x in Metric.ball (0 : NativeWL1R3) R,
        inner ℝ (Q x) v * fderiv ℝ φ x u) =
      -(∫ x in Metric.ball (0 : NativeWL1R3) R, inner ℝ (a x) v * φ x))
    (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hcompact : HasCompactSupport φ) (hsupport : tsupport φ ⊆ Metric.ball center s) :
    (∫ y in Metric.ball center s,
      inner ℝ (C (Q (y + δ))) v * fderiv ℝ φ y u) =
    -(∫ y in Metric.ball center s,
      inner ℝ (C (a (y + δ))) v * φ y) := by
  classical
  let ψ : NativeWL1R3 → ℝ := fun x => φ (x - δ)
  let τ : NativeWL1R3 ≃ₜ NativeWL1R3 :=
    { toEquiv :=
        { toFun := fun x => x - δ
          invFun := fun x => x + δ
          left_inv := by intro x; simp
          right_inv := by intro x; simp }
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }
  have hderivZero : ∀ (f : NativeWL1R3 → ℝ) (x : NativeWL1R3),
      x ∉ tsupport f → fderiv ℝ f x = 0 := by
    intro f x hx
    have hlocal : f =ᶠ[𝓝 x] (0 : NativeWL1R3 → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    calc
      fderiv ℝ f x = fderiv ℝ (0 : NativeWL1R3 → ℝ) x := hlocal.fderiv_eq
      _ = 0 := by simp
  have hψsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) ψ := by
    simpa only [ψ, Function.comp_def, id_eq] using
      hφ.comp (contDiff_id.sub contDiff_const)
  have hψcompact : HasCompactSupport ψ := by
    change HasCompactSupport (φ ∘ τ)
    exact hcompact.comp_homeomorph τ
  have hψsupport : tsupport ψ ⊆ Metric.ball (0 : NativeWL1R3) R := by
    have hsub : tsupport ψ ⊆ (fun x : NativeWL1R3 => x - δ) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_id.sub continuous_const)
    intro x hx
    have hxR := hinside (x - δ) (hsupport (hsub hx))
    simpa only [sub_add_cancel] using hxR
  have hψderiv (x : NativeWL1R3) : fderiv ℝ ψ x = fderiv ℝ φ (x - δ) := by
    have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hchain := ((hφdiff (x - δ)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const δ)).fderiv
    simpa [ψ, Function.comp_def] using hchain
  have hOrigL :
      (∫ x in Metric.ball (0 : NativeWL1R3) R,
        inner ℝ (Q x) (C.adjoint v) * fderiv ℝ ψ x u) =
      (∫ x, inner ℝ (Q x) (C.adjoint v) * fderiv ℝ ψ x u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport ψ := fun h => hx (hψsupport h)
    simp [hderivZero ψ x hxt]
  have hOrigR :
      (∫ x in Metric.ball (0 : NativeWL1R3) R,
        inner ℝ (a x) (C.adjoint v) * ψ x) =
      (∫ x, inner ℝ (a x) (C.adjoint v) * ψ x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport ψ := fun h => hx (hψsupport h)
    simp [image_eq_zero_of_notMem_tsupport hxt]
  have hw := hweak ψ (C.adjoint v) hψsmooth hψcompact hψsupport
  rw [hOrigL, hOrigR] at hw
  have hTransL :
      (∫ y, inner ℝ (C (Q (y + δ))) v * fderiv ℝ φ y u) =
      (∫ x, inner ℝ (Q x) (C.adjoint v) * fderiv ℝ ψ x u) := by
    calc
      _ = (∫ y, inner ℝ (Q (y + δ)) (C.adjoint v) *
          fderiv ℝ ψ (y + δ) u) := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [hψderiv, add_sub_cancel_right, C.adjoint_inner_right]
      _ = _ := by
        letI : MeasurableSpace NativeWL1R3 :=
          (measureSpaceOfInnerProductSpace :
            MeasureSpace NativeWL1R3).toMeasurableSpace
        exact MeasureTheory.integral_add_right_eq_self
          (G := NativeWL1R3) (E := ℝ)
          (μ := (volume : Measure NativeWL1R3))
          (fun x : NativeWL1R3 =>
            inner ℝ (Q x) (C.adjoint v) * fderiv ℝ ψ x u)
          δ
  have hTransR :
      (∫ y, inner ℝ (C (a (y + δ))) v * φ y) =
      (∫ x, inner ℝ (a x) (C.adjoint v) * ψ x) := by
    calc
      _ = (∫ y, inner ℝ (a (y + δ)) (C.adjoint v) * ψ (y + δ)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [ψ, add_sub_cancel_right, C.adjoint_inner_right]
      _ = _ := by
        letI : MeasurableSpace NativeWL1R3 :=
          (measureSpaceOfInnerProductSpace :
            MeasureSpace NativeWL1R3).toMeasurableSpace
        exact MeasureTheory.integral_add_right_eq_self
          (G := NativeWL1R3) (E := ℝ)
          (μ := (volume : Measure NativeWL1R3))
          (fun x : NativeWL1R3 =>
            inner ℝ (a x) (C.adjoint v) * ψ x)
          δ
  have hLocalL :
      (∫ y in Metric.ball center s,
        inner ℝ (C (Q (y + δ))) v * fderiv ℝ φ y u) =
      (∫ y, inner ℝ (C (Q (y + δ))) v * fderiv ℝ φ y u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hyt : y ∉ tsupport φ := fun h => hy (hsupport h)
    simp [hderivZero φ y hyt]
  have hLocalR :
      (∫ y in Metric.ball center s,
        inner ℝ (C (a (y + δ))) v * φ y) =
      (∫ y, inner ℝ (C (a (y + δ))) v * φ y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hyt : y ∉ tsupport φ := fun h => hy (hsupport h)
    simp [image_eq_zero_of_notMem_tsupport hyt]
  rw [hLocalL, hLocalR, hTransL, hTransR]
  exact hw

#n6cc_no_info in
private theorem kphi_f4_weak_overlap_difference
    (Ri Rj s : ℝ) (δ center : NativeWL1R3) (Qi Qj : NativeWL1R3 → NativeWL1HSU2)
    (ai aj : Fin 3 → NativeWL1R3 → NativeWL1HSU2) (e : Fin 3 → NativeWL1R3)
    (C : NativeWL1HSU2 →L[ℝ] NativeWL1HSU2)
    (hQi : AEStronglyMeasurable Qi (volume.restrict (Metric.ball (0 : NativeWL1R3) Ri)))
    (hQi2 : Integrable (fun x => ‖Qi x‖ ^ 2) (volume.restrict (Metric.ball (0 : NativeWL1R3) Ri)))
    (hQj : AEStronglyMeasurable Qj (volume.restrict (Metric.ball (0 : NativeWL1R3) Rj)))
    (hQj2 : Integrable (fun x => ‖Qj x‖ ^ 2) (volume.restrict (Metric.ball (0 : NativeWL1R3) Rj)))
    (hinsidei : ∀ y ∈ Metric.ball center s, y + δ ∈ Metric.ball (0 : NativeWL1R3) Ri)
    (hinsidej : Metric.ball center s ⊆ Metric.ball (0 : NativeWL1R3) Rj)
    (hwi : ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) Ri →
      (∫ x in Metric.ball (0 : NativeWL1R3) Ri, inner ℝ (Qi x) v * fderiv ℝ φ x (e k)) =
      -(∫ x in Metric.ball (0 : NativeWL1R3) Ri, inner ℝ (ai k x) v * φ x))
    (hwj : ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) Rj →
      (∫ x in Metric.ball (0 : NativeWL1R3) Rj, inner ℝ (Qj x) v * fderiv ℝ φ x (e k)) =
      -(∫ x in Metric.ball (0 : NativeWL1R3) Rj, inner ℝ (aj k x) v * φ x))
    (hder : ∀ k : Fin 3,
      aj k =ᵐ[volume.restrict (Metric.ball center s)] (fun y => C (ai k (y + δ)))) :
    AEStronglyMeasurable (fun y => Qj y - C (Qi (y + δ)))
        (volume.restrict (Metric.ball center s)) ∧
    Integrable (fun y => ‖Qj y - C (Qi (y + δ))‖ ^ 2)
        (volume.restrict (Metric.ball center s)) ∧
    ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball center s →
      (∫ y in Metric.ball center s,
        inner ℝ (Qj y - C (Qi (y + δ))) v * fderiv ℝ φ y (e k)) = 0 := by
  classical
  let μB : Measure NativeWL1R3 := volume.restrict (Metric.ball center s)
  have hi : MemLp (fun y => Qi (y + δ)) 2 μB :=
    kphi_f4_translated_local_memLp_two Ri s δ center Qi hQi hQi2 hinsidei
  have hj : MemLp Qj 2 μB := by
    have h := kphi_f4_translated_local_memLp_two Rj s (0 : NativeWL1R3) center Qj hQj hQj2
      (by intro y hy; simpa only [add_zero] using hinsidej hy)
    simpa only [add_zero] using h
  have hCmeas : AEStronglyMeasurable (fun y => C (Qi (y + δ))) μB :=
    C.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hi2 : Integrable (fun y => ‖Qi (y + δ)‖ ^ 2) μB :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).1 hi
  have hC2 : Integrable (fun y => ‖C (Qi (y + δ))‖ ^ 2) μB := by
    apply (hi2.const_mul (‖C‖ ^ 2)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hCmeas.norm)
    filter_upwards [] with y
    calc
      ‖‖C (Qi (y + δ))‖ ^ 2‖ = ‖C (Qi (y + δ))‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (‖C‖ * ‖Qi (y + δ)‖) ^ 2 := by
        gcongr
        exact C.le_opNorm _
      _ = ‖C‖ ^ 2 * ‖Qi (y + δ)‖ ^ 2 := by ring
  have hC : MemLp (fun y => C (Qi (y + δ))) 2 μB :=
    (memLp_two_iff_integrable_sq_norm hCmeas).2 hC2
  have hw : MemLp (fun y => Qj y - C (Qi (y + δ))) 2 μB := hj.sub hC
  refine ⟨hw.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw, ?_⟩
  intro k φ v hφ hcompact hsupport
  let θ : NativeWL1R3 → ℝ := fun y => fderiv ℝ φ y (e k)
  have hθ : Continuous θ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hjInt : Integrable (fun y => inner ℝ (Qj y) v * θ y) μB := by
    simpa using kphi_f4_local_scalar_test_integrable center s Qj hj
      (ContinuousLinearMap.id ℝ NativeWL1HSU2) v θ hθ
  have hiInt : Integrable (fun y => inner ℝ (C (Qi (y + δ))) v * θ y) μB :=
    kphi_f4_local_scalar_test_integrable center s (fun y => Qi (y + δ)) hi C v θ hθ
  have hWi := kphi_f4_weak_transport_translate_clm Ri s δ center Qi (ai k) (e k)
    C hinsidei (hwi k) φ v hφ hcompact hsupport
  have hWj :
      (∫ y in Metric.ball center s, inner ℝ (Qj y) v * fderiv ℝ φ y (e k)) =
      -(∫ y in Metric.ball center s, inner ℝ (aj k y) v * φ y) := by
    have h := kphi_f4_weak_transport_translate_clm Rj s (0 : NativeWL1R3) center
      Qj (aj k) (e k) (ContinuousLinearMap.id ℝ NativeWL1HSU2)
      (by intro y hy; simpa only [add_zero] using hinsidej hy)
      (hwj k) φ v hφ hcompact hsupport
    simpa using h
  have hDerIntegral :
      (∫ y in Metric.ball center s, inner ℝ (aj k y) v * φ y) =
      (∫ y in Metric.ball center s, inner ℝ (C (ai k (y + δ))) v * φ y) := by
    apply integral_congr_ae
    filter_upwards [hder k] with y hy
    rw [hy]
  change (∫ y, inner ℝ (Qj y - C (Qi (y + δ))) v * θ y ∂μB) = 0
  calc
    _ = (∫ y, inner ℝ (Qj y) v * θ y ∂μB) -
        (∫ y, inner ℝ (C (Qi (y + δ))) v * θ y ∂μB) := by
      simpa only [inner_sub_left, sub_mul] using integral_sub hjInt hiInt
    _ = 0 := by
      dsimp only [θ, μB]
      rw [hWj, hWi, hDerIntegral]
      ring


#n6cc_no_info in
private theorem kphi_f4_centered_coordinates_shift
    (K : Representative) (z0 : Circle) (pi pj p : Complement K) :
    kphiNativeCenteredCoordinates K z0 pi p =
      kphiNativeCenteredCoordinates K z0 pj p +
        (kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi) := by
  change kphiNativeActualCE (complementCoordinates K z0 p) -
      kphiNativeChartCenter K z0 pi =
    (kphiNativeActualCE (complementCoordinates K z0 p) -
      kphiNativeChartCenter K z0 pj) +
        (kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi)
  exact (sub_add_sub_cancel _ _ _).symm

#n6cc_no_info in
private theorem kphi_f4_psi_shift
    (K : Representative) (z0 : Circle) (pi pj : Complement K)
    (y : NativeWL1R3)
    (hi : y + (kphiNativeChartCenter K z0 pj -
      kphiNativeChartCenter K z0 pi) ∈ kphiNativeCenteredPatch K z0 pi)
    (hj : y ∈ kphiNativeCenteredPatch K z0 pj) :
    kphiNativePsi K z0 pi
        (y + (kphiNativeChartCenter K z0 pj -
          kphiNativeChartCenter K z0 pi)) =
      kphiNativePsi K z0 pj y := by
  have hleft :
      Function.LeftInverse (kphiNativePsi K z0 pi)
        (kphiNativeCenteredCoordinates K z0 pi) :=
    kphiNativePsi_centeredCoordinates K z0 pi
  have hiΩ :
      y + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi) ∈ kphiNativeCenteredDomain K z0 pi :=
    (kphiNativeCenteredPatch_subset_domain K z0 pi) hi
  have hjΩ : y ∈ kphiNativeCenteredDomain K z0 pj :=
    (kphiNativeCenteredPatch_subset_domain K z0 pj) hj
  have hrighti :
      kphiNativeCenteredCoordinates K z0 pi
        (kphiNativePsi K z0 pi
          (y + (kphiNativeChartCenter K z0 pj -
            kphiNativeChartCenter K z0 pi))) =
        y + (kphiNativeChartCenter K z0 pj -
          kphiNativeChartCenter K z0 pi) :=
    kphiNativeCenteredCoordinates_psi K z0 pi _ hiΩ
  have hrightj :
      kphiNativeCenteredCoordinates K z0 pj
        (kphiNativePsi K z0 pj y) = y :=
    kphiNativeCenteredCoordinates_psi K z0 pj y hjΩ
  have hshift :
      kphiNativeCenteredCoordinates K z0 pi
          (kphiNativePsi K z0 pj y) =
        y + (kphiNativeChartCenter K z0 pj -
          kphiNativeChartCenter K z0 pi) :=
    (kphi_f4_centered_coordinates_shift K z0 pi pj
      (kphiNativePsi K z0 pj y)).trans
        (congrArg
          (fun z => z + (kphiNativeChartCenter K z0 pj -
            kphiNativeChartCenter K z0 pi)) hrightj)
  exact hleft.injective (hrighti.trans hshift.symm)

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_BEFORE_GENERIC_MFDERIV\n"

#n6cc_no_info in
private theorem kphi_f4_mfderiv_translation_apply_cp134c
    {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ F H)
    (f g : E → M) (δ y v : E)
    (hfg : (f ∘ fun x : E => x + δ) =ᶠ[𝓝 y] g)
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f (y + δ)) :
    mfderiv 𝓘(ℝ, E) I f (y + δ) v =
      mfderiv 𝓘(ℝ, E) I g y v := by
  let τ : E → E := fun x => x + δ
  have hτfd : HasFDerivAt τ (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).add_const δ
  have hτmd :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) τ y := by
    exact hτfd.differentiableAt.mdifferentiableAt
  have hτder :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) τ y =
        ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv, hτfd.fderiv]
    ext w
    rfl
  have heq : (f ∘ τ) =ᶠ[𝓝 y] g := hfg
  have heqder := Filter.EventuallyEq.mfderiv_eq
    (I := 𝓘(ℝ, E)) (I' := I) heq
  have hcomp := mfderiv_comp y hf hτmd
  have hv := congrArg (fun L => L v) heqder
  rw [hcomp, hτder] at hv
  exact hv

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_GENERIC_MFDERIV\n"

-- Insert these two private opaque Prop helpers immediately before the existing
-- scoped options and kphi_f4_coordinate_vector_shift. No new imports or options.
#n6cc_no_info in
private theorem kphi_f4_psi_translation_eventually_cp134c
    (K : Representative) (z0 : Circle) (pi pj : Complement K)
    (y : NativeWL1R3)
    (hi : y + (kphiNativeChartCenter K z0 pj -
      kphiNativeChartCenter K z0 pi) ∈ kphiNativeCenteredPatch K z0 pi)
    (hj : y ∈ kphiNativeCenteredPatch K z0 pj) :
    ((kphiNativePsi K z0 pi) ∘ fun x : NativeWL1R3 =>
      x + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi)) =ᶠ[𝓝 y]
      kphiNativePsi K z0 pj := by
  have hτ : Continuous (fun x : NativeWL1R3 =>
      x + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi)) :=
    continuous_id.add continuous_const
  have hni : ∀ᶠ x in 𝓝 y,
      x + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi) ∈
          kphiNativeCenteredPatch K z0 pi :=
    hτ.continuousAt ((kphiNativeCenteredPatch_isOpen K z0 pi).mem_nhds hi)
  have hnj : ∀ᶠ x in 𝓝 y,
      x ∈ kphiNativeCenteredPatch K z0 pj :=
    (kphiNativeCenteredPatch_isOpen K z0 pj).mem_nhds hj
  filter_upwards [hni, hnj] with x hix hjx
  exact kphi_f4_psi_shift K z0 pi pj x hix hjx

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_PSI_GERM\n"

#n6cc_no_info in
private theorem kphi_f4_psi_mdifferentiableAt_of_patch_cp134c
    (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : NativeWL1R3)
    (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
    MDifferentiableAt 𝓘(ℝ, NativeWL1R3) (𝓡 3)
      (kphiNativePsi K z0 p0) x := by
  have hxΩ : x ∈ kphiNativeCenteredDomain K z0 p0 :=
    @kphiNativeCenteredPatch_subset_domain K z0 p0 x hx
  have hC : ContMDiffAt 𝓘(ℝ, NativeWL1R3) (𝓡 3) ∞
      (kphiNativePsi K z0 p0) x :=
    kphiNativePsi_contMDiffAt K z0 p0 x hxΩ
  exact hC.mdifferentiableAt (by simp)

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_PSI_MDIFF\n"

-- Preserve the two pre-existing scoped options at their original theorem.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem kphi_f4_coordinate_vector_shift
    (K : Representative) (z0 : Circle) (pi pj : Complement K)
    (y : NativeWL1R3) (k : Fin 3)
    (hi : y + (kphiNativeChartCenter K z0 pj -
      kphiNativeChartCenter K z0 pi) ∈ kphiNativeCenteredPatch K z0 pi)
    (hj : y ∈ kphiNativeCenteredPatch K z0 pj) :
    @Eq NativeWL1R3
      (kphiNativeCoordinateVector K z0 pi k
        (y + (kphiNativeChartCenter K z0 pj -
          kphiNativeChartCenter K z0 pi)))
      (kphiNativeCoordinateVector K z0 pj k y) := by
  have hLeft := congrFun
    (congrFun (congrFun (congrFun
      (congrFun native_input_Data_kphiNativeCoordinateVector_whole_rfl K) z0) pi) k)
    (y + (kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi))
  have hRight := congrFun
    (congrFun (congrFun (congrFun
      (congrFun native_input_Data_kphiNativeCoordinateVector_whole_rfl K) z0) pj) k) y
  refine @Eq.trans NativeWL1R3 _ _ _ hLeft ?_
  refine @Eq.trans NativeWL1R3 _ _ _ ?_ (@Eq.symm NativeWL1R3 _ _ hRight)
  apply kphi_f4_mfderiv_translation_apply_cp134c
  · exact kphi_f4_psi_translation_eventually_cp134c K z0 pi pj y hi hj
  · exact kphi_f4_psi_mdifferentiableAt_of_patch_cp134c K z0 pi
      (y + (kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi)) hi

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_VECTOR_SHIFT\n"

#n6cc_no_info in
private theorem kphi_f4_overlap_neighborhood_generic
    {E X Y : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
    (ψ : E → X) (x0 : E) (p0 : X)
    (U : Set X) (hU : IsOpen U) (hp0 : p0 ∈ U)
    (δ : E) (ri rj : ℝ)
    (hψcont : ContinuousAt ψ x0) (hψ0 : ψ x0 = p0)
    (hj0 : x0 ∈ Metric.ball (0 : E) rj)
    (hi0 : x0 + δ ∈ Metric.ball (0 : E) ri)
    (T : X → Y) (hT : ∀ᶠ p in 𝓝 p0, T p = T p0) :
    ∃ s : ℝ, 0 < s ∧
      ∀ y ∈ Metric.ball x0 s,
        ψ y ∈ U ∧
        y ∈ Metric.ball (0 : E) rj ∧
        y + δ ∈ Metric.ball (0 : E) ri ∧
        T (ψ y) = T p0 := by
  have hψt : Tendsto ψ (𝓝 x0) (𝓝 p0) := by
    simpa only [ContinuousAt, hψ0] using hψcont
  have hmem : ∀ᶠ p in 𝓝 p0, p ∈ U :=
    hU.mem_nhds hp0
  have hpre : ∀ᶠ y in 𝓝 x0, ψ y ∈ U ∧ T (ψ y) = T p0 :=
    hψt (Filter.Eventually.and hmem hT)
  have hjnear : ∀ᶠ y in 𝓝 x0, y ∈ Metric.ball (0 : E) rj :=
    Metric.isOpen_ball.mem_nhds hj0
  have hinear : ∀ᶠ y in 𝓝 x0, y + δ ∈ Metric.ball (0 : E) ri :=
    (continuous_id.add continuous_const).continuousAt
      (Metric.isOpen_ball.mem_nhds hi0)
  have hall : ∀ᶠ y in 𝓝 x0,
      ψ y ∈ U ∧ y ∈ Metric.ball (0 : E) rj ∧
      y + δ ∈ Metric.ball (0 : E) ri ∧ T (ψ y) = T p0 := by
    filter_upwards [hpre, hjnear, hinear] with y hp hyj hyi
    exact ⟨hp.1, hyj, hyi, hp.2⟩
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨s, hs, hball⟩

#n6cc_no_info in
private theorem kphi_f4_small_overlap_ball
    (K : Representative) (z0 : Circle) {κ : Type*}
    (D : SimplyConnectedOpenCover (Complement K) κ)
    (center : κ → Complement K) (r : κ → ℝ)
    (hpatch : ∀ i, Metric.closedBall (0 : NativeWL1R3) (r i) ⊆
      kphiNativeCenteredPatch K z0 (center i))
    (hD : ∀ i, D.baseSet i ⊆
      (kphiNativeCenteredCoordinates K z0 (center i)) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (r i))
    {b : Complement K}
    (P0 : (x : Complement K) → Path.Homotopic.Quotient b x)
    (rho : FundamentalGroup (Complement K) b →* SU2)
    (i j : κ) (pstar : Complement K)
    (hpstar : pstar ∈ D.baseSet i ∩ D.baseSet j) :
    letI : LocallyPathConnectedSpace (Complement K) :=
      complement_locallyPathConnected K
    let Z := adjointBundleCore D P0 rho
    let y0 := kphiNativeCenteredCoordinates K z0 (center j) pstar
    let δ := kphiNativeChartCenter K z0 (center j) -
      kphiNativeChartCenter K z0 (center i)
    let T := Z.coordChange i j pstar
    ∃ s : ℝ, 0 < s ∧
      ∀ y ∈ Metric.ball y0 s,
        kphiNativePsi K z0 (center j) y ∈ D.baseSet i ∩ D.baseSet j ∧
        y ∈ Metric.ball (0 : NativeWL1R3) (r j) ∧
        y + δ ∈ Metric.ball (0 : NativeWL1R3) (r i) ∧
        Z.coordChange i j (kphiNativePsi K z0 (center j) y) = T := by
  letI : LocallyPathConnectedSpace (Complement K) :=
    complement_locallyPathConnected K
  have hj0 :
      kphiNativeCenteredCoordinates K z0 (center j) pstar ∈
        Metric.ball (0 : NativeWL1R3) (r j) :=
    hD j hpstar.2
  have hi0 :
      kphiNativeCenteredCoordinates K z0 (center j) pstar +
          (kphiNativeChartCenter K z0 (center j) -
            kphiNativeChartCenter K z0 (center i)) ∈
        Metric.ball (0 : NativeWL1R3) (r i) := by
    rw [← kphi_f4_centered_coordinates_shift K z0 (center i) (center j) pstar]
    exact hD i hpstar.1
  have hjpatch :
      kphiNativeCenteredCoordinates K z0 (center j) pstar ∈
        kphiNativeCenteredPatch K z0 (center j) :=
    hpatch j (Metric.ball_subset_closedBall hj0)
  have hψ0 :
      kphiNativePsi K z0 (center j)
        (kphiNativeCenteredCoordinates K z0 (center j) pstar) = pstar :=
    kphiNativePsi_centeredCoordinates K z0 (center j) pstar
  have hψcont :
      ContinuousAt (kphiNativePsi K z0 (center j))
        (kphiNativeCenteredCoordinates K z0 (center j) pstar) :=
    (kphiNativePsi_contMDiffAt K z0 (center j) _
      ((kphiNativeCenteredPatch_subset_domain K z0 (center j))
        hjpatch)).continuousAt
  exact kphi_f4_overlap_neighborhood_generic
    (kphiNativePsi K z0 (center j))
    (kphiNativeCenteredCoordinates K z0 (center j) pstar) pstar
    (D.baseSet i ∩ D.baseSet j)
    ((D.isOpen_baseSet i).inter (D.isOpen_baseSet j)) hpstar
    (kphiNativeChartCenter K z0 (center j) -
      kphiNativeChartCenter K z0 (center i)) (r i) (r j)
    hψcont hψ0 hj0 hi0
    ((adjointBundleCore D P0 rho).coordChange i j)
    (adjointTransition_eventually_eq D P0 rho i j hpstar)


#n6cc_no_info in
private theorem kphi_f4_two_gauge_values_core
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E ≃L[ℝ] F)
    (Ui Uj Gi Gj Bi Bj : E ≃ₗᵢ[ℝ] E)
    (T : F →L[ℝ] F) (ai aj v : E)
    (hai : ai = Gi.symm v)
    (haj : aj = Gj.symm v)
    (hcancel_i : ∀ w : E, Bi (Gi.symm w) = Ui.symm w)
    (hcancel_j : ∀ w : E, Bj (Gj.symm w) = Uj.symm w)
    (hrelative : ∀ w : E,
      J.symm (T (J w)) = Uj.symm (Ui w)) :
    Bj aj = J.symm (T (J (Bi ai))) := by
  rw [hai, haj, hcancel_i, hcancel_j]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (hrelative (Ui.symm v)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem kphi_f4_native_coefficient_value_core
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (N : NativeField K)
    (k : Fin 3) (x : NativeWL1R3)
    (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
    kphiNativeCoefficients K z0 A hA hreg hflat b p0 N k x =
      (cp134WeakGauge
        (complementTransportedFrame K A hA
          (kphiNativeBoundaryRegularity K A hreg) hflat b
          (kphiNativePatchIndex K p0)
          (kphiNativePsi K z0 p0 x))).symm
        ((N (kphiNativePsi K z0 p0 x)).2
          (kphiNativeCoordinateVector K z0 p0 k x)) := by
  classical
  have hGauge :
      kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (kphiNativePsi K z0 p0 x) =
        (complementTransportedFrame K A hA
          (kphiNativeBoundaryRegularity K A hreg) hflat b
          (kphiNativePatchIndex K p0)
          (kphiNativePsi K z0 p0 x) : Matrix2) := rfl
  simpa only [kphiNativeCoefficients, dif_pos hx, hGauge, cp134WeakGauge]

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_NATIVE_COEFFICIENT_VALUE\n"

#n6cc_no_info in
/-- Pure point/vector/value transport. This is an opaque same-source theorem;
its proof never sees a manifold, native field, SU2 construction, or gauge body. -/
private theorem kphi_f4_gauge_coefficient_transport_core
    {X W V G : Type*}
    (U : G → V → V) (frame : X → G) (F₁ F₂ : X → W → V)
    (x y : X) (u v : W)
    (hxy : x = y) (hField : F₁ y v = F₂ y v) (huv : u = v) :
    U (frame x) (F₁ x u) = U (frame y) (F₂ y v) := by
  cases hxy
  cases huv
  exact congrArg (U (frame x)) hField

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_GAUGE_COEFFICIENT_TRANSPORT\n"

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem kphi_f4_chosen_coefficients_pointwise_core
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b pi pj : Complement K)
    (Ri Rj Bi Bj : SU2)
    (N₁ N₂ : NativeField K)
    (Tstar : su2 →L[ℝ] su2)
    (y : NativeWL1R3) (k : Fin 3)
    (hi :
      y + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi) ∈
          kphiNativeCenteredPatch K z0 pi)
    (hj : y ∈ kphiNativeCenteredPatch K z0 pj)
    (hN :
      N₁ (kphiNativePsi K z0 pj y) =
        N₂ (kphiNativePsi K z0 pj y))
    (hiG :
      complementTransportedFrame K A hA
        (kphiNativeBoundaryRegularity K A hreg) hflat b
        (kphiNativePatchIndex K pi) (kphiNativePsi K z0 pj y) =
          Ri * Bi)
    (hjG :
      complementTransportedFrame K A hA
        (kphiNativeBoundaryRegularity K A hreg) hflat b
        (kphiNativePatchIndex K pj) (kphiNativePsi K z0 pj y) =
          Rj * Bj)
    (hT :
      Tstar = (adjointLinear (Rj⁻¹ * Ri)).toContinuousLinearMap) :
    let δ :=
      kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi
    let L := toActual.symm.toContinuousLinearMap.comp
      (Tstar.comp toActual.toContinuousLinearMap)
    cp134WeakGauge Bj
      (kphiNativeCoefficients K z0 A hA hreg hflat b pj N₂ k y) =
      L (cp134WeakGauge Bi
        (kphiNativeCoefficients K z0 A hA hreg hflat b pi N₁ k
          (y + δ))) := by
  classical
  dsimp only
  let p := kphiNativePsi K z0 pj y
  let δ :=
    kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi
  let v : NativeWL1HSU2 :=
    (N₂ p).2 (kphiNativeCoordinateVector K z0 pj k y)
  let Gi : SU2 :=
    complementTransportedFrame K A hA
      (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K pi) p
  let Gj : SU2 :=
    complementTransportedFrame K A hA
      (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K pj) p
  have hψ := kphi_f4_psi_shift K z0 pi pj y hi hj
  have hE := kphi_f4_coordinate_vector_shift K z0 pi pj y k hi hj
  have hFieldValue :
      (N₁ p).2 (kphiNativeCoordinateVector K z0 pj k y) =
        (N₂ p).2 (kphiNativeCoordinateVector K z0 pj k y) :=
    congrArg (fun z : ExtendedFiber K p =>
      z.2 (kphiNativeCoordinateVector K z0 pj k y)) hN
  have htransport :
      (cp134WeakGauge
        (complementTransportedFrame K A hA
          (kphiNativeBoundaryRegularity K A hreg) hflat b
          (kphiNativePatchIndex K pi) (kphiNativePsi K z0 pi (y + δ)))).symm
        ((N₁ (kphiNativePsi K z0 pi (y + δ))).2
          (kphiNativeCoordinateVector K z0 pi k (y + δ))) =
        (cp134WeakGauge Gi).symm v :=
    kphi_f4_gauge_coefficient_transport_core
      (X := Complement K) (W := NativeWL1R3)
      (V := NativeWL1HSU2) (G := SU2)
      (fun g w => (cp134WeakGauge g).symm w)
      (fun p : Complement K =>
        complementTransportedFrame K A hA
          (kphiNativeBoundaryRegularity K A hreg) hflat b
          (kphiNativePatchIndex K pi) p)
      (fun (p : Complement K) (w : NativeWL1R3) => (N₁ p).2 w)
      (fun (p : Complement K) (w : NativeWL1R3) => (N₂ p).2 w)
      (kphiNativePsi K z0 pi (y + δ)) p
      (kphiNativeCoordinateVector K z0 pi k (y + δ))
      (kphiNativeCoordinateVector K z0 pj k y)
      hψ hFieldValue hE
  have hai :
      kphiNativeCoefficients K z0 A hA hreg hflat b pi N₁ k (y + δ) =
        (cp134WeakGauge Gi).symm v :=
    (kphi_f4_native_coefficient_value_core
      K z0 A hA hreg hflat b pi N₁ k (y + δ) hi).trans htransport
  have haj :
      kphiNativeCoefficients K z0 A hA hreg hflat b pj N₂ k y =
        (cp134WeakGauge Gj).symm v :=
    kphi_f4_native_coefficient_value_core
      K z0 A hA hreg hflat b pj N₂ k y hj
  have hcancel_i : ∀ w : NativeWL1HSU2,
      cp134WeakGauge Bi ((cp134WeakGauge Gi).symm w) =
        (cp134WeakGauge Ri).symm w :=
    cp134WeakGauge_cancel_apply Ri Bi Gi hiG
  have hcancel_j : ∀ w : NativeWL1HSU2,
      cp134WeakGauge Bj ((cp134WeakGauge Gj).symm w) =
        (cp134WeakGauge Rj).symm w :=
    cp134WeakGauge_cancel_apply Rj Bj Gj hjG
  have hrelative : ∀ w : NativeWL1HSU2,
      toActual.symm (Tstar (toActual w)) =
        (cp134WeakGauge Rj).symm (cp134WeakGauge Ri w) := by
    intro w
    rw [hT]
    exact cp134WeakGauge_relative Ri Rj w
  change cp134WeakGauge Bj
      (kphiNativeCoefficients K z0 A hA hreg hflat b pj N₂ k y) =
    toActual.symm (Tstar (toActual (cp134WeakGauge Bi
      (kphiNativeCoefficients K z0 A hA hreg hflat b pi N₁ k (y + δ)))))
  exact kphi_f4_two_gauge_values_core toActual
    (cp134WeakGauge Ri) (cp134WeakGauge Rj)
    (cp134WeakGauge Gi) (cp134WeakGauge Gj)
    (cp134WeakGauge Bi) (cp134WeakGauge Bj) Tstar
    (kphiNativeCoefficients K z0 A hA hreg hflat b pi N₁ k (y + δ))
    (kphiNativeCoefficients K z0 A hA hreg hflat b pj N₂ k y)
    v hai haj hcancel_i hcancel_j hrelative

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_COEFFICIENT_POINTWISE\n"

#n6cc_no_info in
private theorem kphi_f4_chosen_coefficients_ae
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b pi pj : Complement K) (ri rj : ℝ)
    (hipatch : Metric.closedBall (0 : NativeWL1R3) ri ⊆
      kphiNativeCenteredPatch K z0 pi)
    (hjpatch : Metric.closedBall (0 : NativeWL1R3) rj ⊆
      kphiNativeCenteredPatch K z0 pj)
    (Di Dj : Set (Complement K)) (Ri Rj : Complement K → SU2)
    (Bi Bj : SU2)
    (hiG : ∀ p ∈ Di, complementTransportedFrame K A hA
      (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K pi) p = Ri p * Bi)
    (hjG : ∀ p ∈ Dj, complementTransportedFrame K A hA
      (kphiNativeBoundaryRegularity K A hreg) hflat b
      (kphiNativePatchIndex K pj) p = Rj p * Bj)
    (N₁ N₂ : NativeField K)
    (hN : ∀ᵐ p ∂patchedConeMeasure K nu, N₁ p = N₂ p)
    (T : Complement K → su2 →L[ℝ] su2)
    (hT : ∀ p ∈ Di ∩ Dj,
      T p = (adjointLinear ((Rj p)⁻¹ * Ri p)).toContinuousLinearMap)
    (Tstar : su2 →L[ℝ] su2) (y0 : NativeWL1R3) (s : ℝ)
    (hball : ∀ y ∈ Metric.ball y0 s,
      kphiNativePsi K z0 pj y ∈ Di ∩ Dj ∧
      y ∈ Metric.ball (0 : NativeWL1R3) rj ∧
      y + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi) ∈ Metric.ball (0 : NativeWL1R3) ri ∧
      T (kphiNativePsi K z0 pj y) = Tstar) :
    let δ := kphiNativeChartCenter K z0 pj - kphiNativeChartCenter K z0 pi
    let L := toActual.symm.toContinuousLinearMap.comp
      (Tstar.comp toActual.toContinuousLinearMap)
    ∀ k : Fin 3,
      (fun y => cp134WeakGauge Bj
        (kphiNativeCoefficients K z0 A hA hreg hflat b pj N₂ k y))
      =ᵐ[volume.restrict (Metric.ball y0 s)]
      (fun y => L (cp134WeakGauge Bi
        (kphiNativeCoefficients K z0 A hA hreg hflat b pi N₁ k (y + δ)))) := by
  classical
  dsimp only
  have hBpatch : Metric.ball y0 s ⊆ kphiNativeCenteredPatch K z0 pj :=
    fun y hy => hjpatch (Metric.ball_subset_closedBall (hball y hy).2.1)
  have hpull :
      ∀ᵐ y ∂volume.restrict (Metric.ball y0 s),
        N₁ (kphiNativePsi K z0 pj y) = N₂ (kphiNativePsi K z0 pj y) :=
    (kphi_f4_native_ae_on_centered_set_iff K hnu z0 pj
      (Metric.ball y0 s) Metric.isOpen_ball.measurableSet hBpatch
      (fun p => N₁ p = N₂ p)).mp (ae_restrict_of_ae hN)
  intro k
  filter_upwards [hpull, ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with y hyN hy
  obtain ⟨hyp, hyj, hyi, hTstar⟩ := hball y hy
  let p := kphiNativePsi K z0 pj y
  have hyip :
      y + (kphiNativeChartCenter K z0 pj -
        kphiNativeChartCenter K z0 pi) ∈ kphiNativeCenteredPatch K z0 pi :=
    hipatch (Metric.ball_subset_closedBall hyi)
  have hyjp : y ∈ kphiNativeCenteredPatch K z0 pj :=
    hjpatch (Metric.ball_subset_closedBall hyj)
  have hTpoint :
      Tstar = (adjointLinear ((Rj p)⁻¹ * Ri p)).toContinuousLinearMap :=
    hTstar.symm.trans (hT p hyp)
  exact kphi_f4_chosen_coefficients_pointwise_core
    K z0 A hA hreg hflat b pi pj
    (Ri p) (Rj p) Bi Bj N₁ N₂ Tstar y k
    hyip hyjp hyN (hiG p hyp.1) (hjG p hyp.2) hTpoint


#n6cc_no_info in
private theorem kphi_actual_weak_overlap_constant :
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : kphiNativeCanonicalRegularity K A)
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K) (u : H K nu),
  let hAr := kphiNativeBoundaryRegularity K A hreg
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  let U : SU2 → NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2 :=
    fun g => kphiNativeGaugeAction (g : Matrix2)
  let e : Fin 3 → NativeWL1R3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  let μ : ℝ → Measure NativeWL1R3 :=
    fun t => volume.restrict (Metric.ball (0 : NativeWL1R3) t)
  let WeakP := fun (t : ℝ) (a : Fin 3 → NativeWL1R3 → NativeWL1HSU2)
      (Q : NativeWL1R3 → NativeWL1HSU2) =>
    AEStronglyMeasurable Q (μ t) ∧
    Integrable (fun x => ‖Q x‖ ^ 2) (μ t) ∧
    _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean t Q = 0 ∧
    ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) t →
      (∫ x, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂μ t) =
        -(∫ x, inner ℝ (a k x) v * φ x ∂μ t)
  ∀ {κ : Type*} (D : SimplyConnectedOpenCover (Complement K) κ)
    (center : κ → Complement K) (r : κ → ℝ)
    (N : κ → NativeField K) (hN : ∀ i, NativeMemL2 K nu z0 (N i))
    (Q : κ → NativeWL1R3 → NativeWL1HSU2),
    (∀ i, 0 < r i) →
    (∀ i, Metric.closedBall (0 : NativeWL1R3) (r i) ⊆
      kphiNativeCenteredPatch K z0 (center i)) →
    (∀ i, D.baseSet i ⊆
      (kphiNativeCenteredCoordinates K z0 (center i)) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (r i)) →
    (∀ i, toH K nu z0 (N i) (hN i) =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u) →
    (∀ (i : κ) (k : Fin 3),
      AEStronglyMeasurable
        (kphiNativeCoefficients K z0 A hA hreg hflat b (center i) (N i) k) (μ (r i)) ∧
      Integrable (fun x =>
        ‖kphiNativeCoefficients K z0 A hA hreg hflat b (center i) (N i) k x‖ ^ 2)
        (μ (r i))) →
    (∀ i, WeakP (r i)
      (kphiNativeCoefficients K z0 A hA hreg hflat b (center i) (N i)) (Q i)) →
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let Cpar := complementParallelCover K A hA hAr hflat
    let Upar := complementParallelFrame K A hA hAr hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    let Z := adjointBundleCore D P0 rho
    ∃ B : κ → SU2,
      (∀ (i : κ) (p : Complement K), p ∈ D.baseSet i →
        complementTransportedFrame K A hA hAr hflat b
          (kphiNativePatchIndex K (center i)) p = R i p * B i) ∧
      let P : κ → NativeWL1R3 → NativeWL1HSU2 :=
        fun i x => U (B i) (Q i x)
      let q : κ → Complement K → su2 :=
        fun i p => J (P i (kphiNativeCenteredCoordinates K z0 (center i) p))
      ∀ (i j : κ) (pstar : Complement K),
        pstar ∈ D.baseSet i ∩ D.baseSet j →
        let y0 := kphiNativeCenteredCoordinates K z0 (center j) pstar
        let δ := kphiNativeChartCenter K z0 (center j) -
          kphiNativeChartCenter K z0 (center i)
        let T := Z.coordChange i j pstar
        let L := J.symm.toContinuousLinearMap.comp
          (T.comp J.toContinuousLinearMap)
        let w : NativeWL1R3 → NativeWL1HSU2 :=
          fun y => P j y - L (P i (y + δ))
        ∃ s : ℝ, 0 < s ∧
          (∀ y ∈ Metric.ball y0 s,
            kphiNativePsi K z0 (center j) y ∈ D.baseSet i ∩ D.baseSet j ∧
            y ∈ Metric.ball (0 : NativeWL1R3) (r j) ∧
            y + δ ∈ Metric.ball (0 : NativeWL1R3) (r i) ∧
            Z.coordChange i j (kphiNativePsi K z0 (center j) y) = T) ∧
          let μs := volume.restrict (Metric.ball y0 s)
          AEStronglyMeasurable w μs ∧
          Integrable (fun y => ‖w y‖ ^ 2) μs ∧
          (∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
            ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
            tsupport φ ⊆ Metric.ball y0 s →
            (∫ y, inner ℝ (w y) v * fderiv ℝ φ y (e k) ∂μs) = 0) ∧
          ∃ c : NativeWL1HSU2,
            w =ᵐ[μs] (fun _ => c) ∧
            (fun p => q j p - Z.coordChange i j p (q i p))
              =ᵐ[(patchedConeMeasure K nu).restrict
                ((kphiNativeCenteredCoordinates K z0 (center j)) ⁻¹' Metric.ball y0 s)]
              (fun _ => J c)
:= by

  classical
  intro K nu hnu z0 A hA hreg hflat b u
  dsimp only
  intro κ D center r N hN Q hr hpatch hD hrep hAL2 hQ
  letI : LocallyPathConnectedSpace (Complement K) :=
    complement_locallyPathConnected K
  let hAr := kphiNativeBoundaryRegularity K A hreg
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let Z := adjointBundleCore D P0 rho
  let e : Fin 3 → NativeWL1R3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  have hsub : ∀ i, D.baseSet i ⊆
      (complementSimplyConnectedOpenCover K).baseSet
        (kphiNativePatchIndex K (center i)) := by
    intro i p hp
    have hy : kphiNativeCenteredCoordinates K z0 (center i) p ∈
        kphiNativeCenteredPatch K z0 (center i) :=
      hpatch i (Metric.ball_subset_closedBall (hD i hp))
    have ff := kphi_fixed_native_coordinate_facts K z0 (center i)
    have hm := (ff.2.2.2 _ hy).2
    simpa only [ff.2.2.1 p, kphiNativePatchIndex] using hm
  have hBexists := native_to_chosen_frame_constant_on_patch
    K A hA hAr hflat b D (fun i => kphiNativePatchIndex K (center i)) hsub
  dsimp only at hBexists
  choose B hB using hBexists
  refine ⟨B, hB, ?_⟩
  intro i j pstar hpstar
  let P : κ → NativeWL1R3 → NativeWL1HSU2 :=
    fun i x => cp134WeakGauge (B i) (Q i x)
  let q : κ → Complement K → su2 :=
    fun i p => toActual (P i (kphiNativeCenteredCoordinates K z0 (center i) p))
  let y0 := kphiNativeCenteredCoordinates K z0 (center j) pstar
  let δ := kphiNativeChartCenter K z0 (center j) -
    kphiNativeChartCenter K z0 (center i)
  let T := Z.coordChange i j pstar
  let L := toActual.symm.toContinuousLinearMap.comp
    (T.comp toActual.toContinuousLinearMap)
  let w : NativeWL1R3 → NativeWL1HSU2 :=
    fun y => P j y - L (P i (y + δ))
  obtain ⟨s, hs, hball⟩ := kphi_f4_small_overlap_ball
    K z0 D center r hpatch hD P0 rho i j pstar hpstar
  have hnative : ∀ᵐ p ∂patchedConeMeasure K nu, N i p = N j p :=
    (toH_eq_iff K hnu.ne' z0 (N i) (N j) (hN i) (hN j)).mp
      ((hrep i).trans (hrep j).symm)
  have htall := chosen_frame_transition_exact K A hA hAr hflat b D
  dsimp only at htall
  have hTij : ∀ p ∈ D.baseSet i ∩ D.baseSet j,
      Z.coordChange i j p =
        (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap := by
    intro p hp
    exact (htall i j p).2.1
  have hcoef := kphi_f4_chosen_coefficients_ae
    K hnu z0 A hA hreg hflat b (center i) (center j) (r i) (r j)
    (hpatch i) (hpatch j) (D.baseSet i) (D.baseSet j) (R i) (R j)
    (B i) (B j) (hB i) (hB j) (N i) (N j) hnative
    (Z.coordChange i j) hTij T y0 s hball
  dsimp only at hcoef
  let ai : Fin 3 → NativeWL1R3 → NativeWL1HSU2 := fun k x =>
    cp134WeakGauge (B i)
      (kphiNativeCoefficients K z0 A hA hreg hflat b (center i) (N i) k x)
  let aj : Fin 3 → NativeWL1R3 → NativeWL1HSU2 := fun k x =>
    cp134WeakGauge (B j)
      (kphiNativeCoefficients K z0 A hA hreg hflat b (center j) (N j) k x)
  let Ci := (cp134WeakGauge (B i)).toContinuousLinearEquiv.toContinuousLinearMap
  let Cj := (cp134WeakGauge (B j)).toContinuousLinearEquiv.toContinuousLinearMap
  have hPi : AEStronglyMeasurable (P i)
      (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) :=
    (cp134WeakGauge (B i)).continuous.comp_aestronglyMeasurable (hQ i).1
  have hPj : AEStronglyMeasurable (P j)
      (volume.restrict (Metric.ball (0 : NativeWL1R3) (r j))) :=
    (cp134WeakGauge (B j)).continuous.comp_aestronglyMeasurable (hQ j).1
  have hPi2 : Integrable (fun x => ‖P i x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) := by
    simpa only [P, LinearIsometryEquiv.norm_map] using (hQ i).2.1
  have hPj2 : Integrable (fun x => ‖P j x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : NativeWL1R3) (r j))) := by
    simpa only [P, LinearIsometryEquiv.norm_map] using (hQ j).2.1
  have hwi : ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) (r i) →
      (∫ x in Metric.ball (0 : NativeWL1R3) (r i),
        inner ℝ (P i x) v * fderiv ℝ φ x (e k)) =
      -(∫ x in Metric.ball (0 : NativeWL1R3) (r i),
        inner ℝ (ai k x) v * φ x) := by
    intro k φ v hφ hc ht
    have hh := kphi_f4_weak_transport_translate_clm (r i) (r i)
      (0 : NativeWL1R3) (0 : NativeWL1R3) (Q i)
      (kphiNativeCoefficients K z0 A hA hreg hflat b (center i) (N i) k)
      (e k) Ci (by intro x hx; simpa only [add_zero] using hx)
      ((hQ i).2.2.2 k) φ v hφ hc ht
    have hCiQ (x : NativeWL1R3) :
        Ci (Q i x) = P i x := by
      rfl
    have hCia (x : NativeWL1R3) :
        Ci (kphiNativeCoefficients K z0 A hA hreg hflat b
          (center i) (N i) k x) = ai k x := by
      rfl
    simp only [add_zero, hCiQ, hCia] at hh
    exact hh
  have hwj : ∀ (k : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) (r j) →
      (∫ x in Metric.ball (0 : NativeWL1R3) (r j),
        inner ℝ (P j x) v * fderiv ℝ φ x (e k)) =
      -(∫ x in Metric.ball (0 : NativeWL1R3) (r j),
        inner ℝ (aj k x) v * φ x) := by
    intro k φ v hφ hc ht
    have hh := kphi_f4_weak_transport_translate_clm (r j) (r j)
      (0 : NativeWL1R3) (0 : NativeWL1R3) (Q j)
      (kphiNativeCoefficients K z0 A hA hreg hflat b (center j) (N j) k)
      (e k) Cj (by intro x hx; simpa only [add_zero] using hx)
      ((hQ j).2.2.2 k) φ v hφ hc ht
    have hCjQ (x : NativeWL1R3) :
        Cj (Q j x) = P j x := by
      rfl
    have hCja (x : NativeWL1R3) :
        Cj (kphiNativeCoefficients K z0 A hA hreg hflat b
          (center j) (N j) k x) = aj k x := by
      rfl
    simp only [add_zero, hCjQ, hCja] at hh
    exact hh
  have hder : ∀ k : Fin 3,
      aj k =ᵐ[volume.restrict (Metric.ball y0 s)]
        (fun y => L (ai k (y + δ))) := hcoef
  have hw := kphi_f4_weak_overlap_difference (r i) (r j) s δ y0
    (P i) (P j) ai aj e L hPi hPi2 hPj hPj2
    (fun y hy => (hball y hy).2.2.1)
    (fun y hy => (hball y hy).2.1) hwi hwj hder
  obtain ⟨c, hc⟩ :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity.weak_gradient_zero_ae_constant_on_ball
      y0 s w hs hw.1 hw.2.1 hw.2.2
  refine ⟨s, hs, hball, hw.1, hw.2.1, hw.2.2, c, hc, ?_⟩
  have hBpatch : Metric.ball y0 s ⊆ kphiNativeCenteredPatch K z0 (center j) :=
    fun y hy => hpatch j (Metric.ball_subset_closedBall (hball y hy).2.1)
  apply kphi_f4_native_intrinsic_ae_constant K hnu z0 (center j)
    (Metric.ball y0 s) Metric.isOpen_ball.measurableSet hBpatch
    (fun p => q j p - Z.coordChange i j p (q i p)) c
  filter_upwards [hc, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hyc hy
  have hsmall := hball y hy
  have fj := kphi_fixed_native_coordinate_facts K z0 (center j)
  have hχj := (fj.2.2.2 y (hBpatch hy)).1
  have hχi :
      kphiNativeCenteredCoordinates K z0 (center i)
          (kphiNativePsi K z0 (center j) y) = y + δ := by
    rw [kphi_f4_centered_coordinates_shift K z0 (center i) (center j), hχj]
  change toActual (P j (kphiNativeCenteredCoordinates K z0 (center j)
      (kphiNativePsi K z0 (center j) y))) -
    Z.coordChange i j (kphiNativePsi K z0 (center j) y)
      (toActual (P i (kphiNativeCenteredCoordinates K z0 (center i)
        (kphiNativePsi K z0 (center j) y)))) = toActual c
  rw [hχj, hχi, hsmall.2.2.2]
  have hJL (v : NativeWL1HSU2) :
      toActual (L v) = T (toActual v) := by
    exact toActual.apply_symm_apply _
  calc
    toActual (P j y) - T (toActual (P i (y + δ))) =
        toActual (P j y - L (P i (y + δ))) := by rw [map_sub, hJL]
    _ = toActual c := congrArg toActual hyc


#n6cc_no_info in
private theorem kphi_actual_native_isOpenPosMeasure
(K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
(b : Complement K) :
Measure.IsOpenPosMeasure (patchedConeMeasure K nu) := by
  classical
  let μ : Measure (Complement K) := patchedConeMeasure K nu
  let χ : Complement K → NR3 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 b
  let Ψ : NR3 → Complement K :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 b
  let Ω : Set NR3 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 b
  obtain ⟨hχcontinuous, hΨcontinuous, hleft, hright⟩ :=
    kphi_fixed_native_coordinate_facts K z0 b
  have hχinj : Function.Injective χ := by
    intro x y h
    calc
      x = Ψ (χ x) := (hleft x).symm
      _ = Ψ (χ y) := congrArg Ψ h
      _ = y := hleft y
  have hχopen : IsOpenMap χ :=
    kphiNativeCenteredCoordinates_isOpenMap K z0 b
  have hχemb : MeasurableEmbedding χ :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hχcontinuous hχinj hχopen).measurableEmbedding
  have hχΩ (q : Complement K) : χ q ∈ Ω := by
    change
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
        ((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
          (complementCoordinates K z0 q) -
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 b) +
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 b) ∈
        complementCoordinateOpen K z0
    simpa only [sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply] using
      complementCoordinates_mem K z0 q
  obtain ⟨C, hC, hmapRaw⟩ :=
    cp127_patchedMeasure_map_centered_nativeDensity
      K nu z0 b
  let w : NR3 → ℝ≥0∞ := fun x =>
    (C : ℝ≥0∞) * ENNReal.ofReal (nativeConeCoordinateDensity K nu z0 (Ψ x))
  have hmap : Measure.map χ μ =
      ((volume : Measure NR3).withDensity w).restrict Ω := hmapRaw
  have hΨmeas : Measurable Ψ :=
    kphiNativePsi_measurable K z0 b
  have hwmeas : Measurable w :=
    measurable_const.mul
      (((nativeConeCoordinateDensity_contMDiff K hnu.ne' z0).continuous.measurable.comp
        hΨmeas).ennreal_ofReal)
  have hwpos (x : NR3) : 0 < w x := by
    have hCE : (0 : ℝ≥0∞) < (C : ℝ≥0∞) := by exact_mod_cast hC
    exact ENNReal.mul_pos_iff.mpr
      ⟨hCE, ENNReal.ofReal_pos.mpr
        (nativeConeCoordinateDensity_pos K hnu.ne' z0 (Ψ x))⟩
  have hAC : (volume : Measure NR3) ≪ (volume : Measure NR3).withDensity w :=
    withDensity_absolutelyContinuous' hwmeas.aemeasurable
      (Filter.Eventually.of_forall fun x => (hwpos x).ne')
  refine ⟨?_⟩
  intro U hU hUne hUzero
  have hχUopen : IsOpen (χ '' U) := hχopen U hU
  have hχUne : (χ '' U).Nonempty := hUne.image χ
  have hχUΩ : χ '' U ⊆ Ω := by
    rintro x ⟨q, hq, rfl⟩
    exact hχΩ q
  have hweightedNull :
      (((volume : Measure NR3).withDensity w).restrict Ω) (χ '' U) = 0 := by
    calc
      (((volume : Measure NR3).withDensity w).restrict Ω) (χ '' U) =
          (Measure.map χ μ) (χ '' U) := by rw [hmap]
      _ = μ U := by
        rw [hχemb.map_apply, hχinj.preimage_image]
      _ = 0 := hUzero
  have hvolRestrictNull :
      ((volume : Measure NR3).restrict Ω) (χ '' U) = 0 :=
    (hAC.restrict Ω) hweightedNull
  have hvolNull : (volume : Measure NR3) (χ '' U) = 0 := by
    simpa only [Measure.restrict_apply hχUopen.measurableSet,
      Set.inter_eq_left.mpr hχUΩ] using hvolRestrictNull
  exact (hχUopen.measure_ne_zero (volume : Measure NR3) hχUne) hvolNull

#n6cc_no_info in
private theorem kphi_unique_weakPrimitive_difference_constant
(r : ℝ) (hr : 0 < r)
(a₁ a₂ : Fin 3 → NR3 → NHSU2) (Q₁ Q₂ : NR3 → NHSU2)
(hQ₁ : cp133_ActualWeakPrimitive r a₁ Q₁)
(hQ₂ : cp133_ActualWeakPrimitive r a₂ Q₂)
(ha : ∀ i : Fin 3, a₁ i =ᵐ[volume.restrict (Metric.ball (0 : NR3) r)] a₂ i) :
∃ w : NHSU2, (fun x => Q₁ x - Q₂ x) =ᵐ[volume.restrict (Metric.ball (0 : NR3) r)] (fun _ => w) := by
  classical
  let μ : Measure NR3 := volume.restrict (Metric.ball (0 : NR3) r)
  rcases hQ₁ with ⟨hSM₁, hI₁, hD₁⟩
  rcases hQ₂ with ⟨hSM₂, hI₂, hD₂⟩
  have hM₁ : MemLp Q₁ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hSM₁).2 hI₁
  have hM₂ : MemLp Q₂ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hSM₂).2 hI₂
  have hSMδ : AEStronglyMeasurable (fun x => Q₁ x - Q₂ x) μ := hSM₁.sub hSM₂
  have hMδ : MemLp (fun x => Q₁ x - Q₂ x) 2 μ := hM₁.sub hM₂
  have hIδ : Integrable (fun x => ‖Q₁ x - Q₂ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hSMδ).1 hMδ
  apply _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity.weak_gradient_zero_ae_constant_on_ball
    (0 : NR3) r (fun x => Q₁ x - Q₂ x) hr hSMδ hIδ
  intro i φ v hφ hcompact hsupp
  let e : Fin 3 → NR3 := fun j =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) j
  have hInt₁ : Integrable (fun x =>
      inner ℝ (Q₁ x) v * fderiv ℝ φ x (e i)) μ :=
    (kphi_native_test_products_integrable
      r hr (fun _ : Fin 3 => Q₁) (fun _ => ⟨hSM₁, hI₁⟩)
      i i φ v hφ hcompact hsupp).1
  have hInt₂ : Integrable (fun x =>
      inner ℝ (Q₂ x) v * fderiv ℝ φ x (e i)) μ :=
    (kphi_native_test_products_integrable
      r hr (fun _ : Fin 3 => Q₂) (fun _ => ⟨hSM₂, hI₂⟩)
      i i φ v hφ hcompact hsupp).1
  have hAeq :
      (∫ x, inner ℝ (a₁ i x) v * φ x ∂μ) =
      (∫ x, inner ℝ (a₂ i x) v * φ x ∂μ) := by
    apply integral_congr_ae
    exact (ha i).mono fun x hx => by
      change inner ℝ (a₁ i x) v * φ x = inner ℝ (a₂ i x) v * φ x
      exact congrArg (fun y : NHSU2 => inner ℝ y v * φ x) hx
  calc
    (∫ x, inner ℝ (Q₁ x - Q₂ x) v * fderiv ℝ φ x (e i) ∂μ) =
        (∫ x, inner ℝ (Q₁ x) v * fderiv ℝ φ x (e i) ∂μ) -
        (∫ x, inner ℝ (Q₂ x) v * fderiv ℝ φ x (e i) ∂μ) := by
      simpa only [inner_sub_left, sub_mul] using integral_sub hInt₁ hInt₂
    _ = 0 := by
      rw [hD₁ i φ v hφ hcompact hsupp, hD₂ i φ v hφ hcompact hsupp, hAeq]
      ring

#n6cc_no_info in
private theorem kphi_actual_class_any_unique
(K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(hGeometry : cp133_ActualFixedGeometry K z0 Rgeom S D)
(hFrames : cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe) :
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
    boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
∀ (u : T.ker)
  (c d : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
  cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c →
  cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) d →
  c = d := by
  classical
  dsimp only
  intro u c d hc hd
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let μ : Measure (Complement K) := patchedConeMeasure K nu
  letI : Measure.IsOpenPosMeasure μ :=
    kphi_actual_native_isOpenPosMeasure K hnu z0 b
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J : NHSU2 ≃L[ℝ] su2 :=
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  let G : S → NHSU2 ≃ₗᵢ[ℝ] NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      (Bframe i : Matrix2)
  let χ : S → Complement K → NR3 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
      K z0 i.val
  let Ψ : S → NR3 → Complement K := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi
      K z0 i.val
  let r : S → ℝ := fun i => Rgeom i.val / 2
  have hSmall (i : S) :
      0 < r i ∧ r i < Rgeom i.val ∧
        D.baseSet i = χ i ⁻¹' Metric.ball (0 : NR3) (r i) := by
    have hi := hGeometry.2.2.1 i
    exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
  have hPatch (i : S) :
      Metric.ball (0 : NR3) (r i) ⊆
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch
          K z0 i.val := by
    intro x hx
    apply (hGeometry.2.1 i.val).2
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hx).le.trans (hSmall i).2.1.le)
  rcases hc with ⟨N₁, hN₁, hW₁, Q₁, hQ₁, hNorm₁, qhat₁, hAE₁, hshift₁, hcE⟩
  rcases hd with ⟨N₂, hN₂, hW₂, Q₂, hQ₂, hNorm₂, qhat₂, hAE₂, hshift₂, hdE⟩
  have hSameToH :
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 N₁ hN₁ =
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 N₂ hN₂ :=
    hW₁.1.trans hW₂.1.symm
  have hNative : ∀ᵐ p ∂patchedConeMeasure K nu, N₁ p = N₂ p :=
    (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH_eq_iff
      K hnu.ne' z0 N₁ N₂ hN₁ hN₂).mp hSameToH
  let a₁ : S → Fin 3 → NR3 → NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
      K z0 A hA hreg hflat b i.val N₁
  let a₂ : S → Fin 3 → NR3 → NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
      K z0 A hA hreg hflat b i.val N₂
  have hCoeff (i : S) : ∀ j : Fin 3,
      a₁ i j =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))] a₂ i j :=
    kphi_f4_native_coefficients_congr_ae K hnu z0 A hA hreg hflat b i.val
      (Metric.ball (0 : NR3) (r i)) Metric.isOpen_ball.measurableSet
      (hPatch i) N₁ N₂ hNative
  have hConst : ∀ i : S, ∃ w : NHSU2,
      (fun x => Q₁ i x - Q₂ i x)
        =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))] (fun _ => w) := by
    intro i
    exact kphi_unique_weakPrimitive_difference_constant (r i) (hSmall i).1
      (a₁ i) (a₂ i) (Q₁ i) (Q₂ i) (hQ₁ i) (hQ₂ i) (hCoeff i)
  choose w hw using hConst
  let k : S → Complement K → su2 := fun i _ => J (G i (w i))
  have hPatchAE (i : S) :
      (fun p => qhat₁ i p - qhat₂ i p)
        =ᵐ[μ.restrict (D.baseSet i)] (fun p => k i p) := by
    let F : Complement K → su2 := fun p =>
      J (G i (Q₁ i (χ i p) - Q₂ i (χ i p)))
    have hFPsi :
        (fun x => F (Ψ i x))
          =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))]
        (fun _ => J (G i (w i))) := by
      filter_upwards [hw i, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
      have hχΨ :=
        ((kphi_fixed_native_coordinate_facts K z0 i.val).2.2.2 x
          (hPatch i hxB)).1
      change J (G i (Q₁ i (χ i (Ψ i x)) - Q₂ i (χ i (Ψ i x)))) =
        J (G i (w i))
      have hχΨtyped : χ i (Ψ i x) = x := by
        simpa only [χ, Ψ] using hχΨ
      simpa only [hχΨtyped] using
        congrArg (fun y : NHSU2 => J (G i y)) hx
    have hFraw :=
      kphi_f4_native_intrinsic_ae_constant K hnu z0 i.val
        (Metric.ball (0 : NR3) (r i)) Metric.isOpen_ball.measurableSet
        (hPatch i) F (G i (w i)) hFPsi
    have hF :
        F =ᵐ[μ.restrict (D.baseSet i)] (fun _ => J (G i (w i))) := by
      change F =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun _ => _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
          (G i (w i)))
      rw [(hSmall i).2.2]
      exact hFraw
    filter_upwards [hAE₁ i, hAE₂ i, hF] with p hp₁ hp₂ hpF
    rw [hp₁, hp₂]
    change J (G i (Q₁ i (χ i p))) - J (G i (Q₂ i (χ i p))) = k i p
    simpa only [F, k, map_sub] using hpF
  have hk : ∀ i, IsLocallyConstant
      (fun p : ↥(D.baseSet i) => k i p.val) := by
    intro i
    change IsLocallyConstant (fun _ : ↥(D.baseSet i) => J (G i (w i)))
    exact IsLocallyConstant.const (J (G i (w i)))
  have hdiff : ∀ i j x, x ∈ D.baseSet i ∩ D.baseSet j →
      primitiveShift Z qhat₁ i j x - primitiveShift Z qhat₂ i j x =
        k j x - Z.coordChange i j x (k i x) := by
    intro i j x hx
    let U : Set (Complement K) := D.baseSet i ∩ D.baseSet j
    let f : Complement K → su2 := fun p =>
      primitiveShift Z qhat₁ i j p - primitiveShift Z qhat₂ i j p
    let g : Complement K → su2 := fun p =>
      k j p - Z.coordChange i j p (k i p)
    have hLCf : IsLocallyConstant (fun p : U => f p.val) :=
      ((hshift₁ i j).prodMk (hshift₂ i j)).comp
        (fun z : su2 × su2 => z.1 - z.2)
    have hLCg : IsLocallyConstant (fun p : U => g p.val) := by
      change IsLocallyConstant (fun p : U =>
        J (G j (w j)) - Z.coordChange i j p.val (J (G i (w i))))
      exact (adjointBundleCore_locallyConstant D P0 rho i j).comp
        (fun L : su2 →L[ℝ] su2 => J (G j (w j)) - L (J (G i (w i))))
    have hAEfg : f =ᵐ[μ.restrict U] g := by
      have hi :
          (fun p => qhat₁ i p - qhat₂ i p)
            =ᵐ[μ.restrict U] (fun p => k i p) :=
        ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.1) (hPatchAE i)
      have hj :
          (fun p => qhat₁ j p - qhat₂ j p)
            =ᵐ[μ.restrict U] (fun p => k j p) :=
        ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.2) (hPatchAE j)
      filter_upwards [hi, hj] with p hip hjp
      change
        (qhat₁ j p - Z.coordChange i j p (qhat₁ i p)) -
          (qhat₂ j p - Z.coordChange i j p (qhat₂ i p)) =
        k j p - Z.coordChange i j p (k i p)
      rw [← hip, ← hjp, map_sub]
      abel
    have hcf : ContinuousOn f U :=
      continuousOn_iff_continuous_domRestrict.mpr hLCf.continuous
    have hcg : ContinuousOn g U :=
      continuousOn_iff_continuous_domRestrict.mpr hLCg.continuous
    exact (Measure.eqOn_open_of_ae_eq hAEfg
      ((D.isOpen_baseSet i).inter (D.isOpen_baseSet j)) hcf hcg) hx
  have hClass :=
    kphi_primitiveMonodromyH1_eq_of_localConstants D P0 rho
      qhat₁ qhat₂ hshift₁ hshift₂ k hk hdiff
  apply complementOriginalDeRhamToGroupH1_injective K A hA hAr hflat b P0
  exact hcE.trans (hClass.trans hdE.symm)

#n6cc_no_info in
private theorem kphi_total_lc_rep_of_locally_ae_const
    {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace E] [T2Space E] [Zero E]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (O : Set X) (hO : IsOpen O) (f : X → E)
    (hlocal : ∀ x : X, x ∈ O → ∃ (V : Set X) (a : E),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ f =ᵐ[μ.restrict V] (fun _ => a)) :
    ∃ g : X → E,
      IsLocallyConstant (fun x : ↥O => g x.val) ∧ f =ᵐ[μ.restrict O] g := by
  classical
  choose V a hVo hVm hVs hAE using (fun x : ↥O => hlocal x.val x.property)
  have hconst (x y : ↥O) (hy : y.val ∈ V x) : a y = a x := by
    have hxAE : f =ᵐ[μ.restrict (V x ∩ V y)] (fun _ => a x) :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hAE x)
    have hyAE : f =ᵐ[μ.restrict (V x ∩ V y)] (fun _ => a y) :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hAE y)
    have heq := Measure.eqOn_open_of_ae_eq (μ := μ) (hxAE.symm.trans hyAE)
      ((hVo x).inter (hVo y)) continuous_const.continuousOn continuous_const.continuousOn
    exact (heq ⟨hy, hVm y⟩).symm
  let g : X → E := fun x => if hx : x ∈ O then a ⟨x, hx⟩ else 0
  have hLC : IsLocallyConstant (fun x : ↥O => g x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have hn : {y : ↥O | y.val ∈ V x} ∈ 𝓝 x :=
      ((hVo x).preimage continuous_subtype_val).mem_nhds (hVm x)
    filter_upwards [hn] with y hy
    simpa only [g, dif_pos y.property, dif_pos x.property] using hconst x y hy
  have hAEV (x : ↥O) : f =ᵐ[μ.restrict (V x)] g := by
    filter_upwards [hAE x, ae_restrict_mem (hVo x).measurableSet] with y hy hyV
    have hyO : y ∈ O := hVs x hyV
    have hc : a (⟨y, hyO⟩ : ↥O) = a x := hconst x ⟨y, hyO⟩ hyV
    calc
      f y = a x := hy
      _ = a (⟨y, hyO⟩ : ↥O) := hc.symm
      _ = g y := by simp only [g, dif_pos hyO]
  obtain ⟨T, hTcount, hTunion⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  letI : Countable T := hTcount.to_subtype
  have hAll : (⋃ x : ↥O, V x) = O := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
      exact hVs x hx
    · intro hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hVm ⟨y, hy⟩⟩
  have hSubtypeUnion : (⋃ x : T, V x.val) = ⋃ x ∈ T, V x := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.property, hx⟩
    · rintro ⟨x, hxT, hx⟩
      exact ⟨⟨x, hxT⟩, hx⟩
  have hCover : (⋃ x : T, V x.val) = O :=
    hSubtypeUnion.trans (hTunion.trans hAll)
  have hUnionAE : f =ᵐ[μ.restrict (⋃ x : T, V x.val)] g :=
    (ae_eq_restrict_iUnion_iff (fun x : T => V x.val) f g).2 (fun x => hAEV x.val)
  exact ⟨g, hLC, by simpa only [hCover] using hUnionAE⟩

#n6cc_no_info in
/-- The genuine destination-first repair follows from local AE constants and full support. -/
private theorem kphi_total_affine_repair_from_localAE
    {X ι E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (Z : VectorBundleCore ℝ X E ι) (q : ι → X → E)
    (hTcomp : ∀ (i j k : ι) (x : X) (v : E),
      Z.coordChange j k x (Z.coordChange i j x v) = Z.coordChange i k x v)
    (hTloc : ∀ (i j : ι) (x : X), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hlocal : ∀ (i j : ι) (x : X), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∃ (V : Set X) (c : E), IsOpen V ∧ x ∈ V ∧
        V ⊆ Z.baseSet i ∩ Z.baseSet j ∧
        (fun y => q j y - Z.coordChange i j y (q i y)) =ᵐ[μ.restrict V] (fun _ => c)) :
    ∃ qhat : ι → X → E,
      (∀ i, qhat i =ᵐ[μ.restrict (Z.baseSet i)] q i) ∧
      ∀ i j, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
        qhat j x.val - Z.coordChange i j x.val (qhat i x.val)) := by
  classical
  let O : ι → ι → Set X := fun i j => Z.baseSet i ∩ Z.baseSet j
  let raw : ι → ι → X → E := fun i j x => q j x - Z.coordChange i j x (q i x)
  have hO (i j : ι) : IsOpen (O i j) := (Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)
  have hExists (i j : ι) : ∃ c : X → E,
      IsLocallyConstant (fun x : ↥(O i j) => c x.val) ∧ raw i j =ᵐ[μ.restrict (O i j)] c :=
    kphi_total_lc_rep_of_locally_ae_const μ (O i j) (hO i j) (raw i j) (hlocal i j)
  choose c hcLC hcAE using hExists
  have hrestrictLC {U V : Set X} (hVU : V ⊆ U) (f : X → E)
      (hf : IsLocallyConstant (fun x : ↥U => f x.val)) :
      IsLocallyConstant (fun x : ↥V => f x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have hi : Continuous (fun y : ↥V => (⟨y.val, hVU y.property⟩ : ↥U)) :=
      continuous_subtype_val.subtype_mk _
    exact Filter.Tendsto.eventually (hi.tendsto x)
      (hf.eventually_eq (⟨x.val, hVU x.property⟩ : ↥U))
  have hRawTriple (i j k : ι) (x : X) :
      raw i k x = raw j k x + Z.coordChange j k x (raw i j x) := by
    dsimp only [raw]
    rw [map_sub, hTcomp]
    abel
  have hTriple (i j k : ι) (x : X)
      (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) (hk : x ∈ Z.baseSet k) :
      c i k x = c j k x + Z.coordChange j k x (c i j x) := by
    let V : Set X := (Z.baseSet i ∩ Z.baseSet j) ∩ Z.baseSet k
    have hV : IsOpen V := ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).inter (Z.isOpen_baseSet k)
    have hVik : V ⊆ O i k := fun _ h => ⟨h.1.1, h.2⟩
    have hVjk : V ⊆ O j k := fun _ h => ⟨h.1.2, h.2⟩
    have hVij : V ⊆ O i j := fun _ h => h.1
    have hAEik := ae_restrict_of_ae_restrict_of_subset hVik (hcAE i k)
    have hAEjk := ae_restrict_of_ae_restrict_of_subset hVjk (hcAE j k)
    have hAEij := ae_restrict_of_ae_restrict_of_subset hVij (hcAE i j)
    have hEqAE : (fun y => c i k y) =ᵐ[μ.restrict V]
        (fun y => c j k y + Z.coordChange j k y (c i j y)) := by
      filter_upwards [hAEik, hAEjk, hAEij] with y hyik hyjk hyij
      calc
        c i k y = raw i k y := hyik.symm
        _ = raw j k y + Z.coordChange j k y (raw i j y) := hRawTriple i j k y
        _ = c j k y + Z.coordChange j k y (c i j y) := by rw [hyjk, hyij]
    have hLCik : IsLocallyConstant (fun y : ↥V => c i k y.val) :=
      hrestrictLC hVik (c i k) (hcLC i k)
    have hLCjk : IsLocallyConstant (fun y : ↥V => c j k y.val) :=
      hrestrictLC hVjk (c j k) (hcLC j k)
    have hLCij : IsLocallyConstant (fun y : ↥V => c i j y.val) :=
      hrestrictLC hVij (c i j) (hcLC i j)
    have hLCRhs : IsLocallyConstant (fun y : ↥V =>
        c j k y.val + Z.coordChange j k y.val (c i j y.val)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro y
      have hT : ∀ᶠ z : ↥V in 𝓝 y,
          Z.coordChange j k z.val = Z.coordChange j k y.val :=
        Filter.Tendsto.eventually (continuous_subtype_val.tendsto y)
          (hTloc j k y.val ⟨y.property.1.2, y.property.2⟩)
      filter_upwards [hLCjk.eventually_eq y, hLCij.eventually_eq y, hT] with z h1 h2 h3
      change c j k z.val + Z.coordChange j k z.val (c i j z.val) =
        c j k y.val + Z.coordChange j k y.val (c i j y.val)
      rw [h1, h2, h3]
    exact Measure.eqOn_open_of_ae_eq (μ := μ) hEqAE hV
      (continuousOn_iff_continuous_domRestrict.mpr hLCik.continuous)
      (continuousOn_iff_continuous_domRestrict.mpr hLCRhs.continuous) ⟨⟨hi, hj⟩, hk⟩
  let Ld : ι → ι → X → E →ₗ[ℝ] E := fun i j x => (Z.coordChange j i x).toLinearMap
  let cd : ι → ι → X → E := fun i j x => c j i x
  have hLd : ∀ i j k x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → x ∈ Z.baseSet k →
      (Ld i j x).comp (Ld j k x) = Ld i k x := by
    intro i j k x _ _ _
    ext v
    exact hTcomp k j i x v
  have hcd : ∀ i j k x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → x ∈ Z.baseSet k →
      cd i k x = Ld i j x (cd j k x) + cd i j x := by
    intro i j k x hi hj hk
    change c k i x = Z.coordChange j i x (c k j x) + c j i x
    exact (hTriple k j i x hk hj hi).trans (add_comm _ _)
  have hDestAE : ∀ i j, ∀ᵐ x ∂μ, x ∈ Z.baseSet i → x ∈ Z.baseSet j →
      q i x = Ld i j x (q j x) + cd i j x := by
    intro i j
    have h := (ae_restrict_iff' (hO j i).measurableSet).1 (hcAE j i)
    filter_upwards [h] with x hx
    intro hi hj
    have hd : q i x - Z.coordChange j i x (q j x) = c j i x := hx ⟨hj, hi⟩
    change q i x = Z.coordChange j i x (q j x) + c j i x
    calc
      q i x = (q i x - Z.coordChange j i x (q j x)) + Z.coordChange j i x (q j x) :=
        (sub_add_cancel _ _).symm
      _ = c j i x + Z.coordChange j i x (q j x) := by rw [hd]
      _ = _ := add_comm _ _
  let qhat := kphi_patchRepresentative Z.indexAt Ld cd q
  have hqhatAE (i : ι) : qhat i =ᵐ[μ.restrict (Z.baseSet i)] q i :=
    (ae_restrict_iff' (Z.isOpen_baseSet i).measurableSet).2
      (kphi_patchRepresentative_ae μ Z.baseSet Z.indexAt Z.mem_baseSet_at Ld cd q hDestAE i)
  have hShiftEq (i j : ι) (x : X) (hx : x ∈ O i j) :
      qhat j x - Z.coordChange i j x (qhat i x) = c i j x := by
    have h := kphi_patchRepresentative_compatible Z.baseSet Z.indexAt Z.mem_baseSet_at
      Ld cd hLd hcd q j i x hx.2 hx.1
    change qhat j x = Z.coordChange i j x (qhat i x) + c i j x at h
    rw [h]
    abel
  refine ⟨qhat, hqhatAE, ?_⟩
  intro i j
  have heq : (fun x : ↥(O i j) => qhat j x.val - Z.coordChange i j x.val (qhat i x.val)) =
      (fun x : ↥(O i j) => c i j x.val) :=
    funext (fun x => hShiftEq i j x.val x.property)
  change IsLocallyConstant (fun x : ↥(O i j) =>
    qhat j x.val - Z.coordChange i j x.val (qhat i x.val))
  rw [heq]
  exact hcLC i j

#n6cc_no_info in
private theorem kphi_actual_class_normalized_total
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : cp133_ActualFixedGeometry K z0 Rgeom S D)
    (hframes : cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      K hnu z0 A hA hreg
    ∀ u : T.ker,
      ∃ c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
          (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  letI : SecondCountableTopology (Complement K) :=
    (complementCoordinateDiffeomorph K z0).toHomeomorph.isEmbedding.secondCountableTopology
  letI : Countable S := hgeometry.1.to_subtype
  let μ : Measure (Complement K) := patchedConeMeasure K nu
  letI : Measure.IsOpenPosMeasure μ := kphi_actual_native_isOpenPosMeasure K hnu z0 b
  let T := minimalHessian K hnu z0 A hA hreg
  let r : S → ℝ := fun i => Rgeom i.val / 2
  let χ : S → Complement K → NativeWL1R3 := fun i => kphiNativeCenteredCoordinates K z0 i.val
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  let U : SU2 → NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2 :=
    fun g => kphiNativeGaugeAction (g : Matrix2)
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates) Cpar A Upar hUpar hPDEpar D P0
  let Z := adjointBundleCore D P0 rho
  change ∀ u : T.ker, ∃ c : ComplementOriginalNativeDeRhamH1 K A hA hAr,
    cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
      (u : H K nu) c
  have hRgeom : ∀ p : Complement K, 0 < Rgeom p ∧
      Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆ kphiNativeCenteredPatch K z0 p :=
    hgeometry.2.1
  have hShape (i : S) : 0 < r i ∧ r i < Rgeom i.val ∧
      D.baseSet i = χ i ⁻¹' Metric.ball (0 : NativeWL1R3) (r i) ∧ i.val ∈ D.baseSet i := by
    have hi := hgeometry.2.2.1 i
    dsimp only at hi
    rcases hi with ⟨hr0, hrR, hD, hcenter, _, _, _, _, _, _, _, _⟩
    exact ⟨hr0, hrR, hD, hcenter⟩
  intro u
  have hu : ((u : H K nu), 0) ∈ T.graph :=
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.partial_kernel_iff_zero_graph T (u : H K nu)).1 u.property
  obtain ⟨Nq, hNq, hRep, hScalar, hCoeff⟩ :=
    kphi_fixed_geometry_common_q K hnu z0 A hA hreg hflat b Rgeom hRgeom S (u : H K nu) hu
  let a : S → Fin 3 → NativeWL1R3 → NativeWL1HSU2 :=
    fun i => kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq
  have hNW : cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq (u : H K nu) :=
    ⟨hRep, hScalar, hCoeff⟩
  have hQexists (i : S) : ∃ Q : NativeWL1R3 → NativeWL1HSU2,
      cp133_ActualWeakPrimitive (r i) (a i) Q ∧
      _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean (r i) Q = 0 := by
    obtain ⟨Q, hm, hL2, hmean, hgrad⟩ :=
      local_weak_primitive
        (Rgeom i.val) (r i) (a i) (hShape i).1 (hShape i).2.1
        (hCoeff i).1 (hCoeff i).2
    exact ⟨Q, ⟨hm, hL2, hgrad⟩, hmean⟩
  choose Q hQweak hQmean using hQexists
  have hClosed (i : S) : Metric.closedBall (0 : NativeWL1R3) (r i) ⊆
      kphiNativeCenteredPatch K z0 i.val :=
    (Metric.closedBall_subset_closedBall (hShape i).2.1.le).trans (hRgeom i.val).2
  have hDsub (i : S) : D.baseSet i ⊆ χ i ⁻¹' Metric.ball (0 : NativeWL1R3) (r i) :=
    (hShape i).2.2.1.le
  have hRepAll : ∀ i : S, toH K nu z0 Nq hNq =
      (u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu (u : H K nu) := fun _ => hRep
  have hCoeffSmall (i : S) (k : Fin 3) :
      AEStronglyMeasurable (a i k) (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) ∧
      Integrable (fun x => ‖a i k x‖ ^ 2) (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) := by
    have hm : volume.restrict (Metric.ball (0 : NativeWL1R3) (r i)) ≤
        volume.restrict (Metric.ball (0 : NativeWL1R3) (Rgeom i.val)) :=
      Measure.restrict_mono_set volume (Metric.ball_subset_ball (hShape i).2.1.le)
    exact ⟨((hCoeff i).1 k).1.mono_measure hm, ((hCoeff i).1 k).2.mono_measure hm⟩
  obtain ⟨Bprime, hGprime, hLocal⟩ :=
    kphi_actual_weak_overlap_constant K hnu z0 A hA hreg hflat b (u : H K nu)
      D (fun i : S => i.val) r (fun _ : S => Nq) (fun _ : S => hNq) Q
      (fun i => (hShape i).1) hClosed hDsub hRepAll hCoeffSmall
      (fun i => ⟨(hQweak i).1, (hQweak i).2.1, hQmean i, (hQweak i).2.2⟩)
  have hGfixed : ∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
      complementTransportedFrame K A hA hAr hflat b (kphiNativePatchIndex K i.val) p =
        R i p * Bframe i := hframes.2.1
  have hB : Bprime = Bframe := by
    funext i
    exact mul_left_cancel
      ((hGprime i i.val (hShape i).2.2.2).symm.trans
        (hGfixed i i.val (hShape i).2.2.2))
  subst Bprime
  let P : S → NativeWL1R3 → NativeWL1HSU2 := fun i x => U (Bframe i) (Q i x)
  let q : S → Complement K → su2 := fun i p => J (P i (χ i p))
  have hLocalAE (i j : S) (p : Complement K) (hp : p ∈ Z.baseSet i ∩ Z.baseSet j) :
      ∃ (V : Set (Complement K)) (c : su2), IsOpen V ∧ p ∈ V ∧
        V ⊆ Z.baseSet i ∩ Z.baseSet j ∧
        (fun y => q j y - Z.coordChange i j y (q i y)) =ᵐ[μ.restrict V] (fun _ => c) := by
    have h := hLocal i j p hp
    dsimp only at h
    rcases h with ⟨s, hs, hdom, _, _, _, c, _, hNative⟩
    let V : Set (Complement K) := χ j ⁻¹' Metric.ball (χ j p) s
    have hχ : Continuous (χ j) :=
      (kphi_fixed_native_coordinate_facts K z0 j.val).1
    have hVopen : IsOpen V := by
      change IsOpen (χ j ⁻¹' Metric.ball (χ j p) s)
      exact (Metric.isOpen_ball : IsOpen (Metric.ball (χ j p) s)).preimage hχ
    have hpV : p ∈ V := by
      change χ j p ∈ Metric.ball (χ j p) s
      exact Metric.mem_ball_self (x := χ j p) hs
    have hVsub : V ⊆ Z.baseSet i ∩ Z.baseSet j := by
      intro x hx
      have hmem := (hdom (χ j x) hx).1
      rw [(kphi_fixed_native_coordinate_facts K z0 j.val).2.2.1 x] at hmem
      exact hmem
    refine ⟨V, J c, hVopen, hpV, hVsub, ?_⟩
    exact hNative
  have hTcomp (i j k : S) (p : Complement K) (v : su2) :
      Z.coordChange j k p (Z.coordChange i j p v) = Z.coordChange i k p v :=
    adjointTransition_comp D P0 rho i j k p v
  have hTloc (i j : S) (p : Complement K) (hp : p ∈ Z.baseSet i ∩ Z.baseSet j) :
      ∀ᶠ y in 𝓝 p, Z.coordChange i j y = Z.coordChange i j p :=
    adjointTransition_eventually_eq D P0 rho i j hp
  obtain ⟨qhat, hqhatAE, hLC⟩ :=
    kphi_total_affine_repair_from_localAE μ Z q hTcomp hTloc hLocalAE
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhat i j x.val) := by
    intro i j
    change IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
      qhat j x.val - Z.coordChange i j x.val (qhat i x.val))
    exact hLC i j
  let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  let χclass := groupCohomology.H1π (adjointRep rho)
    (primitiveMonodromyCocycle D P0 rho qhat hshift)
  let c : ComplementOriginalNativeDeRhamH1 K A hA hAr := E.symm χclass
  refine ⟨c, ?_⟩
  change ∃ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
    cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq (u : H K nu) ∧
    ∃ Q : S → NativeWL1R3 → NativeWL1HSU2,
      (∀ i : S, cp133_ActualWeakPrimitive (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
      (true = true → ∀ i : S,
        _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean (Rgeom i.val / 2) (Q i) = 0) ∧
      ∃ qhat : S → Complement K → su2,
        (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
          (fun p => J (U (Bframe i) (Q i (χ i p))))) ∧
        ∃ hshift : ∀ i j : S, IsLocallyConstant
            (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhat i j x.val),
          complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0 c =
            groupCohomology.H1π (adjointRep rho) (primitiveMonodromyCocycle D P0 rho qhat hshift)
  refine ⟨Nq, hNq, hNW, Q, hQweak, (fun _ => hQmean), qhat, hqhatAE, hshift, ?_⟩
  change E (E.symm χclass) = χclass
  exact E.apply_symm_apply χclass


#n6cc_no_info in
private theorem cp134_integral_inner_combination
    (μ : Measure NR3) (Q P : NR3 → NHSU2) (ψ : NR3 → ℝ)
    (v : NHSU2) (r s : ℝ)
    (hQ : Integrable (fun x => inner ℝ (Q x) v * ψ x) μ)
    (hP : Integrable (fun x => inner ℝ (P x) v * ψ x) μ) :
    (∫ x, inner ℝ (r • Q x + s • P x) v * ψ x ∂μ) =
      r * (∫ x, inner ℝ (Q x) v * ψ x ∂μ) +
      s * (∫ x, inner ℝ (P x) v * ψ x ∂μ) := by
  simp_rw [inner_add_left, real_inner_smul_left, add_mul, mul_assoc]
  rw [integral_add (hQ.const_mul r) (hP.const_mul s),
    integral_const_mul, integral_const_mul]

#n6cc_no_info in
private theorem cp134_weak_primitive_combination
    (ρ : ℝ) (hρ : 0 < ρ) (r s : ℝ)
    (a b : Fin 3 → NR3 → NHSU2) (Q P : NR3 → NHSU2)
    (hQ : cp133_ActualWeakPrimitive ρ a Q)
    (hP : cp133_ActualWeakPrimitive ρ b P)
    (ha : ∀ k : Fin 3, MemLp (a k) 2
      (volume.restrict (Metric.ball (0 : NR3) ρ)))
    (hb : ∀ k : Fin 3, MemLp (b k) 2
      (volume.restrict (Metric.ball (0 : NR3) ρ))) :
    cp133_ActualWeakPrimitive ρ
      (fun k x => r • a k x + s • b k x)
      (fun x => r • Q x + s • P x) := by
  let μ : Measure NR3 := volume.restrict (Metric.ball (0 : NR3) ρ)
  let e : Fin 3 → NR3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  rcases hQ with ⟨hQm, hQsq, hQweak⟩
  rcases hP with ⟨hPm, hPsq, hPweak⟩
  have hQ2 : MemLp Q 2 μ := (memLp_two_iff_integrable_sq_norm hQm).2 hQsq
  have hP2 : MemLp P 2 μ := (memLp_two_iff_integrable_sq_norm hPm).2 hPsq
  have hQP2 : MemLp (fun x => r • Q x + s • P x) 2 μ :=
    (hQ2.const_smul r).add (hP2.const_smul s)
  refine ⟨hQP2.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hQP2.aestronglyMeasurable).1 hQP2, ?_⟩
  intro k φ v hφ hcompact hsupport
  have hQD := (kphi_native_test_products_integrable
    ρ hρ (fun _ : Fin 3 => Q) (fun _ => ⟨hQm, hQsq⟩)
    k k φ v hφ hcompact hsupport).1
  have hPD := (kphi_native_test_products_integrable
    ρ hρ (fun _ : Fin 3 => P) (fun _ => ⟨hPm, hPsq⟩)
    k k φ v hφ hcompact hsupport).1
  have hφ2 : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport hcompact
  have haφ : Integrable (fun x => inner ℝ (a k x) v * φ x) μ :=
    ((ha k).inner_const v).integrable_mul hφ2
  have hbφ : Integrable (fun x => inner ℝ (b k x) v * φ x) μ :=
    ((hb k).inner_const v).integrable_mul hφ2
  have hQid := hQweak k φ v hφ hcompact hsupport
  have hPid := hPweak k φ v hφ hcompact hsupport
  change (∫ x, inner ℝ (r • Q x + s • P x) v * fderiv ℝ φ x (e k) ∂μ) =
    -(∫ x, inner ℝ (r • a k x + s • b k x) v * φ x ∂μ)
  rw [cp134_integral_inner_combination μ Q P
      (fun x => fderiv ℝ φ x (e k)) v r s hQD hPD,
    cp134_integral_inner_combination μ (a k) (b k) φ v r s haφ hbφ,
    hQid, hPid]
  ring

#n6cc_no_info in
private theorem kphi_actual_class_any_combination :
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
  (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
  (Rgeom : Complement K → ℝ) (S : Set (Complement K))
  (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
  (hgeom : cp133_ActualFixedGeometry K z0 Rgeom S D)
  (hframe : cp133_ActualFixedFrames K A hA hreg hflat b S D B),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (u v : H K nu)
    (c d : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr)
    (r s : ℝ),
    cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D B
      (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c →
    cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D B
      (v : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) d →
    cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D B
      (r • (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) +
        s • (v : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu))
      (r • c + s • d) := by
  classical
  intro K nu hnu z0 A hA hreg hflat b Rgeom S D B hgeom hframe
  dsimp only
  intro u v c d r s hcu hdv
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  rcases hcu with ⟨Nu, hNu, hWu, Qu, hQu, hNormu, qhu, hAEu, hshiftu, hclassu⟩
  rcases hdv with ⟨Nv, hNv, hWv, Qv, hQv, hNormv, qhv, hAEv, hshiftv, hclassv⟩
  rcases hWu with ⟨hRepu, hScalaru, hBallu⟩
  rcases hWv with ⟨hRepv, hScalarv, hBallv⟩
  let Nc : NativeField K := fun p => r • Nu p + s • Nv p
  have hcoords : fieldCoordinates K nu z0 Nc =
      fun p => r • fieldCoordinates K nu z0 Nu p + s • fieldCoordinates K nu z0 Nv p := by
    funext p
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [fieldCoordinates, fiberCoordinates, Nc]
  have hNu2 : MemLp (fieldCoordinates K nu z0 Nu) 2 (patchedConeMeasure K nu) := hNu
  have hNv2 : MemLp (fieldCoordinates K nu z0 Nv) 2 (patchedConeMeasure K nu) := hNv
  have hNc : NativeMemL2 K nu z0 Nc := by
    change MemLp (fieldCoordinates K nu z0 Nc) 2 (patchedConeMeasure K nu)
    rw [hcoords]
    exact (hNu2.const_smul r).add (hNv2.const_smul s)
  have htoH : toH K nu z0 Nc hNc = r • toH K nu z0 Nu hNu + s • toH K nu z0 Nv hNv := by
    apply Lp.ext
    filter_upwards [toH_ae K nu z0 Nc hNc, toH_ae K nu z0 Nu hNu,
      toH_ae K nu z0 Nv hNv,
      Lp.coeFn_add (r • toH K nu z0 Nu hNu) (s • toH K nu z0 Nv hNv),
      Lp.coeFn_smul r (toH K nu z0 Nu hNu),
      Lp.coeFn_smul s (toH K nu z0 Nv hNv)] with p hc hu' hv' hadd hr hs
    simpa only [hc, hadd, Pi.add_apply, hr, hs, Pi.smul_apply, hu', hv'] using
      congrFun hcoords p
  have hRep : toH K nu z0 Nc hNc =
      (r • (u : H K nu) + s • (v : H K nu)) -
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu (r • (u : H K nu) + s • (v : H K nu)) := by
    rw [htoH, hRepu, hRepv]
    simp only [map_add, map_smul, smul_sub]
    abel
  have hScalar : ∀ᵐ p ∂patchedConeMeasure K nu, (Nc p).1 = 0 := by
    filter_upwards [hScalaru, hScalarv] with p hu' hv'
    change r • (Nu p).1 + s • (Nv p).1 = 0
    rw [hu', hv']
    simp
  have hcoeff :
      (fun p : Complement K => kphiNativeCoefficients K z0 A hA hreg hflat b p Nc) =
      fun p k x =>
        r • kphiNativeCoefficients K z0 A hA hreg hflat b p Nu k x +
        s • kphiNativeCoefficients K z0 A hA hreg hflat b p Nv k x := by
    funext p k x
    by_cases hx : x ∈ kphiNativeCenteredPatch K z0 p
    · simp [kphiNativeCoefficients, hx, Nc, map_add, map_smul]
    · simp [kphiNativeCoefficients, hx, Nc]
  have hGlobal : cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b
      Rgeom S Nc hNc (r • (u : H K nu) + s • (v : H K nu)) := by
    refine ⟨hRep, hScalar, ?_⟩
    intro i
    dsimp only
    rw [congrFun hcoeff i.val]
    obtain ⟨hau, hcurlu⟩ := hBallu i
    obtain ⟨hav, hcurlv⟩ := hBallv i
    let au := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nu
    let av := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nv
    let μ : Measure NR3 := volume.restrict (Metric.ball (0 : NR3) (Rgeom i.val))
    let e : Fin 3 → NR3 := fun k => (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
    have hau2 : ∀ k, MemLp (au k) 2 μ := fun k =>
      (memLp_two_iff_integrable_sq_norm (hau k).1).2 (hau k).2
    have hav2 : ∀ k, MemLp (av k) 2 μ := fun k =>
      (memLp_two_iff_integrable_sq_norm (hav k).1).2 (hav k).2
    constructor
    · intro k
      have h2 : MemLp (fun x => r • au k x + s • av k x) 2 μ :=
        ((hau2 k).const_smul r).add ((hav2 k).const_smul s)
      exact ⟨h2.aestronglyMeasurable,
        (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2⟩
    · intro k l φ w hφ hcompact hsupport
      have htu := kphi_native_test_products_integrable
        (Rgeom i.val) (hgeom.2.1 i.val).1 au hau k l φ w hφ hcompact hsupport
      have htv := kphi_native_test_products_integrable
        (Rgeom i.val) (hgeom.2.1 i.val).1 av hav k l φ w hφ hcompact hsupport
      calc
        (∫ x, inner ℝ (r • au l x + s • av l x) w * fderiv ℝ φ x (e k) ∂μ) =
            r * (∫ x, inner ℝ (au l x) w * fderiv ℝ φ x (e k) ∂μ) +
            s * (∫ x, inner ℝ (av l x) w * fderiv ℝ φ x (e k) ∂μ) :=
          cp134_integral_inner_combination μ (au l) (av l)
            (fun x => fderiv ℝ φ x (e k)) w r s htu.1 htv.1
        _ = r * (∫ x, inner ℝ (au k x) w * fderiv ℝ φ x (e l) ∂μ) +
            s * (∫ x, inner ℝ (av k x) w * fderiv ℝ φ x (e l) ∂μ) := by
          rw [hcurlu k l φ w hφ hcompact hsupport, hcurlv k l φ w hφ hcompact hsupport]
        _ = (∫ x, inner ℝ (r • au k x + s • av k x) w * fderiv ℝ φ x (e l) ∂μ) :=
          (cp134_integral_inner_combination μ (au k) (av k)
            (fun x => fderiv ℝ φ x (e l)) w r s htu.2.1 htv.2.1).symm
  let Qc : S → NR3 → NHSU2 := fun i x => r • Qu i x + s • Qv i x
  have hQc : ∀ i : S, cp133_ActualWeakPrimitive (Rgeom i.val / 2)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nc) (Qc i) := by
    intro i
    obtain ⟨hau, _hcurlu⟩ := hBallu i
    obtain ⟨hav, _hcurlv⟩ := hBallv i
    have hRR : Metric.ball (0 : NR3) (Rgeom i.val / 2) ⊆
        Metric.ball (0 : NR3) (Rgeom i.val) :=
      Metric.ball_subset_ball (le_of_lt (half_lt_self (hgeom.2.1 i.val).1))
    have hau2 : ∀ k, MemLp
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nu k) 2
        (volume.restrict (Metric.ball (0 : NR3) (Rgeom i.val / 2))) := by
      intro k
      exact ((memLp_two_iff_integrable_sq_norm (hau k).1).2 (hau k).2).mono_measure
        (Measure.restrict_mono hRR le_rfl)
    have hav2 : ∀ k, MemLp
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nv k) 2
        (volume.restrict (Metric.ball (0 : NR3) (Rgeom i.val / 2))) := by
      intro k
      exact ((memLp_two_iff_integrable_sq_norm (hav k).1).2 (hav k).2).mono_measure
        (Measure.restrict_mono hRR le_rfl)
    rw [congrFun hcoeff i.val]
    exact cp134_weak_primitive_combination (Rgeom i.val / 2)
      (half_pos (hgeom.2.1 i.val).1) r s _ _ (Qu i) (Qv i)
      (hQu i) (hQv i) hau2 hav2
  let qhc : S → Complement K → su2 := fun i p => r • qhu i p + s • qhv i p
  have hAEc : ∀ i : S,
      qhc i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => J (kphiNativeGaugeAction (B i : Matrix2)
          (Qc i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [hAEu i, hAEv i] with p hu' hv'
    change r • qhu i p + s • qhv i p =
      J (kphiNativeGaugeAction (B i : Matrix2)
        (r • Qu i (kphiNativeCenteredCoordinates K z0 i.val p) +
          s • Qv i (kphiNativeCenteredCoordinates K z0 i.val p)))
    rw [hu', hv']
    simp only [J, map_add, map_smul]
  have hshiftc : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhc i j x.val) := by
    intro i j
    have hLC := (hshiftu i j).comp₂ (hshiftv i j) (fun x y => r • x + s • y)
    have hshiftEq :
        (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhc i j x.val) =
        (fun x => r • primitiveShift Z qhu i j x.val + s • primitiveShift Z qhv i j x.val) := by
      funext x
      simp only [primitiveShift, qhc, map_add, map_smul, smul_sub]
      abel
    rw [hshiftEq]
    exact hLC
  refine ⟨Nc, hNc, hGlobal, Qc, hQc, ?_, qhc, hAEc, hshiftc, ?_⟩
  · intro hfalse
    cases hfalse
  · calc
      complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0 (r • c + s • d) =
          r • complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0 c +
          s • complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0 d := by
        simp only [map_add, map_smul]
      _ = r • groupCohomology.H1π (adjointRep rho)
            (primitiveMonodromyCocycle D P0 rho qhu hshiftu) +
          s • groupCohomology.H1π (adjointRep rho)
            (primitiveMonodromyCocycle D P0 rho qhv hshiftv) := by
        rw [hclassu, hclassv]
      _ = groupCohomology.H1π (adjointRep rho)
          (primitiveMonodromyCocycle D P0 rho qhc hshiftc) := by
        symm
        exact primitiveMonodromyH1_combination D P0 rho qhu qhv qhc
          hshiftu hshiftv hshiftc r s (fun i p _hp => rfl)

end AEClassConstructionDraft


/- Insert INSIDE the parent constructor namespace; no new namespace is opened here. -/
/- Generic WeakFamily-level contracts for the same sealed model.
Plain-text source candidate; all proof bodies must be checked in the NEW connected
constructor. The exact local primitive is supplied through the qualified selected-parent wrapper above. Insert after AE_CORE.
-/
section AEGenericFamilyContracts
open _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
open _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open private cp127_actualCoefficients_localL2
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

#n6cc_no_info in
private theorem cc_ae_realizes_of_weakFamily
    (normalize : Bool) (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (u : H K nu) (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hNW : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u)
    (F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)
    (hmean : normalize = true → ∀ i : S,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
        (Rgeom i.val / 2) (F.1 i) = 0) :
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes normalize K nu z0 A hA hreg hflat b Rgeom S D Bframe u (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F) := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  rcases F with ⟨Q, qhat, hQ, hAE, hshift⟩
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes]
  refine ⟨Nq, hNq, hNW, Q, hQ, hmean, qhat, hAE, hshift, ?_⟩
  change E (E.symm (groupCohomology.H1π (adjointRep rho)
    (primitiveMonodromyCocycle D P0 rho qhat hshift))) = _
  exact E.apply_symm_apply _

#n6cc_no_info in
private theorem cc_ae_weakFamily_class_unique
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hGeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hFrames : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (N₁ N₂ : NativeField K) (hN₁ : NativeMemL2 K nu z0 N₁)
    (hN₂ : NativeMemL2 K nu z0 N₂)
    (F₁ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N₁)
    (F₂ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N₂)
    (hSameToH : toH K nu z0 N₁ hN₁ = toH K nu z0 N₂ hN₂) :
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N₁ F₁ = _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N₂ F₂ := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let μ : Measure (Complement K) := patchedConeMeasure K nu
  letI : Measure.IsOpenPosMeasure μ :=
    kphi_actual_native_isOpenPosMeasure K hnu z0 b
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J : NHSU2 ≃L[ℝ] su2 :=
    _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  let G : S → NHSU2 ≃ₗᵢ[ℝ] NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      (Bframe i : Matrix2)
  let χ : S → Complement K → NR3 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
      K z0 i.val
  let Ψ : S → NR3 → Complement K := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi
      K z0 i.val
  let r : S → ℝ := fun i => Rgeom i.val / 2
  have hSmall (i : S) :
      0 < r i ∧ r i < Rgeom i.val ∧
        D.baseSet i = χ i ⁻¹' Metric.ball (0 : NR3) (r i) := by
    have hi := hGeometry.2.2.1 i
    exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
  have hPatch (i : S) :
      Metric.ball (0 : NR3) (r i) ⊆
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch
          K z0 i.val := by
    intro x hx
    apply (hGeometry.2.1 i.val).2
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hx).le.trans (hSmall i).2.1.le)
  rcases F₁ with ⟨Q₁, qhat₁, hQ₁, hAE₁, hshift₁⟩
  rcases F₂ with ⟨Q₂, qhat₂, hQ₂, hAE₂, hshift₂⟩
  have hNative : ∀ᵐ p ∂patchedConeMeasure K nu, N₁ p = N₂ p :=
    (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH_eq_iff
      K hnu.ne' z0 N₁ N₂ hN₁ hN₂).mp hSameToH
  let a₁ : S → Fin 3 → NR3 → NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
      K z0 A hA hreg hflat b i.val N₁
  let a₂ : S → Fin 3 → NR3 → NHSU2 := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
      K z0 A hA hreg hflat b i.val N₂
  have hCoeff (i : S) : ∀ j : Fin 3,
      a₁ i j =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))] a₂ i j :=
    kphi_f4_native_coefficients_congr_ae K hnu z0 A hA hreg hflat b i.val
      (Metric.ball (0 : NR3) (r i)) Metric.isOpen_ball.measurableSet
      (hPatch i) N₁ N₂ hNative
  have hConst : ∀ i : S, ∃ w : NHSU2,
      (fun x => Q₁ i x - Q₂ i x)
        =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))] (fun _ => w) := by
    intro i
    exact kphi_unique_weakPrimitive_difference_constant (r i) (hSmall i).1
      (a₁ i) (a₂ i) (Q₁ i) (Q₂ i) (hQ₁ i) (hQ₂ i) (hCoeff i)
  choose w hw using hConst
  let k : S → Complement K → su2 := fun i _ => J (G i (w i))
  have hPatchAE (i : S) :
      (fun p => qhat₁ i p - qhat₂ i p)
        =ᵐ[μ.restrict (D.baseSet i)] (fun p => k i p) := by
    let F : Complement K → su2 := fun p =>
      J (G i (Q₁ i (χ i p) - Q₂ i (χ i p)))
    have hFPsi :
        (fun x => F (Ψ i x))
          =ᵐ[volume.restrict (Metric.ball (0 : NR3) (r i))]
        (fun _ => J (G i (w i))) := by
      filter_upwards [hw i, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
      have hχΨ :=
        ((kphi_fixed_native_coordinate_facts K z0 i.val).2.2.2 x
          (hPatch i hxB)).1
      change J (G i (Q₁ i (χ i (Ψ i x)) - Q₂ i (χ i (Ψ i x)))) =
        J (G i (w i))
      have hχΨtyped : χ i (Ψ i x) = x := by
        simpa only [χ, Ψ] using hχΨ
      simpa only [hχΨtyped] using
        congrArg (fun y : NHSU2 => J (G i y)) hx
    have hFraw :=
      kphi_f4_native_intrinsic_ae_constant K hnu z0 i.val
        (Metric.ball (0 : NR3) (r i)) Metric.isOpen_ball.measurableSet
        (hPatch i) F (G i (w i)) hFPsi
    have hF :
        F =ᵐ[μ.restrict (D.baseSet i)] (fun _ => J (G i (w i))) := by
      change F =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun _ => _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
          (G i (w i)))
      rw [(hSmall i).2.2]
      exact hFraw
    filter_upwards [hAE₁ i, hAE₂ i, hF] with p hp₁ hp₂ hpF
    rw [hp₁, hp₂]
    change J (G i (Q₁ i (χ i p))) - J (G i (Q₂ i (χ i p))) = k i p
    simpa only [F, k, map_sub] using hpF
  have hk : ∀ i, IsLocallyConstant
      (fun p : ↥(D.baseSet i) => k i p.val) := by
    intro i
    change IsLocallyConstant (fun _ : ↥(D.baseSet i) => J (G i (w i)))
    exact IsLocallyConstant.const (J (G i (w i)))
  have hdiff : ∀ i j x, x ∈ D.baseSet i ∩ D.baseSet j →
      primitiveShift Z qhat₁ i j x - primitiveShift Z qhat₂ i j x =
        k j x - Z.coordChange i j x (k i x) := by
    intro i j x hx
    let U : Set (Complement K) := D.baseSet i ∩ D.baseSet j
    let f : Complement K → su2 := fun p =>
      primitiveShift Z qhat₁ i j p - primitiveShift Z qhat₂ i j p
    let g : Complement K → su2 := fun p =>
      k j p - Z.coordChange i j p (k i p)
    have hLCf : IsLocallyConstant (fun p : U => f p.val) :=
      ((hshift₁ i j).prodMk (hshift₂ i j)).comp
        (fun z : su2 × su2 => z.1 - z.2)
    have hLCg : IsLocallyConstant (fun p : U => g p.val) := by
      change IsLocallyConstant (fun p : U =>
        J (G j (w j)) - Z.coordChange i j p.val (J (G i (w i))))
      exact (adjointBundleCore_locallyConstant D P0 rho i j).comp
        (fun L : su2 →L[ℝ] su2 => J (G j (w j)) - L (J (G i (w i))))
    have hAEfg : f =ᵐ[μ.restrict U] g := by
      have hi :
          (fun p => qhat₁ i p - qhat₂ i p)
            =ᵐ[μ.restrict U] (fun p => k i p) :=
        ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.1) (hPatchAE i)
      have hj :
          (fun p => qhat₁ j p - qhat₂ j p)
            =ᵐ[μ.restrict U] (fun p => k j p) :=
        ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.2) (hPatchAE j)
      filter_upwards [hi, hj] with p hip hjp
      change
        (qhat₁ j p - Z.coordChange i j p (qhat₁ i p)) -
          (qhat₂ j p - Z.coordChange i j p (qhat₂ i p)) =
        k j p - Z.coordChange i j p (k i p)
      rw [← hip, ← hjp, map_sub]
      abel
    have hcf : ContinuousOn f U :=
      continuousOn_iff_continuous_domRestrict.mpr hLCf.continuous
    have hcg : ContinuousOn g U :=
      continuousOn_iff_continuous_domRestrict.mpr hLCg.continuous
    exact (Measure.eqOn_open_of_ae_eq hAEfg
      ((D.isOpen_baseSet i).inter (D.isOpen_baseSet j)) hcf hcg) hx
  have hClass :=
    kphi_primitiveMonodromyH1_eq_of_localConstants D P0 rho
      qhat₁ qhat₂ hshift₁ hshift₂ k hk hdiff
  let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  change E.symm (groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho qhat₁ hshift₁)) =
    E.symm (groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho qhat₂ hshift₂))
  exact congrArg E.symm hClass

#n6cc_no_info in
private theorem cc_ae_normalized_family_of_nativeWitness
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (u : H K nu) (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hNW : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u) :
    ∃ F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq,
      (∀ i : S, _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
        (Rgeom i.val / 2) (F.1 i) = 0) ∧
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe u (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F) := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  letI : SecondCountableTopology (Complement K) :=
    (complementCoordinateDiffeomorph K z0).toHomeomorph.isEmbedding.secondCountableTopology
  letI : Countable S := hgeometry.1.to_subtype
  let μ : Measure (Complement K) := patchedConeMeasure K nu
  letI : Measure.IsOpenPosMeasure μ := kphi_actual_native_isOpenPosMeasure K hnu z0 b
  let T := minimalHessian K hnu z0 A hA hreg
  let r : S → ℝ := fun i => Rgeom i.val / 2
  let χ : S → Complement K → NativeWL1R3 := fun i => kphiNativeCenteredCoordinates K z0 i.val
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  let U : SU2 → NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2 :=
    fun g => kphiNativeGaugeAction (g : Matrix2)
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates) Cpar A Upar hUpar hPDEpar D P0
  let Z := adjointBundleCore D P0 rho
  have hRgeom : ∀ p : Complement K, 0 < Rgeom p ∧
      Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆ kphiNativeCenteredPatch K z0 p :=
    hgeometry.2.1
  have hShape (i : S) : 0 < r i ∧ r i < Rgeom i.val ∧
      D.baseSet i = χ i ⁻¹' Metric.ball (0 : NativeWL1R3) (r i) ∧ i.val ∈ D.baseSet i := by
    have hi := hgeometry.2.2.1 i
    dsimp only at hi
    rcases hi with ⟨hr0, hrR, hD, hcenter, _, _, _, _, _, _, _, _⟩
    exact ⟨hr0, hrR, hD, hcenter⟩
  have hRep := hNW.1
  have hScalar := hNW.2.1
  have hCoeff := hNW.2.2
  let a : S → Fin 3 → NativeWL1R3 → NativeWL1HSU2 :=
    fun i => kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq
  have hQexists (i : S) : ∃ Q : NativeWL1R3 → NativeWL1HSU2,
      cp133_ActualWeakPrimitive (r i) (a i) Q ∧
      _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean (r i) Q = 0 := by
    obtain ⟨Q, hm, hL2, hmean, hgrad⟩ :=
      local_weak_primitive
        (Rgeom i.val) (r i) (a i) (hShape i).1 (hShape i).2.1
        (hCoeff i).1 (hCoeff i).2
    exact ⟨Q, ⟨hm, hL2, hgrad⟩, hmean⟩
  choose Q hQweak hQmean using hQexists
  have hClosed (i : S) : Metric.closedBall (0 : NativeWL1R3) (r i) ⊆
      kphiNativeCenteredPatch K z0 i.val :=
    (Metric.closedBall_subset_closedBall (hShape i).2.1.le).trans (hRgeom i.val).2
  have hDsub (i : S) : D.baseSet i ⊆ χ i ⁻¹' Metric.ball (0 : NativeWL1R3) (r i) :=
    (hShape i).2.2.1.le
  have hRepAll : ∀ i : S, toH K nu z0 Nq hNq =
      (u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu (u : H K nu) := fun _ => hRep
  have hCoeffSmall (i : S) (k : Fin 3) :
      AEStronglyMeasurable (a i k) (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) ∧
      Integrable (fun x => ‖a i k x‖ ^ 2) (volume.restrict (Metric.ball (0 : NativeWL1R3) (r i))) := by
    have hm : volume.restrict (Metric.ball (0 : NativeWL1R3) (r i)) ≤
        volume.restrict (Metric.ball (0 : NativeWL1R3) (Rgeom i.val)) :=
      Measure.restrict_mono_set volume (Metric.ball_subset_ball (hShape i).2.1.le)
    exact ⟨((hCoeff i).1 k).1.mono_measure hm, ((hCoeff i).1 k).2.mono_measure hm⟩
  obtain ⟨Bprime, hGprime, hLocal⟩ :=
    kphi_actual_weak_overlap_constant K hnu z0 A hA hreg hflat b (u : H K nu)
      D (fun i : S => i.val) r (fun _ : S => Nq) (fun _ : S => hNq) Q
      (fun i => (hShape i).1) hClosed hDsub hRepAll hCoeffSmall
      (fun i => ⟨(hQweak i).1, (hQweak i).2.1, hQmean i, (hQweak i).2.2⟩)
  have hGfixed : ∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
      complementTransportedFrame K A hA hAr hflat b (kphiNativePatchIndex K i.val) p =
        R i p * Bframe i := hframes.2.1
  have hB : Bprime = Bframe := by
    funext i
    exact mul_left_cancel
      ((hGprime i i.val (hShape i).2.2.2).symm.trans
        (hGfixed i i.val (hShape i).2.2.2))
  subst Bprime
  let P : S → NativeWL1R3 → NativeWL1HSU2 := fun i x => U (Bframe i) (Q i x)
  let q : S → Complement K → su2 := fun i p => J (P i (χ i p))
  have hLocalAE (i j : S) (p : Complement K) (hp : p ∈ Z.baseSet i ∩ Z.baseSet j) :
      ∃ (V : Set (Complement K)) (c : su2), IsOpen V ∧ p ∈ V ∧
        V ⊆ Z.baseSet i ∩ Z.baseSet j ∧
        (fun y => q j y - Z.coordChange i j y (q i y)) =ᵐ[μ.restrict V] (fun _ => c) := by
    have h := hLocal i j p hp
    dsimp only at h
    rcases h with ⟨s, hs, hdom, _, _, _, c, _, hNative⟩
    let V : Set (Complement K) := χ j ⁻¹' Metric.ball (χ j p) s
    have hχ : Continuous (χ j) :=
      (kphi_fixed_native_coordinate_facts K z0 j.val).1
    have hVopen : IsOpen V := by
      change IsOpen (χ j ⁻¹' Metric.ball (χ j p) s)
      exact (Metric.isOpen_ball : IsOpen (Metric.ball (χ j p) s)).preimage hχ
    have hpV : p ∈ V := by
      change χ j p ∈ Metric.ball (χ j p) s
      exact Metric.mem_ball_self (x := χ j p) hs
    have hVsub : V ⊆ Z.baseSet i ∩ Z.baseSet j := by
      intro x hx
      have hmem := (hdom (χ j x) hx).1
      rw [(kphi_fixed_native_coordinate_facts K z0 j.val).2.2.1 x] at hmem
      exact hmem
    refine ⟨V, J c, hVopen, hpV, hVsub, ?_⟩
    exact hNative
  have hTcomp (i j k : S) (p : Complement K) (v : su2) :
      Z.coordChange j k p (Z.coordChange i j p v) = Z.coordChange i k p v :=
    adjointTransition_comp D P0 rho i j k p v
  have hTloc (i j : S) (p : Complement K) (hp : p ∈ Z.baseSet i ∩ Z.baseSet j) :
      ∀ᶠ y in 𝓝 p, Z.coordChange i j y = Z.coordChange i j p :=
    adjointTransition_eventually_eq D P0 rho i j hp
  obtain ⟨qhat, hqhatAE, hLC⟩ :=
    kphi_total_affine_repair_from_localAE μ Z q hTcomp hTloc hLocalAE
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhat i j x.val) := by
    intro i j
    change IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
      qhat j x.val - Z.coordChange i j x.val (qhat i x.val))
    exact hLC i j
  let F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq :=
    ⟨Q, ⟨qhat, hQweak, hqhatAE, hshift⟩⟩
  refine ⟨F, hQmean, ?_⟩
  exact cc_ae_realizes_of_weakFamily true K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe u Nq hNq hNW F (fun _ => hQmean)

#n6cc_no_info in
private theorem cc_ae_family_total
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hNW : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq
      (toH K nu z0 Nq hNq)) :
    Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) := by
  obtain ⟨F, _hmean, _hrealizes⟩ := cc_ae_normalized_family_of_nativeWitness
    K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes
    (toH K nu z0 Nq hNq) Nq hNq hNW
  exact ⟨F⟩

#n6cc_no_info in
private theorem cc_ae_weakFamily_class_linear
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hframe : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (Nu Nv Nw : NativeField K)
    (hNu : NativeMemL2 K nu z0 Nu) (hNv : NativeMemL2 K nu z0 Nv)
    (hNw : NativeMemL2 K nu z0 Nw)
    (Fu : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nu)
    (Fv : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nv)
    (Fw : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nw) (r s : ℝ)
    (hSame : toH K nu z0 Nw hNw = r • toH K nu z0 Nu hNu + s • toH K nu z0 Nv hNv) :
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nw Fw =
      r • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nu Fu + s • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nv Fv := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  rcases Fu with ⟨Qu, qhu, hQu, hAEu, hshiftu⟩
  rcases Fv with ⟨Qv, qhv, hQv, hAEv, hshiftv⟩
  let Nc : NativeField K := fun p => r • Nu p + s • Nv p
  have hcoords : fieldCoordinates K nu z0 Nc =
      fun p => r • fieldCoordinates K nu z0 Nu p + s • fieldCoordinates K nu z0 Nv p := by
    funext p
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [fieldCoordinates, fiberCoordinates, Nc]
  have hNu2 : MemLp (fieldCoordinates K nu z0 Nu) 2 (patchedConeMeasure K nu) := hNu
  have hNv2 : MemLp (fieldCoordinates K nu z0 Nv) 2 (patchedConeMeasure K nu) := hNv
  have hNc : NativeMemL2 K nu z0 Nc := by
    change MemLp (fieldCoordinates K nu z0 Nc) 2 (patchedConeMeasure K nu)
    rw [hcoords]
    exact (hNu2.const_smul r).add (hNv2.const_smul s)
  have htoH : toH K nu z0 Nc hNc = r • toH K nu z0 Nu hNu + s • toH K nu z0 Nv hNv := by
    apply Lp.ext
    filter_upwards [toH_ae K nu z0 Nc hNc, toH_ae K nu z0 Nu hNu,
      toH_ae K nu z0 Nv hNv,
      Lp.coeFn_add (r • toH K nu z0 Nu hNu) (s • toH K nu z0 Nv hNv),
      Lp.coeFn_smul r (toH K nu z0 Nu hNu),
      Lp.coeFn_smul s (toH K nu z0 Nv hNv)] with p hc hu' hv' hadd hr hs
    simpa only [hc, hadd, Pi.add_apply, hr, hs, Pi.smul_apply, hu', hv'] using
      congrFun hcoords p
  have hcoeff :
      (fun p : Complement K => kphiNativeCoefficients K z0 A hA hreg hflat b p Nc) =
      fun p k x =>
        r • kphiNativeCoefficients K z0 A hA hreg hflat b p Nu k x +
        s • kphiNativeCoefficients K z0 A hA hreg hflat b p Nv k x := by
    funext p k x
    by_cases hx : x ∈ kphiNativeCenteredPatch K z0 p
    · simp [kphiNativeCoefficients, hx, Nc, map_add, map_smul]
    · simp [kphiNativeCoefficients, hx, Nc]
  let Qc : S → NR3 → NHSU2 := fun i x => r • Qu i x + s • Qv i x
  have hQc : ∀ i : S, cp133_ActualWeakPrimitive (Rgeom i.val / 2)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nc) (Qc i) := by
    intro i
    have hau := cp127_actualCoefficients_localL2 K hnu z0 A hA hreg hflat b
      i.val Nu hNu (Rgeom i.val) (hgeom.2.1 i.val).1 (hgeom.2.1 i.val).2
    have hav := cp127_actualCoefficients_localL2 K hnu z0 A hA hreg hflat b
      i.val Nv hNv (Rgeom i.val) (hgeom.2.1 i.val).1 (hgeom.2.1 i.val).2
    have hRR : Metric.ball (0 : NR3) (Rgeom i.val / 2) ⊆
        Metric.ball (0 : NR3) (Rgeom i.val) :=
      Metric.ball_subset_ball (le_of_lt (half_lt_self (hgeom.2.1 i.val).1))
    have hau2 : ∀ k, MemLp
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nu k) 2
        (volume.restrict (Metric.ball (0 : NR3) (Rgeom i.val / 2))) := by
      intro k
      exact ((memLp_two_iff_integrable_sq_norm (hau k).1).2 (hau k).2).mono_measure
        (Measure.restrict_mono hRR le_rfl)
    have hav2 : ∀ k, MemLp
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nv k) 2
        (volume.restrict (Metric.ball (0 : NR3) (Rgeom i.val / 2))) := by
      intro k
      exact ((memLp_two_iff_integrable_sq_norm (hav k).1).2 (hav k).2).mono_measure
        (Measure.restrict_mono hRR le_rfl)
    rw [congrFun hcoeff i.val]
    exact cp134_weak_primitive_combination (Rgeom i.val / 2)
      (half_pos (hgeom.2.1 i.val).1) r s _ _ (Qu i) (Qv i)
      (hQu i) (hQv i) hau2 hav2
  let qhc : S → Complement K → su2 := fun i p => r • qhu i p + s • qhv i p
  have hAEc : ∀ i : S,
      qhc i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => J (kphiNativeGaugeAction (Bframe i : Matrix2)
          (Qc i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [hAEu i, hAEv i] with p hu' hv'
    change r • qhu i p + s • qhv i p =
      J (kphiNativeGaugeAction (Bframe i : Matrix2)
        (r • Qu i (kphiNativeCenteredCoordinates K z0 i.val p) +
          s • Qv i (kphiNativeCenteredCoordinates K z0 i.val p)))
    rw [hu', hv']
    simp only [J, map_add, map_smul]
  have hshiftc : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhc i j x.val) := by
    intro i j
    have hLC := (hshiftu i j).comp₂ (hshiftv i j) (fun x y => r • x + s • y)
    have hshiftEq :
        (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhc i j x.val) =
        (fun x => r • primitiveShift Z qhu i j x.val + s • primitiveShift Z qhv i j x.val) := by
      funext x
      simp only [primitiveShift, qhc, map_add, map_smul, smul_sub]
      abel
    rw [hshiftEq]
    exact hLC
  let Fc : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nc :=
    ⟨Qc, ⟨qhc, hQc, hAEc, hshiftc⟩⟩
  have hClassCombination :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nc Fc =
        r • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nu ⟨Qu, ⟨qhu, hQu, hAEu, hshiftu⟩⟩ +
        s • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nv ⟨Qv, ⟨qhv, hQv, hAEv, hshiftv⟩⟩ := by
    let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
    have hmono := primitiveMonodromyH1_combination D P0 rho qhu qhv qhc
      hshiftu hshiftv hshiftc r s (fun i x _ => rfl)
    change E.symm (groupCohomology.H1π (adjointRep rho)
        (primitiveMonodromyCocycle D P0 rho qhc hshiftc)) =
      r • E.symm (groupCohomology.H1π (adjointRep rho)
        (primitiveMonodromyCocycle D P0 rho qhu hshiftu)) +
      s • E.symm (groupCohomology.H1π (adjointRep rho)
        (primitiveMonodromyCocycle D P0 rho qhv hshiftv))
    rw [hmono]
    simp only [map_add, map_smul]
  have hClassSame := cc_ae_weakFamily_class_unique K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe hgeom hframe Nw Nc hNw hNc Fw Fc (hSame.trans htoH.symm)
  exact hClassSame.trans hClassCombination

end AEGenericFamilyContracts

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_AE_FAMILIES\n"



/-! BEGIN connected draft integration: compat/PHYSICAL_LOCAL_AND_NATIVE_SUB.lean.txt -/

/- DRAFT ONLY; insert inside Task0608KernelClassConstruction.
Requires the official/cache-published ScalarLocalization artifact, Native1498,
ScalarGraph Data, Batteries.Tactic.OpenPrivate, and shared R1 Data. No graph
premise is used below. All private parent selections need Root's exact gate.
-/

section GivenPhysicalWeakLocal

open private cp140_step4_actual_inverseGauge_scalar_L2
  actual_globally_smooth_compact_dual_test_packing
  cp140_measure_cancel_actual_pairing
  cp140_step4_inverseGauge_eq_symm
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarLocalization

open private cp127_patchedMeasure_map_centered_nativeDensity
  cp127_actualCoefficients_localL2
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

#n6cc_no_info in
private theorem cc_scalar_global_aestronglyMeasurable
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (f : Complement K → HilbertSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f)) :
    AEStronglyMeasurable f (patchedConeMeasure K nu) := by
  let firstProjection :
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm →L[ℝ]
        NativeWL1HSU2 := by
    exact PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) (0 : Fin 4)
  have hcoords : MemLp
      (fieldCoordinates K nu z0 (nativeZeroForm K f)) 2 (patchedConeMeasure K nu) := hf
  have hs : MemLp
      (fun p : Complement K =>
        firstProjection (fieldCoordinates K nu z0 (nativeZeroForm K f) p))
      2 (patchedConeMeasure K nu) :=
    hcoords.continuousLinearMap_comp firstProjection
  change MemLp f 2 (patchedConeMeasure K nu) at hs
  exact hs.aestronglyMeasurable

#n6cc_no_info in
/-- The same physical compact-test identity is localized directly. No graph
or minimal-domain realization is assumed or inferred. -/
private theorem cc_physical_local_weak_primitive
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0)
    (f : Complement K → NativeWL1HSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta)
    (hphysical : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
      K hnu z0 A hA hAr f (fun p => (Neta p).2)) :
    let Xi : NativeWL1R3 → NativeWL1HSU2 := fun x =>
      kphiNativeGaugeAction
        ((complementTransportedFrame K A hA hAr hflat b
          (kphiNativePatchIndex K p0) (kphiNativePsi K z0 p0 x) : Matrix2)⁻¹)
        (f (kphiNativePsi K z0 p0 x))
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
      (R / 2) (kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta) Xi := by
  have hlocalL2 := cp140_step4_actual_inverseGauge_scalar_L2
    K hnu z0 A hA hreg hflat b p0 R hR hguard f hf
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [kphiNativeLocalGaugeMatrix] using hlocalL2.1
  · simpa only [kphiNativeLocalGaugeMatrix] using hlocalL2.2
  · intro k phi v hphi hcompact hsupport
    obtain ⟨c, hc, hmap⟩ := cp127_patchedMeasure_map_centered_nativeDensity
      K nu z0 p0
    have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
    obtain ⟨beta, hbeta, hbetaCompact⟩ :=
      actual_globally_smooth_compact_dual_test_packing K z0 A hA hAr hflat
        b p0 hnu R hR hguard c hcReal k phi v hphi hcompact hsupport
    have htestSupport : HasCompactSupport
        (fieldCoordinates K nu z0
          (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta))) := by
      rw [hasCompactSupport_iff_eventuallyEq] at hbetaCompact ⊢
      filter_upwards [hbetaCompact] with p hp
      simp [fieldCoordinates, fiberCoordinates, smoothNativeField, hp]
      exact ⟨rfl, rfl, rfl⟩
    let test : compactSmoothCore K nu z0 :=
      ⟨((0 : ConeSmoothSection K HilbertSU2), beta), htestSupport⟩
    have hpair :
        (∫ p, inner ℝ (f p)
          (coneSmoothCoordinateDivergence K hnu.ne' z0
            (hilbertNativeAdjointConnection (𝓡 3) A hA)
            (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta p)
          ∂patchedConeMeasure K nu) =
        -(∫ p, coloredCometric K nu z0 p (Neta p).2 (beta p)
          ∂patchedConeMeasure K nu) := hphysical test
    exact cp140_measure_cancel_actual_pairing K hnu z0 A hA hAr hreg hflat
      b p0 R hR hguard c hcReal k phi hphi hcompact hsupport v
      f Neta beta hbeta hmap hpair

#n6cc_no_info in
private theorem cc_physical_global_localPotential
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
      K z0 Rgeom S D)
    (hframe : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames
      K A hA hreg hflat b S D Bframe)
    (f : Complement K → NativeWL1HSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
      K hnu z0 A hA hAr f (fun p => (Neta p).2) →
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.localPotential
      K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta f := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  dsimp only
  intro hphysical
  unfold _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.localPotential
  dsimp only
  refine ⟨cc_scalar_global_aestronglyMeasurable K nu z0 f hf, ?_⟩
  intro i
  exact cc_physical_local_weak_primitive K hnu z0 A hA hreg hAr hflat b i.val
    (Rgeom i.val) (hgeom.2.1 i.val).1 (hgeom.2.1 i.val).2 f hf Neta hNeta hphysical

#n6cc_no_info in
/-- Local coefficient admission is the exact qualified Native1498 supplier,
restricted from the fixed outer ball to the inner ball. -/
private theorem cc_coefficients_memLp_inner
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : NativeWL1R3) R ⊆
      kphiNativeCenteredPatch K z0 p0)
    (N : NativeField K) (hN : NativeMemL2 K nu z0 N) :
    ∀ k : Fin 3, MemLp (kphiNativeCoefficients K z0 A hA hreg hflat b p0 N k) 2
      (volume.restrict (Metric.ball (0 : NativeWL1R3) (R / 2))) := by
  have ha := cp127_actualCoefficients_localL2 K hnu z0 A hA hreg hflat b p0 N hN
    R hR hguard
  intro k
  have houter := (memLp_two_iff_integrable_sq_norm (ha k).1).2 (ha k).2
  exact houter.mono_measure (Measure.restrict_mono_set volume
    (Metric.ball_subset_ball (half_lt_self hR).le))

#n6cc_no_info in
private def cc_nativeCoordinatesLinear (K : Representative) (nu : ℝ) (z0 : Circle) :
    NativeField K →ₗ[ℝ]
      (Complement K → _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm) where
  toFun := fieldCoordinates K nu z0
  map_add' u v := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c u := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

#n6cc_no_info in
private theorem cc_nativeCoordinatesLinear_whole_rfl
    (K : Representative) (nu : ℝ) (z0 : Circle) :
    (cc_nativeCoordinatesLinear K nu z0 : NativeField K →
      (Complement K → _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)) =
      fieldCoordinates K nu z0 := rfl

#n6cc_no_info in
private theorem cc_nativeMemL2_sub
    (K : Representative) (nu : ℝ) (z0 : Circle) {u v : NativeField K}
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    NativeMemL2 K nu z0 (u - v) := by
  change MemLp (cc_nativeCoordinatesLinear K nu z0 (u - v)) 2 (patchedConeMeasure K nu)
  rw [map_sub]
  exact hu.sub hv

#n6cc_no_info in
private theorem cc_toH_sub
    (K : Representative) (nu : ℝ) (z0 : Circle) (u v : NativeField K)
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    toH K nu z0 (u - v) (cc_nativeMemL2_sub K nu z0 hu hv) =
      toH K nu z0 u hu - toH K nu z0 v hv := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z0 (u - v) (cc_nativeMemL2_sub K nu z0 hu hv),
    Lp.coeFn_sub (toH K nu z0 u hu) (toH K nu z0 v hv),
    toH_ae K nu z0 u hu, toH_ae K nu z0 v hv] with p hp hsub hpu hpv
  rw [hp, hsub, Pi.sub_apply, hpu, hpv]
  exact congrFun ((cc_nativeCoordinatesLinear K nu z0).map_sub u v) p

#n6cc_no_info in
private theorem cc_coefficients_sub
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (N1 N2 : NativeField K) (k : Fin 3) (x : NativeWL1R3) :
    kphiNativeCoefficients K z0 A hA hreg hflat b p0 (N1 - N2) k x =
      kphiNativeCoefficients K z0 A hA hreg hflat b p0 N1 k x -
      kphiNativeCoefficients K z0 A hA hreg hflat b p0 N2 k x := by
  classical
  unfold kphiNativeCoefficients
  by_cases hx : x ∈ kphiNativeCenteredPatch K z0 p0
  · simp only [dif_pos hx]
    let p := kphiNativePsi K z0 p0 x
    let coord := kphiNativeCoordinateVector K z0 p0 k x
    let U : NativeWL1HSU2 ≃ₗᵢ[ℝ] NativeWL1HSU2 :=
      (kphiNativeGaugeAction
        (kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 p)).symm
    change U (((N1 p).2 - (N2 p).2) coord) =
      U ((N1 p).2 coord) - U ((N2 p).2 coord)
    change U ((N1 p).2 coord - (N2 p).2 coord) =
      U ((N1 p).2 coord) - U ((N2 p).2 coord)
    exact U.map_sub ((N1 p).2 coord) ((N2 p).2 coord)
  · simp only [dif_neg hx, sub_self]


#n6cc_no_info in
/-- Exact fixed C-WEAK-LOCAL public contract. The scalar-zero premise is
retained verbatim; the direct localization calculation uses only the physical
one-form component. -/
theorem actual_physical_weak_gradient_localPotential :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
let Expected_cp133_ActualFixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop := (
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
let Expected_cp133_ActualWeakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop := (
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
let Expected_cp133_ActualGlobalNativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop := (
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
let Expected_cp133_ActualFixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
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
let Expected_cp133_Realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  fun c =>
    ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
      (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
      Expected_cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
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
let Expected_cp133_ActualForwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D ∧
    ∃ Bframe : S → SU2,
      Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe ∧
      ∃ L : T.ker →ₗ[ℝ]
          _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
let Expected_cp133_ClosedActualForwardClassGoal : Prop := (
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
    Expected_cp133_ActualForwardClassGoal K hnu z0 A hA hreg hflat b
)
let CR3 : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
let CHS : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
let ExpectedWeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 Σ Q : S → CR3 → CHS,
  { qhat : S → Complement K → su2 //
   (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
   (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
    (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
     (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
   (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
    primitiveShift Z qhat i j x.val)) }
let ExpectedFamilyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : ExpectedWeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
  (groupCohomology.H1π (adjointRep rho)
   (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))
let ExpectedGlobalLocalPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → CHS) : Prop :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
 ∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
  (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
 ((complementTransportedFrame K A hA hAr hflat b
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
 (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : Expected_cp133_ActualFixedGeometry K z0 Rgeom S D)
 (hframes : Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
 (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
 simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
  boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
let P0 := actualComplementReferencePaths K b
let rho := complementFlatHolonomy K A hA hAr hflat b
let Z := adjointBundleCore D P0 rho
∀ (f : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
 (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta),
 (∀ᵐ p ∂patchedConeMeasure K nu, (Neta p).1 = 0) →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
 K hnu z0 A hA hAr f (fun p => (Neta p).2) →
 ExpectedGlobalLocalPotential K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta f := by
  dsimp only
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu
  intro f hf Neta hNeta hscalar0 hphysical
  exact cc_physical_global_localPotential K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe hgeometry hframes f hf Neta hNeta hphysical

end GivenPhysicalWeakLocal

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_PHYSICAL_LOCAL\n"


/-! END connected draft integration: compat/PHYSICAL_LOCAL_AND_NATIVE_SUB.lean.txt -/

/-! BEGIN connected draft integration: compat/SMOOTH_FORWARD.lean.txt -/

/- DRAFT ONLY: no Lean parser, Native run, registration, or proof qualification.
Insert inside Task0608KernelClassConstruction after Geometry/AE helpers.
No old forward theorem is imported. This is a port of its proof body plus the
kernel-free smooth family constructor required by the sealed C-SMOOTH-FAMILY.
-/

section SmoothAndForwardConstruction

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_BEFORE_SMOOTH_COVER_H1\n"


#n6cc_no_info in
private theorem kphi_smooth_chosen_cover_H1
    {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι κ : Type*} {b : X}
    (D : SimplyConnectedOpenCover X ι) (C : SimplyConnectedOpenCover X κ)
    (p : (x : X) → Path.Homotopic.Quotient b x)
    (ρ : FundamentalGroup X b →* SU2)
    (a : ι → κ) (hsub : ∀ i, D.baseSet i ⊆ C.baseSet (a i))
    (B : ι → SU2) (qD : ι → X → su2) (q0 : κ → X → su2)
    (hD : ∀ i j, IsLocallyConstant
      (fun x : ↥(D.baseSet i ∩ D.baseSet j) =>
        primitiveShift (adjointBundleCore D p ρ) qD i j x.val))
    (h0 : ∀ i j, IsLocallyConstant
      (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
        primitiveShift (adjointBundleCore C p ρ) q0 i j x.val))
    (hq : ∀ i x, x ∈ D.baseSet i →
      qD i x = adjointLinear (B i) (q0 (a i) x))
    (hT : ∀ i j x, x ∈ D.baseSet i ∩ D.baseSet j → ∀ v : su2,
      adjointLinear (B j)⁻¹ ((adjointBundleCore D p ρ).coordChange i j x v) =
        (adjointBundleCore C p ρ).coordChange (a i) (a j) x
          (adjointLinear (B i)⁻¹ v))
    (hbase : ∀ v : su2,
      (adjointBundleCore C p ρ).coordChange (a (D.indexAt b)) (C.indexAt b) b
        (adjointLinear (B (D.indexAt b))⁻¹
          (adjointLinear ((ρ (bundlePathFrame D p b))⁻¹) v)) =
      adjointLinear ((ρ (bundlePathFrame C p b))⁻¹) v) :
    groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle D p ρ qD hD) =
      groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle C p ρ q0 h0) := by
  classical
  let ZD := adjointBundleCore D p ρ
  let Z0 := adjointBundleCore C p ρ
  let AD := adjointPrimitiveCore D p ρ qD hD
  let A0 := adjointPrimitiveCore C p ρ q0 h0
  let φ : X → su2 → su2 := fun x v =>
    Z0.coordChange (a (D.indexAt x)) (C.indexAt x) x
        (adjointLinear (B (D.indexAt x))⁻¹ v) -
      primitiveShift Z0 q0 (a (D.indexAt x)) (C.indexAt x) x
  let Φ : AD.TotalSpace → A0.TotalSpace :=
    fun e => ⟨e.proj, ⟨φ e.proj e.snd.value⟩⟩
  have hchart (e : AD.TotalSpace) (i : ι) (j : κ)
      (hi : e.proj ∈ D.baseSet i) (hj : e.proj ∈ C.baseSet j) :
      ((A0.localTriv j (Φ e)).2).value =
        Z0.coordChange (a i) j e.proj
          (adjointLinear (B i)⁻¹ (((AD.localTriv i e).2).value)) -
        primitiveShift Z0 q0 (a i) j e.proj := by
    let x := e.proj
    let k := D.indexAt x
    let l := C.indexAt x
    have hk : x ∈ D.baseSet k := D.mem_baseSet_at x
    have hl : x ∈ C.baseSet l := C.mem_baseSet_at x
    have hak : x ∈ C.baseSet (a k) := hsub k hk
    have hai : x ∈ C.baseSet (a i) := hsub i hi
    have hc0 (v : su2) :
        Z0.coordChange l j x (Z0.coordChange (a k) l x v) =
          Z0.coordChange (a k) j x v :=
      Z0.coordChange_comp (a k) l j x ⟨⟨hak, hl⟩, hj⟩ v
    have hc1 (v : su2) :
        Z0.coordChange (a i) j x (Z0.coordChange (a k) (a i) x v) =
          Z0.coordChange (a k) j x v :=
      Z0.coordChange_comp (a k) (a i) j x ⟨⟨hak, hai⟩, hj⟩ v
    have hlocal :
        adjointLinear (B i)⁻¹ (((AD.localTriv i e).2).value) =
          Z0.coordChange (a k) (a i) x
            (adjointLinear (B k)⁻¹ e.snd.value + q0 (a k) x) - q0 (a i) x := by
      change adjointLinear (B i)⁻¹
          (ZD.coordChange k i x e.snd.value -
            (qD i x - ZD.coordChange k i x (qD k x))) = _
      rw [map_sub, map_sub, hT k i x ⟨hk, hi⟩,
        hT k i x ⟨hk, hi⟩, hq i x hi, hq k x hk,
        adjointLinear_inv_apply_cancel, adjointLinear_inv_apply_cancel,
        map_add]
      abel
    rw [hlocal]
    change
      Z0.coordChange l j x
          (Z0.coordChange (a k) l x (adjointLinear (B k)⁻¹ e.snd.value) -
            (q0 l x - Z0.coordChange (a k) l x (q0 (a k) x))) -
          (q0 j x - Z0.coordChange l j x (q0 l x)) =
        Z0.coordChange (a i) j x
          (Z0.coordChange (a k) (a i) x
              (adjointLinear (B k)⁻¹ e.snd.value + q0 (a k) x) -
            q0 (a i) x) -
          (q0 j x - Z0.coordChange (a i) j x (q0 (a i) x))
    simp only [map_sub, map_add, hc0, hc1]
    abel
  have hcurve {Y : Type} [TopologicalSpace Y] (f : Y → AD.TotalSpace)
      (hf : Continuous f) (hπ : Continuous (fun y => (f y).proj)) :
      Continuous (fun y => Φ (f y)) := by
    apply continuous_discreteCurve_of_local_germs A0
      (fun y => Φ (f y)) hπ
    intro y j hyj
    change (f y).proj ∈ C.baseSet j at hyj
    let i := D.indexAt (f y).proj
    have hyi : (f y).proj ∈ D.baseSet i := D.mem_baseSet_at (f y).proj
    have hyai : (f y).proj ∈ C.baseSet (a i) := hsub i hyi
    have hnearD : ∀ᶠ z in 𝓝 y, (f z).proj ∈ D.baseSet i :=
      hπ.continuousAt.preimage_mem_nhds ((D.isOpen_baseSet i).mem_nhds hyi)
    have hnearC : ∀ᶠ z in 𝓝 y, (f z).proj ∈ C.baseSet j :=
      hπ.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet j).mem_nhds hyj)
    have hcoord := discreteCurve_local_germ AD f hf y i hyi
    have hTnear :
        ∀ᶠ x in 𝓝 ((f y).proj),
          Z0.coordChange (a i) j x = Z0.coordChange (a i) j (f y).proj :=
      adjointTransition_eventually_eq C p ρ (a i) j ⟨hyai, hyj⟩
    have hcnear :
        ∀ᶠ x in 𝓝 ((f y).proj),
          primitiveShift Z0 q0 (a i) j x =
            primitiveShift Z0 q0 (a i) j (f y).proj :=
      locallyConstant_open_germ
        ((C.isOpen_baseSet (a i)).inter (C.isOpen_baseSet j))
        (primitiveShift Z0 q0 (a i) j) (h0 (a i) j) ⟨hyai, hyj⟩
    have ht := hπ.continuousAt.tendsto.eventually hTnear
    have hc := hπ.continuousAt.tendsto.eventually hcnear
    filter_upwards [hnearD, hnearC, hcoord, ht, hc] with z hzD hzC hzv hzT hzc
    apply DiscretePrimitiveFiber.ext
    rw [hchart (f z) i j hzD hzC, hchart (f y) i j hyi hyj,
      hzT, hzc, hzv]
  have hnatPath {x z : X} (γ : Path x z) (v : su2) :
      φ z (discreteMonodromyValue AD ⟦γ⟧ v) =
        discreteMonodromyValue A0 ⟦γ⟧ (φ x v) := by
    have hπ : Continuous (fun t => (discretePathLift AD γ v t).proj) := by
      convert γ.continuous using 1
      funext t
      exact discretePathLift_projection AD γ v t
    have hcont : Continuous (fun t => Φ (discretePathLift AD γ v t)) :=
      hcurve (discretePathLift AD γ v) (discretePathLift AD γ v).continuous hπ
    have hproj (t : ↥(_root_.unitInterval)) :
        (Φ (discretePathLift AD γ v t)).proj = γ t :=
      discretePathLift_projection AD γ v t
    have hzero : Φ (discretePathLift AD γ v 0) =
        (discreteFiberPoint A0 x (φ x v)).val := by
      rw [discretePathLift_zero]
      rfl
    have huniq := discretePathLift_unique A0 γ (φ x v)
      (fun t => Φ (discretePathLift AD γ v t)) hcont hproj hzero
    have hend := congrArg (fun s : ↥(_root_.unitInterval) → A0.TotalSpace =>
      discreteBundleValue A0 (s 1)) huniq
    change φ (discretePathLift AD γ v 1).proj
        (discreteBundleValue AD (discretePathLift AD γ v 1)) =
      discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) at hend
    rw [discretePathLift_projection, γ.target] at hend
    have hAD :
        discreteMonodromyValue AD ⟦γ⟧ v =
          discreteBundleValue AD (discretePathLift AD γ v 1) := by
      rfl
    have hA0 :
        discreteMonodromyValue A0 ⟦γ⟧ (φ x v) =
          discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) := by
      rfl
    calc
      φ z (discreteMonodromyValue AD ⟦γ⟧ v) =
          φ z (discreteBundleValue AD (discretePathLift AD γ v 1)) :=
        congrArg (φ z) hAD
      _ = discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) := hend
      _ = discreteMonodromyValue A0 ⟦γ⟧ (φ x v) := hA0.symm
  have hnat {x z : X} (γ : Path.Homotopic.Quotient x z) (v : su2) :
      φ z (discreteMonodromyValue AD γ v) =
        discreteMonodromyValue A0 γ (φ x v) := by
    induction γ using Path.Homotopic.Quotient.ind with
    | mk γ => exact hnatPath γ v
  let SD : SU2 := (ρ (bundlePathFrame D p b))⁻¹
  let S0 : SU2 := (ρ (bundlePathFrame C p b))⁻¹
  let h : su2 := -primitiveShift Z0 q0 (a (D.indexAt b)) (C.indexAt b) b
  let t : su2 := adjointLinear S0⁻¹ h
  have hφ (v : su2) :
      φ b (adjointLinear SD v) = adjointLinear S0 (v + t) := by
    have hb := hbase v
    change
      Z0.coordChange (a (D.indexAt b)) (C.indexAt b) b
        (adjointLinear (B (D.indexAt b))⁻¹ (adjointLinear SD v)) =
        adjointLinear S0 v at hb
    change
      Z0.coordChange (a (D.indexAt b)) (C.indexAt b) b
          (adjointLinear (B (D.indexAt b))⁻¹ (adjointLinear SD v)) -
        primitiveShift Z0 q0 (a (D.indexAt b)) (C.indexAt b) b =
      adjointLinear S0 (v + t)
    rw [hb, map_add]
    change adjointLinear S0 v + h =
      adjointLinear S0 v + adjointLinear S0 (adjointLinear S0⁻¹ h)
    rw [adjointLinear_apply_inv_cancel]
  have hφall (v : su2) :
      adjointLinear S0⁻¹ (φ b v) = adjointLinear SD⁻¹ v + t := by
    have he := hφ (adjointLinear SD⁻¹ v)
    rw [adjointLinear_apply_inv_cancel] at he
    rw [he, adjointLinear_inv_apply_cancel]
  have hframed (γ : FundamentalGroup X b) (v : su2) :
      framedPrimitiveMonodromy D p ρ qD hD γ v + t =
        framedPrimitiveMonodromy C p ρ q0 h0 γ (v + t) := by
    have he := congrArg (adjointLinear S0⁻¹)
      (hnat γ (adjointLinear SD v))
    rw [hφall, hφ] at he
    simpa only [framedPrimitiveMonodromy, primitiveMonodromy,
      representationBaseFrame, SD, S0, AD, A0] using he
  let zD := primitiveMonodromyCocycle D p ρ qD hD
  let z0 := primitiveMonodromyCocycle C p ρ q0 h0
  have hdiff (γ : FundamentalGroup X b) :
      adjointLinear (ρ γ) t - t = zD γ - z0 γ := by
    have hleft : zD γ + t =
        framedPrimitiveMonodromy C p ρ q0 h0 γ t := by
      have hzD : zD γ =
          framedPrimitiveMonodromy D p ρ qD hD γ (0 : su2) := by
        rfl
      calc
        zD γ + t =
            framedPrimitiveMonodromy D p ρ qD hD γ (0 : su2) + t :=
          congrArg (fun w : su2 => w + t) hzD
        _ = framedPrimitiveMonodromy C p ρ q0 h0 γ ((0 : su2) + t) :=
          hframed γ (0 : su2)
        _ = framedPrimitiveMonodromy C p ρ q0 h0 γ t :=
          congrArg (fun w : su2 =>
            framedPrimitiveMonodromy C p ρ q0 h0 γ w) (zero_add t)
    have hright : framedPrimitiveMonodromy C p ρ q0 h0 γ t =
        adjointLinear (ρ γ) t + z0 γ := by
      have hz0 : z0 γ =
          framedPrimitiveMonodromy C p ρ q0 h0 γ (0 : su2) := by
        rfl
      have ha : framedPrimitiveMonodromy C p ρ q0 h0 γ t =
          adjointLinear (ρ γ) t +
            framedPrimitiveMonodromy C p ρ q0 h0 γ (0 : su2) :=
        _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.framedPrimitiveMonodromy_affine
          C p ρ q0 h0 γ t
      exact ha.trans
        (congrArg (fun w : su2 => adjointLinear (ρ γ) t + w) hz0.symm)
    have he : zD γ + t = adjointLinear (ρ γ) t + z0 γ :=
      hleft.trans hright
    calc
      adjointLinear (ρ γ) t - t =
          (adjointLinear (ρ γ) t + z0 γ) - (z0 γ + t) := by abel
      _ = (zD γ + t) - (z0 γ + t) := by rw [← he]
      _ = zD γ - z0 γ := by abel
  have hzero :
      groupCohomology.H1π (adjointRep ρ) (zD - z0) = 0 := by
    apply (groupCohomology.H1π_eq_zero_iff _).mpr
    refine ⟨t, funext fun γ => ?_⟩
    change adjointLinear (ρ γ) t - t = zD γ - z0 γ
    exact hdiff γ
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero


run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_COVER_H1\n"

#n6cc_no_info in
/-- Compact support, with continuity only where the compact factor can be nonzero. -/
private theorem kphi_smooth_compact_mul_integrable
    (f g : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hf : ∀ x ∈ tsupport g, ContinuousAt f x) :
    Integrable (fun x => f x * g x) (volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) := by
  have hc : Continuous (fun x => f x * g x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport g
    · exact (hf x hx).mul hg.continuousAt
    · have hn : (tsupport g)ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds hx
      have he : (fun y => f y * g y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hn] with y hy
        have hgy : g y = 0 := by
          by_contra hgy
          exact hy (subset_closure hgy)
        simp only [hgy, mul_zero]
      exact continuousAt_const.congr_of_eventuallyEq he
  have hs : Function.support (fun x => f x * g x) ⊆ tsupport g := by
    intro x hx
    by_contra hxt
    have hg0 : g x = 0 := by
      by_contra hg0
      exact hxt (subset_closure hg0)
    exact hx (by simp only [hg0, mul_zero])
  have hts : tsupport (fun x => f x * g x) ⊆ tsupport g :=
    closure_minimal hs isClosed_closure
  have hcompact : HasCompactSupport (fun x => f x * g x) :=
    hgs.of_isClosed_subset isClosed_closure hts
  exact hc.integrable_of_hasCompactSupport hcompact

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_COMPACT_INTEGRABLE\n"

#n6cc_no_info in
/-- Local genuine smoothness near the closed ball gives the actual weak identity.
    No global smoothness of the existing off-domain Psi fallback is assumed. -/
private theorem kphi_smooth_local_derivative_weak
    (r : ℝ) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2)
    (hQ : ∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r,
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) Q x)
    (hDa : ∀ k : Fin 3,
      (fun x => fderiv ℝ Q x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
        =ᵐ[(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3).restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r)] a k) :
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive r a Q := by
  let V : Set _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := Metric.ball 0 r
  let K : Set _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := Metric.closedBall 0 r
  let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  have hVmeas : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hQc : ContinuousOn Q K :=
    fun x hx => (hQ x hx).continuousAt.continuousWithinAt
  have hQi : IntegrableOn Q K volume :=
    hQc.integrableOn_compact (isCompact_closedBall _ _)
  have hQ2 : IntegrableOn (fun x => ‖Q x‖ ^ 2) K volume :=
    (hQc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hQiV : IntegrableOn Q V volume := hQi.mono_set Metric.ball_subset_closedBall
  have hQ2V : IntegrableOn (fun x => ‖Q x‖ ^ 2) V volume :=
    hQ2.mono_set Metric.ball_subset_closedBall
  refine ⟨hQiV.aestronglyMeasurable, hQ2V, ?_⟩
  intro k φ v hφ hsφ hφV
  let ℓ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2 →L[ℝ] ℝ := innerSL ℝ v
  let f : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ := fun x => ℓ (Q x)
  let dφ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ := fun x => fderiv ℝ φ x (e k)
  have hφc : Continuous φ := hφ.continuous
  have hfc (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∈ tsupport φ) :
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) f x :=
    ℓ.contDiff.contDiffAt.comp x
      (hQ x (Metric.ball_subset_closedBall (hφV hx)))
  have hdφc : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : Function.support dφ ⊆ tsupport φ := by
    intro x hx
    by_contra hxt
    have hn : (tsupport φ)ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hxt
    have he : φ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hn] with y hy
      by_contra hy0
      exact hy (subset_closure hy0)
    have hd : fderiv ℝ φ x = 0 := by
      calc
        fderiv ℝ φ x =
            fderiv ℝ (fun _ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 => (0 : ℝ)) x :=
          he.fderiv_eq (𝕜 := ℝ)
        _ = 0 := fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : ℝ)
    exact hx (by simp only [dφ, hd, ContinuousLinearMap.zero_apply])
  have hdφts : tsupport dφ ⊆ tsupport φ :=
    closure_minimal hdφs isClosed_closure
  have hdφcompact : HasCompactSupport dφ :=
    hsφ.of_isClosed_subset isClosed_closure hdφts
  have hdfg : Integrable (fun x => fderiv ℝ f x (e k) * φ x) volume :=
    kphi_smooth_compact_mul_integrable
      (fun x => fderiv ℝ f x (e k)) φ hφc hsφ
      (fun x hx => ((hfc x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have hfdg : Integrable (fun x => f x * fderiv ℝ φ x (e k)) volume :=
    kphi_smooth_compact_mul_integrable f dφ hdφc hdφcompact
      (fun x hx => (hfc x (hdφts hx)).continuousAt)
  have hfg : Integrable (fun x => f x * φ x) volume :=
    kphi_smooth_compact_mul_integrable f φ hφc hsφ
      (fun x hx => (hfc x hx).continuousAt)
  have hibp :
      (∫ x, f x * fderiv ℝ φ x (e k) ∂(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3)) =
        -(∫ x, fderiv ℝ f x (e k) * φ x ∂(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3)) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hdfg hfdg hfg
      (fun x hx => (hfc x hx).differentiableAt (by simp))
      (fun x _ => hφ.contDiffAt.differentiableAt (by simp))
  have hφzero (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∉ V) : φ x = 0 := by
    by_contra hx0
    exact hx (hφV (subset_closure hx0))
  have hdφzero (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∉ V) : dφ x = 0 := by
    by_contra hx0
    exact hx (hφV (hdφs hx0))
  have hrestrict (g : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (hg0 : ∀ x ∉ V, g x = 0) :
      (∫ x in V, g x ∂(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3)) = ∫ x, g x ∂(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) := by
    rw [← integral_indicator hVmeas]
    congr 1
    funext x
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hg0 x hx]
  rw [← hrestrict (fun x => f x * fderiv ℝ φ x (e k))
      (fun x hx => by rw [show fderiv ℝ φ x (e k) = 0 from hdφzero x hx, mul_zero]),
    ← hrestrict (fun x => fderiv ℝ f x (e k) * φ x)
      (fun x hx => by rw [hφzero x hx, mul_zero])] at hibp
  have hdfAE :
      (fun x => fderiv ℝ f x (e k))
        =ᵐ[(volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3).restrict V] (fun x => ℓ (a k x)) := by
    filter_upwards [hDa k, ae_restrict_mem hVmeas] with x hxD hxV
    have hqd : DifferentiableAt ℝ Q x :=
      (hQ x (Metric.ball_subset_closedBall hxV)).differentiableAt (by simp)
    have hd :
        fderiv ℝ
            (fun y : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 => ℓ (Q y)) x =
          ℓ.comp (fderiv ℝ Q x) := by
      simpa only [Function.comp_def] using
        (ℓ.hasFDerivAt.comp x hqd.hasFDerivAt).fderiv
    change fderiv ℝ
      (fun y : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 => ℓ (Q y)) x (e k) = ℓ (a k x)
    calc
      _ = (ℓ.comp (fderiv ℝ Q x)) (e k) :=
        congrArg
          (fun L : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 →L[ℝ] ℝ => L (e k)) hd
      _ = ℓ ((fderiv ℝ Q x) (e k)) := rfl
      _ = ℓ (a k x) := congrArg ℓ hxD
  change (∫ x in V, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂volume) =
    -(∫ x in V, inner ℝ (a k x) v * φ x ∂volume)
  calc
    (∫ x in V, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂volume) =
        ∫ x in V, f x * fderiv ℝ φ x (e k) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by simp only [f, ℓ, innerSL_apply_apply,
        real_inner_comm])
    _ = -(∫ x in V, fderiv ℝ f x (e k) * φ x ∂volume) := hibp
    _ = -(∫ x in V, inner ℝ (a k x) v * φ x ∂volume) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hdfAE] with x hx
      rw [hx]
      simp only [ℓ, innerSL_apply_apply, real_inner_comm]


-- The two exact qualified Native selections use Batteries supported access.
open private kphiNativePsi_contMDiffAt
  kphiNativeCenteredPatch_subset_domain
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_LOCAL_DERIVATIVE\n"

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary derivative is derived from the native section equation and
    actual reconstruction; it is not supplied as a provider assumption. -/
private theorem kphi_smooth_canonical_primitive_coordinates
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (Router r : ℝ) (hrR : r < Router)
    (hpatch : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) Router ⊆ kphiNativeCenteredPatch K z0 p0)
    (Bclosed : complementOriginalClosedOneForms K A hA) (NB : NativeField K)
    (hphysical : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      toActual ((NB p).2 v) = Bclosed.val p v) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let P0 := actualComplementReferencePaths K b
    let ρ := complementFlatHolonomy K A hA hAr hflat b
    let α := (complementClosedReconstruction K A hA hAr hflat b P0).symm Bclosed
    let ai := kphiNativePatchIndex K p0
    let Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2 := fun x =>
      toActual.symm (complementPrimitiveFunction K b P0 ρ ai α.val.toFun
        (kphiNativePsi K z0 p0 x))
    (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r,
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) Q x) ∧
    (∀ (k : Fin 3) (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3), x ∈ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r →
      fderiv ℝ Q x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) =
        kphiNativeCoefficients K z0 A hA hreg hflat b p0 NB k x) := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let ρ := complementFlatHolonomy K A hA hAr hflat b
  let C0 := complementSimplyConnectedOpenCover K
  let Z0 := adjointBundleCore C0 P0 ρ
  let α := (complementClosedReconstruction K A hA hAr hflat b P0).symm Bclosed
  let αraw : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ]
      (complementAdjointBundleCore K b P0 ρ).Fiber p := α.val.toFun
  let t0 : Complement K → Complement K → su2 :=
    fun i => complementPrimitiveFunction K b P0 ρ i αraw
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai := kphiNativePatchIndex K p0
  let ψ := kphiNativePsi K z0 p0
  let Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2 := fun x => toActual.symm (t0 ai (ψ x))
  have hform (i : Complement K) :=
    complementCoordinateForm_contDiffOn_of_smoothHom K b P0 ρ
      αraw α.val.contMDiff_toFun i
  have hclosed (i : Complement K) :=
    complementNativeClosed_coordinateSymmetry K b P0 ρ αraw
      (complementCoordinateForm_contDiffOn_of_smoothHom K b P0 ρ αraw α.val.contMDiff_toFun)
      ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp))
      (complementClosedOneForm_native_closed K b P0 ρ α) i
  have ht (i : Complement K) (p : Complement K) (hp : p ∈ C0.baseSet i) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (t0 i) p :=
    complementPrimitiveFunction_contMDiffAt K b P0 ρ i αraw
      (hform i) (hclosed i) hp
  have hT0 (i j : Complement K) (p : Complement K) (v : su2) :
      Z0.coordChange i j p v = adjointLinear ((G0 j p)⁻¹ * G0 i p) v := by
    simpa only [G0, complementTransportedFrame] using
      (chosen_frame_transition_exact K A hA hAr hflat b C0 i j p).2.2 v
  have ht_deriv (i : Complement K) (p : Complement K) (hp : p ∈ C0.baseSet i)
      (v : TangentSpace (𝓡 3) p) :
      mvfderiv (𝓡 3) (t0 i) p v =
        adjointLinear (G0 i p)⁻¹ (Bclosed.val p v) := by
    have hsec := complementPrimitiveSection_covariantDerivative K b P0 ρ i αraw
      ((hform i).differentiableOn (by simp)) (hclosed i) hp
    change coreChartConnection (𝓡 3) Z0 (sectionFromCoordinate Z0 i (t0 i)) p =
      αraw p at hsec
    rw [coreChartConnection_fromCoordinate (𝓡 3) Z0
      (fun j k p hp => adjointTransition_eventually_eq C0 P0 ρ j k hp)
      i (t0 i) hp ((ht i p hp).mdifferentiableAt (by simp))] at hsec
    have hsecv : @Eq su2
        (Z0.coordChange i (Z0.indexAt p) p
          (mvfderiv (𝓡 3) (t0 i) p v))
        (αraw p v) := by
      have hv := DFunLike.congr_fun hsec v
      change @Eq su2
        (Z0.coordChange i (Z0.indexAt p) p
          (mvfderiv (𝓡 3) (t0 i) p v))
        (αraw p v) at hv
      exact hv
    have hround : @Eq su2
        (Z0.coordChange (Z0.indexAt p) i p
          (Z0.coordChange i (Z0.indexAt p) p
            (mvfderiv (𝓡 3) (t0 i) p v)))
        (mvfderiv (𝓡 3) (t0 i) p v) :=
      (Z0.coordChange_comp i (Z0.indexAt p) i p
        ⟨⟨hp, Z0.mem_baseSet_at p⟩, hp⟩
        (mvfderiv (𝓡 3) (t0 i) p v)).trans
          (Z0.coordChange_self i p hp (mvfderiv (𝓡 3) (t0 i) p v))
    have hcoord : @Eq su2
        (mvfderiv (𝓡 3) (t0 i) p v)
        (Z0.coordChange (Z0.indexAt p) i p (αraw p v)) :=
      hround.symm.trans
        (congrArg
          (fun w : su2 => Z0.coordChange (Z0.indexAt p) i p w)
          hsecv)
    have hrec : adjointLinear (G0 (C0.indexAt p) p) (αraw p v) =
        Bclosed.val p v := by
      change (complementClosedReconstruction K A hA hAr hflat b P0 α).val p v =
        Bclosed.val p v
      exact congrArg (fun β : complementOriginalClosedOneForms K A hA => β.val p v)
        ((complementClosedReconstruction K A hA hAr hflat b P0).apply_symm_apply Bclosed)
    have hαp : αraw p v =
        adjointLinear (G0 (C0.indexAt p) p)⁻¹ (Bclosed.val p v) := by
      rw [← hrec, adjointLinear_inv_apply_cancel]
    calc
      mvfderiv (𝓡 3) (t0 i) p v =
          Z0.coordChange (C0.indexAt p) i p (αraw p v) := hcoord
      _ = adjointLinear ((G0 i p)⁻¹ * G0 (C0.indexAt p) p)
          (adjointLinear (G0 (C0.indexAt p) p)⁻¹ (Bclosed.val p v)) := by
        rw [hT0, hαp]
      _ = adjointLinear (G0 i p)⁻¹ (Bclosed.val p v) := by
        rw [← Module.End.mul_apply, ← adjointLinear_mul]
        exact congrArg (fun g : SU2 => adjointLinear g (Bclosed.val p v)) (by group)
  have hxpatch (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r) :
      x ∈ kphiNativeCenteredPatch K z0 p0 :=
    hpatch (Metric.closedBall_subset_closedBall hrR.le hx)
  have hψU (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
      ψ x ∈ C0.baseSet ai :=
    ((kphi_fixed_native_coordinate_facts K z0 p0).2.2.2 x hx).2
  have hψd (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∈ kphiNativeCenteredPatch K z0 p0) :
      ContMDiffAt 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (𝓡 3) ∞ ψ x :=
    kphiNativePsi_contMDiffAt K z0 p0 x
      (kphiNativeCenteredPatch_subset_domain K z0 p0 hx)
  have hQ (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (hx : x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r) :
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) Q x := by
    have hp := hxpatch x hx
    exact (toActual.symm.toContinuousLinearMap.contMDiffAt.comp x
      ((ht ai (ψ x) (hψU x hp)).comp x (hψd x hp))).contDiffAt
  change (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r,
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) Q x) ∧ _
  refine ⟨hQ, ?_⟩
  intro k x hx
  have hp := hxpatch x (Metric.ball_subset_closedBall hx)
  let v := mfderiv 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (𝓡 3) ψ x
    ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
  have hraw := (ht ai (ψ x) (hψU x hp)).comp x (hψd x hp)
  have hdRaw_point (w : NativeR3) :
      @Eq su2
        (fderiv ℝ (fun y => t0 ai (ψ y)) x w)
        (mvfderiv (𝓡 3) (t0 ai) (ψ x)
          (mfderiv 𝓘(ℝ, NativeR3) (𝓡 3) ψ x w)) := by
    -- Apply the genuine manifold chain rule only after transporting w to the
    -- tangent space of the normed source. No CLM with native target dictionary
    -- is equated to a CLM constructed under the normed target dictionary.
    have hc := mvfderiv_comp_apply x
      ((ht ai (ψ x) (hψU x hp)).mdifferentiableAt (by simp))
      ((hψd x hp).mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
    change @Eq su2
      (mvfderiv 𝓘(ℝ, NativeR3) (fun y => t0 ai (ψ y)) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
      (mvfderiv (𝓡 3) (t0 ai) (ψ x)
        (mfderiv 𝓘(ℝ, NativeR3) (𝓡 3) ψ x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))) at hc
    have hflatPoint : @Eq su2
        (mvfderiv 𝓘(ℝ, NativeR3) (fun y => t0 ai (ψ y)) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (fderiv ℝ (fun y => t0 ai (ψ y)) x w) := by
      rw [mvfderiv_eq_fderiv]
      change
        fderiv ℝ (fun y => t0 ai (ψ y)) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
          fderiv ℝ (fun y => t0 ai (ψ y)) x w
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hpoint := hflatPoint.symm.trans hc
    -- fromTangentSpace.symm has identity underlying function; this is only
    -- pointwise definitional transport, not an assertion equating CLM types.
    change @Eq su2
      (fderiv ℝ (fun y => t0 ai (ψ y)) x w)
      (mvfderiv (𝓡 3) (t0 ai) (ψ x)
        (mfderiv 𝓘(ℝ, NativeR3) (𝓡 3) ψ x w)) at hpoint
    exact hpoint
  have hdQ := (toActual.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hraw.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hdQpoint := congrArg
    (fun L => L ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) hdQ
  change
    fderiv ℝ (fun y => toActual.symm (t0 ai (ψ y))) x
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) =
      toActual.symm (fderiv ℝ (fun y => t0 ai (ψ y)) x
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
    at hdQpoint
  change fderiv ℝ (fun y => toActual.symm (t0 ai (ψ y))) x
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) = _
  rw [hdQpoint,
    hdRaw_point ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)]
  change toActual.symm (mvfderiv (𝓡 3) (t0 ai) (ψ x) v) = _
  rw [ht_deriv ai (ψ x) (hψU x hp) v]
  rw [← hphysical (ψ x) v]
  have hJinv (g : SU2) (w : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2) :
      toActual ((cp134WeakGauge g).symm w) = adjointLinear g⁻¹ (toActual w) := by
    have he := congrArg (adjointLinear g⁻¹)
      (cp134WeakGauge_toActual g ((cp134WeakGauge g).symm w))
    rw [LinearIsometryEquiv.apply_symm_apply, adjointLinear_inv_apply_cancel] at he
    exact he.symm
  apply toActual.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change adjointLinear (G0 ai (ψ x))⁻¹ (toActual ((NB (ψ x)).2 v)) =
    toActual (kphiNativeCoefficients K z0 A hA hreg hflat b p0 NB k x)
  rw [kphiNativeCoefficients, dif_pos hp]
  exact (hJinv (G0 ai (ψ x)) ((NB (ψ x)).2 v)).symm

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_CANONICAL_COORDS\n"

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem cc_smooth_fixed_cover_family
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hframe : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (Bclosed : complementOriginalClosedOneForms K A hA)
    (NB : NativeField K) (hNB : NativeMemL2 K nu z0 NB)
    (hphysical : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      toActual ((NB p).2 v) = Bclosed.val p v) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let Z := adjointBundleCore D P0 rho
    ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2,
      (∀ i : S, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB) (Q i)) ∧
      ∃ qhat : S → Complement K → su2,
        (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
          (fun p => toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
            (Q i (kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
        ∃ hshift : ∀ i j : S, IsLocallyConstant
            (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
              primitiveShift Z qhat i j x.val),
          complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0
            ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) =
          groupCohomology.H1π (adjointRep rho)
            (primitiveMonodromyCocycle D P0 rho qhat hshift) := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let ρ := complementFlatHolonomy K A hA hAr hflat b
  let C0 := complementSimplyConnectedOpenCover K
  let Z0 := adjointBundleCore C0 P0 ρ
  let ZD := adjointBundleCore D P0 ρ
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  let α := (complementClosedReconstruction K A hA hAr hflat b P0).symm Bclosed
  let q0 : Complement K → Complement K → su2 :=
    fun i => complementPrimitiveFunction K b P0 ρ i α.val.toFun
  let Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2 := fun i x =>
    toActual.symm (q0 (ai i) (kphiNativePsi K z0 i.val x))
  let qhat : S → Complement K → su2 :=
    fun i p => adjointLinear (Bframe i) (q0 (ai i) p)
  have hg := hgeom
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry] at hg
  obtain ⟨hScount, hRadius, hEach, htranslation, hfinite⟩ := hg
  have hf :
      (∀ i : S, D.baseSet i ⊆ C0.baseSet (ai i)) ∧
      (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
        G0 (ai i) p = R i p * Bframe i) ∧
      (∀ (i j : S) (p : Complement K),
        representationTransition D P0 ρ i j p = (R j p)⁻¹ * R i p ∧
        ZD.coordChange i j p =
          (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
        ∀ v : su2, ZD.coordChange i j p v =
          adjointLinear ((R j p)⁻¹ * R i p) v) := hframe
  obtain ⟨hsub, hG, hTDall⟩ := hf
  have hT0 (i j : Complement K) (p : Complement K) (v : su2) :
      Z0.coordChange i j p v = adjointLinear ((G0 j p)⁻¹ * G0 i p) v := by
    simpa only [G0, complementTransportedFrame] using
      (chosen_frame_transition_exact K A hA hAr hflat b C0 i j p).2.2 v
  have htransfer (i j : S) (p : Complement K)
      (hp : p ∈ D.baseSet i ∩ D.baseSet j) (v : su2) :
      adjointLinear (Bframe j)⁻¹ (ZD.coordChange i j p v) =
        Z0.coordChange (ai i) (ai j) p (adjointLinear (Bframe i)⁻¹ v) := by
    rw [(hTDall i j p).2.2 v, hT0]
    change
      (adjointLinear (Bframe j)⁻¹ *
        adjointLinear ((R j p)⁻¹ * R i p)) v =
      (adjointLinear ((G0 (ai j) p)⁻¹ * G0 (ai i) p) *
        adjointLinear (Bframe i)⁻¹) v
    rw [← adjointLinear_mul, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g v) (by
      rw [hG i p hp.1, hG j p hp.2]
      group)
  have h0 : ∀ i j : Complement K, IsLocallyConstant
      (fun x : ↥(C0.baseSet i ∩ C0.baseSet j) =>
        primitiveShift Z0 q0 i j x.val) := by
    intro i j
    exact complementClosedOneForm_shift K b P0 ρ α i j
  have hshift_formula (i j : S) (p : Complement K)
      (hp : p ∈ D.baseSet i ∩ D.baseSet j) :
      primitiveShift ZD qhat i j p =
        adjointLinear (Bframe j) (primitiveShift Z0 q0 (ai i) (ai j) p) := by
    have hinj : Function.Injective (adjointLinear (Bframe j)⁻¹) := by
      intro x y hxy
      have he := congrArg (adjointLinear (Bframe j)) hxy
      simpa only [adjointLinear_apply_inv_cancel] using he
    apply hinj
    simp only [primitiveShift, qhat, map_sub, adjointLinear_inv_apply_cancel]
    rw [htransfer i j p hp, adjointLinear_inv_apply_cancel]
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(ZD.baseSet i ∩ ZD.baseSet j) =>
        primitiveShift ZD qhat i j x.val) := by
    intro i j
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let inc : ↥(D.baseSet i ∩ D.baseSet j) →
        ↥(C0.baseSet (ai i) ∩ C0.baseSet (ai j)) :=
      fun y => ⟨y.val, ⟨hsub i y.property.1, hsub j y.property.2⟩⟩
    have hinc : Continuous inc :=
      continuous_subtype_val.subtype_mk
        (fun y => ⟨hsub i y.property.1, hsub j y.property.2⟩)
    have he := (IsLocallyConstant.iff_eventually_eq _).mp
      (h0 (ai i) (ai j)) (inc x)
    have hnear := hinc.continuousAt.tendsto.eventually he
    filter_upwards [hnear] with y hy
    rw [hshift_formula i j y.val y.property, hshift_formula i j x.val x.property]
    exact congrArg (adjointLinear (Bframe j)) hy
  have hbase (v : su2) :
      Z0.coordChange (ai (D.indexAt b)) (C0.indexAt b) b
          (adjointLinear (Bframe (D.indexAt b))⁻¹
            (adjointLinear (show SU2 from representationBaseFrame D P0 ρ) v)) =
        adjointLinear (show SU2 from representationBaseFrame C0 P0 ρ) v := by
    have hSD : (show SU2 from representationBaseFrame D P0 ρ) =
        (R (D.indexAt b) b)⁻¹ := rfl
    have hS0 : (show SU2 from representationBaseFrame C0 P0 ρ) =
        (G0 (C0.indexAt b) b)⁻¹ := rfl
    rw [hT0, hSD, hS0]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply,
      ← adjointLinear_mul, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g v) (by
      rw [hG (D.indexAt b) b (D.mem_baseSet_at b)]
      group)
  have hcomparison :
      groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle D P0 ρ qhat hshift) =
        groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle C0 P0 ρ q0 h0) :=
    kphi_smooth_chosen_cover_H1 D C0 P0 ρ ai hsub Bframe qhat q0
      hshift h0 (fun i p _ => rfl) htransfer hbase

  have hWeak : ∀ i : S, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive (Rgeom i.val / 2)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB) (Q i) := by
    intro i
    have hri : Rgeom i.val / 2 < Rgeom i.val := (hEach i).2.1
    have hcoords := kphi_smooth_canonical_primitive_coordinates
      K z0 A hA hreg hflat b i.val (Rgeom i.val) (Rgeom i.val / 2)
      hri (hRadius i.val).2 Bclosed NB hphysical
    apply kphi_smooth_local_derivative_weak (Rgeom i.val / 2) (Q i)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB) hcoords.1
    intro k
    have hBmeas : MeasurableSet
        (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2)) :=
      Metric.isOpen_ball.measurableSet
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    exact hcoords.2 k x hx

  have hqhatAE : ∀ i : S,
      qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => toActual
          (kphiNativeGaugeAction (Bframe i : Matrix2)
            (Q i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [ae_restrict_mem (D.isOpen_baseSet i).measurableSet] with p hp
    change adjointLinear (Bframe i) (q0 (ai i) p) =
      toActual (cp134WeakGauge (Bframe i)
        (toActual.symm (q0 (ai i)
          (kphiNativePsi K z0 i.val (kphiNativeCenteredCoordinates K z0 i.val p)))))
    rw [(kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1 p,
      cp134WeakGauge_toActual, ContinuousLinearEquiv.apply_symm_apply]

  refine ⟨Q, hWeak, qhat, hqhatAE, hshift, ?_⟩
  calc
    complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0
        ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) =
      groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle C0 P0 ρ q0 h0) := by
      change
        groupCohomology.H1π (adjointRep ρ)
          (complementClosedFormCocycle K b P0 ρ α) =
        groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle C0 P0 ρ q0 h0)
      rfl
    _ = groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle D P0 ρ qhat hshift) := hcomparison.symm



run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_FIXED_COVER_FAMILY\n"

#n6cc_no_info in
/-- Exact C-SMOOTH-FAMILY for the canonical pure native realization of B. -/
theorem actual_smooth_fixed_cover_family :
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D →
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe →
    ∀ B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA,
      let NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p =>
        (0, _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm.toContinuousLinearMap.comp (B.val p))
      ∀ hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB,
      let P0 := actualComplementReferencePaths K b
      let rho := complementFlatHolonomy K A hA hAr hflat b
      let Z := adjointBundleCore D P0 rho
      let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive (Rgeom i.val / 2)
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
            K z0 A hA hreg hflat b i.val NB) (Q i)) ∧
        ∃ qhat : S → Complement K → su2,
          (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
            (fun p => J
              (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
                (Bframe i : Matrix2)
                (Q i
                  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
                    K z0 i.val p))))) ∧
          ∃ hshift : ∀ i j : S, IsLocallyConstant
              (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
                _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveShift Z qhat i j x.val),
            _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalDeRhamToGroupH1
              K A hA hAr hflat b P0 ((_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms K A hA hAr).mkQ B) =
            groupCohomology.H1π (adjointRep rho)
              (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveMonodromyCocycle
                D P0 rho qhat hshift)
 := by
  intro K nu hnu z0 A hA hreg hflat b
  dsimp only
  intro Rgeom S D Bframe hgeometry hframes Bclosed hNB
  let NB : NativeField K := fun p =>
    (0, toActual.symm.toContinuousLinearMap.comp (Bclosed.val p))
  have hphysical (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      toActual ((NB p).2 v) = Bclosed.val p v := by
    change toActual (toActual.symm (Bclosed.val p v)) = Bclosed.val p v
    exact ContinuousLinearEquiv.apply_symm_apply toActual _
  exact cc_smooth_fixed_cover_family K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe hgeometry hframes Bclosed NB hNB hphysical

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_PUBLIC_SMOOTH_FAMILY\n"

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem kphi_actual_class_smooth_realizes
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
    (hframe : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
    (u : (minimalHessian K hnu z0 A hA hreg).ker)
    (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq)
    (hglobal : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b
      Rgeom S Nq hNq (u : H K nu))
    (Bclosed : complementOriginalClosedOneForms K A hA)
    (NB : NativeField K) (hNB : NativeMemL2 K nu z0 NB)
    (hphysical : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
        ((NB p).2 v) = Bclosed.val p v)
    (hlift : toH K nu z0 NB hNB =
      (u : H K nu) -
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
          K nu (u : H K nu)) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
      (u : H K nu) ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed)
:= by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let ρ := complementFlatHolonomy K A hA hAr hflat b
  let C0 := complementSimplyConnectedOpenCover K
  let Z0 := adjointBundleCore C0 P0 ρ
  let ZD := adjointBundleCore D P0 ρ
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  let α := (complementClosedReconstruction K A hA hAr hflat b P0).symm Bclosed
  let q0 : Complement K → Complement K → su2 :=
    fun i => complementPrimitiveFunction K b P0 ρ i α.val.toFun
  let Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2 := fun i x =>
    toActual.symm (q0 (ai i) (kphiNativePsi K z0 i.val x))
  let qhat : S → Complement K → su2 :=
    fun i p => adjointLinear (Bframe i) (q0 (ai i) p)
  have hg := hgeom
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry] at hg
  obtain ⟨hScount, hRadius, hEach, htranslation, hfinite⟩ := hg
  have hf :
      (∀ i : S, D.baseSet i ⊆ C0.baseSet (ai i)) ∧
      (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
        G0 (ai i) p = R i p * Bframe i) ∧
      (∀ (i j : S) (p : Complement K),
        representationTransition D P0 ρ i j p = (R j p)⁻¹ * R i p ∧
        ZD.coordChange i j p =
          (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
        ∀ v : su2, ZD.coordChange i j p v =
          adjointLinear ((R j p)⁻¹ * R i p) v) := hframe
  obtain ⟨hsub, hG, hTDall⟩ := hf
  have hT0 (i j : Complement K) (p : Complement K) (v : su2) :
      Z0.coordChange i j p v = adjointLinear ((G0 j p)⁻¹ * G0 i p) v := by
    simpa only [G0, complementTransportedFrame] using
      (chosen_frame_transition_exact K A hA hAr hflat b C0 i j p).2.2 v
  have htransfer (i j : S) (p : Complement K)
      (hp : p ∈ D.baseSet i ∩ D.baseSet j) (v : su2) :
      adjointLinear (Bframe j)⁻¹ (ZD.coordChange i j p v) =
        Z0.coordChange (ai i) (ai j) p (adjointLinear (Bframe i)⁻¹ v) := by
    rw [(hTDall i j p).2.2 v, hT0]
    change
      (adjointLinear (Bframe j)⁻¹ *
        adjointLinear ((R j p)⁻¹ * R i p)) v =
      (adjointLinear ((G0 (ai j) p)⁻¹ * G0 (ai i) p) *
        adjointLinear (Bframe i)⁻¹) v
    rw [← adjointLinear_mul, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g v) (by
      rw [hG i p hp.1, hG j p hp.2]
      group)
  have h0 : ∀ i j : Complement K, IsLocallyConstant
      (fun x : ↥(C0.baseSet i ∩ C0.baseSet j) =>
        primitiveShift Z0 q0 i j x.val) := by
    intro i j
    exact complementClosedOneForm_shift K b P0 ρ α i j
  have hshift_formula (i j : S) (p : Complement K)
      (hp : p ∈ D.baseSet i ∩ D.baseSet j) :
      primitiveShift ZD qhat i j p =
        adjointLinear (Bframe j) (primitiveShift Z0 q0 (ai i) (ai j) p) := by
    have hinj : Function.Injective (adjointLinear (Bframe j)⁻¹) := by
      intro x y hxy
      have he := congrArg (adjointLinear (Bframe j)) hxy
      simpa only [adjointLinear_apply_inv_cancel] using he
    apply hinj
    simp only [primitiveShift, qhat, map_sub, adjointLinear_inv_apply_cancel]
    rw [htransfer i j p hp, adjointLinear_inv_apply_cancel]
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(ZD.baseSet i ∩ ZD.baseSet j) =>
        primitiveShift ZD qhat i j x.val) := by
    intro i j
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let inc : ↥(D.baseSet i ∩ D.baseSet j) →
        ↥(C0.baseSet (ai i) ∩ C0.baseSet (ai j)) :=
      fun y => ⟨y.val, ⟨hsub i y.property.1, hsub j y.property.2⟩⟩
    have hinc : Continuous inc :=
      continuous_subtype_val.subtype_mk
        (fun y => ⟨hsub i y.property.1, hsub j y.property.2⟩)
    have he := (IsLocallyConstant.iff_eventually_eq _).mp
      (h0 (ai i) (ai j)) (inc x)
    have hnear := hinc.continuousAt.tendsto.eventually he
    filter_upwards [hnear] with y hy
    rw [hshift_formula i j y.val y.property, hshift_formula i j x.val x.property]
    exact congrArg (adjointLinear (Bframe j)) hy
  have hbase (v : su2) :
      Z0.coordChange (ai (D.indexAt b)) (C0.indexAt b) b
          (adjointLinear (Bframe (D.indexAt b))⁻¹
            (adjointLinear (show SU2 from representationBaseFrame D P0 ρ) v)) =
        adjointLinear (show SU2 from representationBaseFrame C0 P0 ρ) v := by
    have hSD : (show SU2 from representationBaseFrame D P0 ρ) =
        (R (D.indexAt b) b)⁻¹ := rfl
    have hS0 : (show SU2 from representationBaseFrame C0 P0 ρ) =
        (G0 (C0.indexAt b) b)⁻¹ := rfl
    rw [hT0, hSD, hS0]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply,
      ← adjointLinear_mul, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g v) (by
      rw [hG (D.indexAt b) b (D.mem_baseSet_at b)]
      group)
  have hcomparison :
      groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle D P0 ρ qhat hshift) =
        groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle C0 P0 ρ q0 h0) :=
    kphi_smooth_chosen_cover_H1 D C0 P0 ρ ai hsub Bframe qhat q0
      hshift h0 (fun i p _ => rfl) htransfer hbase
  have hRep : toH K nu z0 Nq hNq =
      (u : H K nu) -
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
          K nu (u : H K nu) := hglobal.1
  have hNBq : ∀ᵐ p ∂patchedConeMeasure K nu, NB p = Nq p :=
    (toH_eq_iff K (ne_of_gt hnu) z0 NB Nq hNB hNq).mp (hlift.trans hRep.symm)
  have hWeak : ∀ i : S, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive (Rgeom i.val / 2)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i) := by
    intro i
    have hri : Rgeom i.val / 2 < Rgeom i.val := (hEach i).2.1
    have hcoords := kphi_smooth_canonical_primitive_coordinates
      K z0 A hA hreg hflat b i.val (Rgeom i.val) (Rgeom i.val / 2)
      hri (hRadius i.val).2 Bclosed NB hphysical
    change
      (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2),
        ContDiffAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) (Q i) x) ∧
      (∀ (k : Fin 3) (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3), x ∈ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2) →
        fderiv ℝ (Q i) x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) =
          kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB k x) at hcoords
    have hsmall : Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2) ⊆
        kphiNativeCenteredPatch K z0 i.val := by
      intro x hx
      apply (hRadius i.val).2
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hri.le hx)
    have hBmeas : MeasurableSet
        (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2)) :=
      Metric.isOpen_ball.measurableSet
    have hcoeff := kphi_f4_native_coefficients_congr_ae
      K hnu z0 A hA hreg hflat b i.val
      (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (Rgeom i.val / 2)) hBmeas
      hsmall NB Nq hNBq
    apply kphi_smooth_local_derivative_weak (Rgeom i.val / 2) (Q i)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) hcoords.1
    intro k
    filter_upwards [hcoeff k, ae_restrict_mem hBmeas] with x hx hxball
    exact (hcoords.2 k x hxball).trans hx
  have hqhatAE : ∀ i : S,
      qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => toActual
          (kphiNativeGaugeAction (Bframe i : Matrix2)
            (Q i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [ae_restrict_mem (D.isOpen_baseSet i).measurableSet] with p hp
    change adjointLinear (Bframe i) (q0 (ai i) p) =
      toActual (cp134WeakGauge (Bframe i)
        (toActual.symm (q0 (ai i)
          (kphiNativePsi K z0 i.val (kphiNativeCenteredCoordinates K z0 i.val p)))))
    rw [(kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1 p,
      cp134WeakGauge_toActual, ContinuousLinearEquiv.apply_symm_apply]
  change _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
    (u : H K nu) ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed)
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes]
  refine ⟨Nq, hNq, hglobal, Q, hWeak, ?_, qhat, hqhatAE, hshift, ?_⟩
  · intro hfalse
    cases hfalse
  · calc
      complementOriginalDeRhamToGroupH1 K A hA hAr hflat b P0
          ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) =
        groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle C0 P0 ρ q0 h0) := by
        change
          groupCohomology.H1π (adjointRep ρ)
            (complementClosedFormCocycle K b P0 ρ α) =
          groupCohomology.H1π (adjointRep ρ)
            (primitiveMonodromyCocycle C0 P0 ρ q0 h0)
        rfl
      _ = groupCohomology.H1π (adjointRep ρ)
          (primitiveMonodromyCocycle D P0 ρ qhat hshift) := hcomparison.symm

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_SMOOTH_REALIZES\n"

#n6cc_no_info in
theorem actual_original_forward_class : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.closedForwardClassGoal := by
  classical
  unfold _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.closedForwardClassGoal
  intro K nu hnu z0 A hA hreg hflat b
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
    K hnu z0 A hA hreg
  let C := ComplementOriginalNativeDeRhamH1 K A hA hAr
  obtain ⟨Rgeom, S, D, hcount, hR, hD, htranslate, hfinite⟩ :=
    kphi_fixed_geometry_cover K z0
  have hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D :=
    ⟨hcount, hR, hD, htranslate, hfinite⟩
  let a : S → Complement K := fun i =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val
  have hsub (i : S) : D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (a i) := by
    have hinnerOuter :
        D.baseSet i ⊆
          kphiNativeCenteredCoordinates K z0 i.val ⁻¹'
            Metric.ball (0 : NativeWL1R3) (Rgeom i.val) :=
      (hD i).2.2.2.2.1
    have hclosed :
        (kphiNativeCenteredCoordinates K z0 i.val ⁻¹'
          Metric.closedBall (0 : NativeWL1R3) (Rgeom i.val)) ⊆
          (complementSimplyConnectedOpenCover K).baseSet
            ((complementSimplyConnectedOpenCover K).indexAt i.val) :=
      (hD i).2.2.2.2.2.2.2.2.1
    intro p hp
    have hball :
        kphiNativeCenteredCoordinates K z0 i.val p ∈
          Metric.ball (0 : NativeWL1R3) (Rgeom i.val) :=
      hinnerOuter hp
    have hclosedBall :
        kphiNativeCenteredCoordinates K z0 i.val p ∈
          Metric.closedBall (0 : NativeWL1R3) (Rgeom i.val) :=
      Metric.ball_subset_closedBall hball
    change p ∈ (complementSimplyConnectedOpenCover K).baseSet
      ((complementSimplyConnectedOpenCover K).indexAt i.val)
    exact hclosed hclosedBall
  have hconstants := native_to_chosen_frame_constant_on_patch
    K A hA hAr hflat b D a hsub
  dsimp only at hconstants
  choose Bframe hBframe using hconstants
  have hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe := by
    dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames]
    refine ⟨hsub, hBframe, ?_⟩
    exact chosen_frame_transition_exact K A hA hAr hflat b D
  have htotal (u : T.ker) : ∃ c : C,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c :=
    kphi_actual_class_normalized_total K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u
  have forget_mean
      (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu)
      (c : C) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe u c →
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe u c := by
    intro hc
    rcases hc with ⟨Nq, hNq, hglobal, Q, hQ, hmean, qhat, hAE, hshift, hclass⟩
    refine ⟨Nq, hNq, hglobal, Q, hQ, ?_, qhat, hAE, hshift, hclass⟩
    intro hfalse
    cases hfalse
  let f : T.ker → C := fun u => Classical.choose (htotal u)
  have hf (u : T.ker) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (f u) :=
    Classical.choose_spec (htotal u)
  have hfany (u : T.ker) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (f u) :=
    forget_mean _ _ (hf u)
  have hf_add (u v : T.ker) : f (u + v) = f u + f v := by
    have hc := kphi_actual_class_any_combination K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u v (f u) (f v) (1 : ℝ) (1 : ℝ)
      (hfany u) (hfany v)
    have hsum : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
        ((u + v : T.ker) : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu)
        (f u + f v) := by
      simpa only [one_smul, Submodule.coe_add] using hc
    exact (kphi_actual_class_any_unique K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes (u + v) (f u + f v) (f (u + v))
      hsum (hfany (u + v))).symm
  have hf_smul (r : ℝ) (u : T.ker) : f (r • u) = r • f u := by
    have hc := kphi_actual_class_any_combination K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u (0 : T.ker) (f u) (f 0) r (0 : ℝ)
      (hfany u) (hfany 0)
    have hscaled : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
        ((r • u : T.ker) : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu)
        (r • f u) := by
      simpa only [zero_smul, add_zero, Submodule.coe_smul] using hc
    exact (kphi_actual_class_any_unique K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes (r • u) (r • f u) (f (r • u))
      hscaled (hfany (r • u))).symm
  let L : T.ker →ₗ[ℝ] C :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  unfold _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.forwardClassGoal
  dsimp only
  refine ⟨Rgeom, S, D, hgeometry, Bframe, hframes, L, ?_, ?_, ?_, ?_⟩
  · intro u
    exact hf u
  · intro u c hc
    exact kphi_actual_class_any_unique K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u c (L u)
      (forget_mean _ _ hc) (hfany u)
  · intro u c hc
    exact kphi_actual_class_any_unique K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u c (L u) hc (hfany u)
  · intro u B NB hNB hphysical hlift
    rcases hf u with ⟨Nq, hNq, hglobal, hrest⟩
    have hB := kphi_actual_class_smooth_realizes K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u Nq hNq hglobal B NB hNB hphysical hlift
    exact (kphi_actual_class_any_unique K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes u
      ((complementOriginalExactOneForms K A hA hAr).mkQ B) (L u) hB (hfany u)).symm

end SmoothAndForwardConstruction

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_ORIGINAL_FORWARD\n"


/-! END connected draft integration: compat/SMOOTH_FORWARD.lean.txt -/

/-! BEGIN connected draft integration: compat/PHYSICAL_SAME_CLASS.lean.txt -/

/- DRAFT ONLY. Complete physical-weak same-original-class proof.
Insert after SMOOTH_FORWARD and PHYSICAL_LOCAL_AND_NATIVE_SUB plus Geometry/AE.
No minimal scalar graph bridge, no raw cocycle equality, no new provider.
-/

section GivenPhysicalSameClass

open private kphiNativeSU2_matrix_unitary
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

open private cp140_step4_inverseGauge_eq_symm
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarLocalization


#n6cc_no_info in
private theorem cc_toActual_symmGauge (g : SU2) (v : HilbertSU2) :
    toActual ((cp134WeakGauge g).symm v) = adjointLinear (g⁻¹) (toActual v) := by
  have h := congrArg (adjointLinear (g⁻¹))
    (cp134WeakGauge_toActual g ((cp134WeakGauge g).symm v))
  rw [LinearIsometryEquiv.apply_symm_apply, adjointLinear_inv_apply_cancel] at h
  exact h.symm

#n6cc_no_info in
private def ccC6FullRawTypeShared : Prop :=
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
let Expected_cp133_ActualFixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop := (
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
let Expected_cp133_ActualWeakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop := (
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
let Expected_cp133_ActualGlobalNativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop := (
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
let Expected_cp133_ActualFixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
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
let Expected_cp133_Realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  fun c =>
    ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
      (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
      Expected_cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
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
let Expected_cp133_ActualForwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D ∧
    ∃ Bframe : S → SU2,
      Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe ∧
      ∃ L : T.ker →ₗ[ℝ]
          _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
let Expected_cp133_ClosedActualForwardClassGoal : Prop := (
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
    Expected_cp133_ActualForwardClassGoal K hnu z0 A hA hreg hflat b
)
let CR3 : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
let CHS : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
let ExpectedWeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 Σ Q : S → CR3 → CHS,
  { qhat : S → Complement K → su2 //
   (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
   (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
    (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
     (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
   (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
    primitiveShift Z qhat i j x.val)) }
let ExpectedFamilyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : ExpectedWeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
  (groupCohomology.H1π (adjointRep rho)
   (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))
let ExpectedGlobalLocalPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → CHS) : Prop :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
 ∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
  (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
 ((complementTransportedFrame K A hA hAr hflat b
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
 (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D →
    Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe →
    ∀ L : T.ker →ₗ[ℝ]
      _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
      (
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
      ) →
    ∀ (u : T.ker)
      (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA),
      let NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p =>
        (0, _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm.toContinuousLinearMap.comp (B.val p))
      ∀ (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB)
        (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        let Nxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p => (xi p, 0)
        ∀ hNxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nxi,
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_actual_scalar_weak_gradient
            K hnu z0 A hA hAr
            (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nxi hNxi)
            (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB -
              ((u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
                _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                  K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu))) →
          L u = (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms K A hA hAr).mkQ B

#n6cc_no_info in
private theorem ccC6FullRawTypeShared_value_rfl :
  ccC6FullRawTypeShared = (
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
let Expected_cp133_ActualFixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop := (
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
let Expected_cp133_ActualWeakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop := (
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
let Expected_cp133_ActualGlobalNativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop := (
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
let Expected_cp133_ActualFixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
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
let Expected_cp133_Realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  fun c =>
    ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
      (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
      Expected_cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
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
let Expected_cp133_ActualForwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D ∧
    ∃ Bframe : S → SU2,
      Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe ∧
      ∃ L : T.ker →ₗ[ℝ]
          _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
let Expected_cp133_ClosedActualForwardClassGoal : Prop := (
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
    Expected_cp133_ActualForwardClassGoal K hnu z0 A hA hreg hflat b
)
let CR3 : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
let CHS : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
let ExpectedWeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 Σ Q : S → CR3 → CHS,
  { qhat : S → Complement K → su2 //
   (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
   (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
    (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
     (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
   (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
    primitiveShift Z qhat i j x.val)) }
let ExpectedFamilyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : ExpectedWeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
  (groupCohomology.H1π (adjointRep rho)
   (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))
let ExpectedGlobalLocalPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → CHS) : Prop :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
 ∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
  (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
 ((complementTransportedFrame K A hA hAr hflat b
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
 (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D →
    Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe →
    ∀ L : T.ker →ₗ[ℝ]
      _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
      (
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
      ) →
    ∀ (u : T.ker)
      (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA),
      let NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p =>
        (0, _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm.toContinuousLinearMap.comp (B.val p))
      ∀ (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB)
        (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        let Nxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p => (xi p, 0)
        ∀ hNxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nxi,
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_actual_scalar_weak_gradient
            K hnu z0 A hA hAr
            (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nxi hNxi)
            (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB -
              ((u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
                _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                  K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu))) →
          L u = (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms K A hA hAr).mkQ B
  ) := rfl

#n6cc_no_info in
theorem actual_weak_exact_correction_preserves_original_class :
  ccC6FullRawTypeShared := by
  unfold ccC6FullRawTypeShared
  dsimp only

  intro K nu hnu z0 A hA hreg hflat b
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := minimalHessian K hnu z0 A hA hreg
  intro Rgeom S D Bframe hgeom hframe L hL u Bclosed hNB xi hNxi hweak
  let NB : NativeField K := fun p =>
    (0, toActual.symm.toContinuousLinearMap.comp (Bclosed.val p))
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  have hg := hgeom
  obtain ⟨hScount, hRadius, hEach, htranslation, hfinite⟩ := hg
  have hf :
      (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (ai i)) ∧
      (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
        G0 (ai i) p = R i p * Bframe i) ∧
      (∀ (i j : S) (p : Complement K),
        representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
        Z.coordChange i j p =
          (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
        ∀ v : su2, Z.coordChange i j p v =
          adjointLinear ((R j p)⁻¹ * R i p) v) := hframe
  obtain ⟨hsub, hG, hTDall⟩ := hf
  rcases hL.1 u with ⟨Nq, hNq, hglobal, hrest⟩
  have hRep : toH K nu z0 Nq hNq =
      (u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu) := hglobal.1
  rcases hweak with ⟨f, a, hfL2, haL2, hfH, haH, hphysical⟩
  let Neta : NativeField K :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_native_oneform K a
  let Ndiff : NativeField K := NB - Nq
  have hNdiff : NativeMemL2 K nu z0 Ndiff := cc_nativeMemL2_sub K nu z0 hNB hNq
  have hDiffH : toH K nu z0 Ndiff hNdiff =
      toH K nu z0 NB hNB -
        ((u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu)) := by
    calc
      toH K nu z0 Ndiff hNdiff = toH K nu z0 NB hNB - toH K nu z0 Nq hNq :=
        cc_toH_sub K nu z0 NB Nq hNB hNq
      _ = toH K nu z0 NB hNB -
          ((u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu)) := by rw [hRep]
  have hNetaEq : ∀ᵐ p ∂patchedConeMeasure K nu, Neta p = Ndiff p :=
    (toH_eq_iff K hnu.ne' z0 Neta Ndiff haL2 hNdiff).mp (haH.trans hDiffH.symm)
  have hphysicalDiff :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
        K hnu z0 A hA hAr f (fun p => (Ndiff p).2) := by
    intro test
    have hIntegral :
        (∫ p, coloredCometric K nu z0 p (Neta p).2 (test.val.2 p)
          ∂patchedConeMeasure K nu) =
        (∫ p, coloredCometric K nu z0 p (Ndiff p).2 (test.val.2 p)
          ∂patchedConeMeasure K nu) := by
      apply integral_congr_ae
      filter_upwards [hNetaEq] with p hp
      have hpOne : (Neta p).2 = (Ndiff p).2 :=
        congrArg (fun n : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.ExtendedFiber K p => n.2) hp
      exact congrArg
        (fun a : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeOneForm K p =>
          coloredCometric K nu z0 p a (test.val.2 p)) hpOne
    exact (hphysical test).trans (congrArg (fun t : ℝ => -t) hIntegral)
  have hNBphysical (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      toActual ((NB p).2 v) = Bclosed.val p v := by
    change toActual (toActual.symm (Bclosed.val p v)) = Bclosed.val p v
    exact ContinuousLinearEquiv.apply_symm_apply toActual _
  obtain ⟨QB, hQB, qhatB, hAEB, hshiftB, hclassB⟩ :=
    cc_smooth_fixed_cover_family K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeom hframe Bclosed NB hNB hNBphysical
  let Xi : S → NativeWL1R3 → NativeWL1HSU2 := fun i x =>
    kphiNativeGaugeAction ((G0 (ai i) (kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
      (f (kphiNativePsi K z0 i.val x))
  have hXi (i : S) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
        (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Ndiff) (Xi i) :=
    cc_physical_local_weak_primitive K hnu z0 A hA hreg hAr hflat b i.val
      (Rgeom i.val) (hRadius i.val).1 (hRadius i.val).2 f hfL2 Ndiff hNdiff hphysicalDiff
  let Qh : S → NativeWL1R3 → NativeWL1HSU2 := fun i x => QB i x - Xi i x
  have hQh (i : S) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
        (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Qh i) := by
    let aB := kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB
    let aD := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Ndiff
    let aQ := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq
    have haB := cc_coefficients_memLp_inner K hnu z0 A hA hreg hflat b i.val
      (Rgeom i.val) (hRadius i.val).1 (hRadius i.val).2 NB hNB
    have haD := cc_coefficients_memLp_inner K hnu z0 A hA hreg hflat b i.val
      (Rgeom i.val) (hRadius i.val).1 (hRadius i.val).2 Ndiff hNdiff
    have hc := cp134_weak_primitive_combination (Rgeom i.val / 2) (hEach i).1
      (1 : ℝ) (-1 : ℝ) aB aD (QB i) (Xi i) (hQB i) (hXi i) haB haD
    have heqA : (fun k x => (1 : ℝ) • aB k x + (-1 : ℝ) • aD k x) = aQ := by
      funext k x
      dsimp only [aB, aD, aQ, Ndiff]
      rw [cc_coefficients_sub]
      simp only [one_smul, neg_one_smul]
      abel
    have heqQ : (fun x => (1 : ℝ) • QB i x + (-1 : ℝ) • Xi i x) = Qh i := by
      funext x
      simp only [Qh, one_smul, neg_one_smul, sub_eq_add_neg]
    rw [heqA, heqQ] at hc
    exact hc
  let s : S → Complement K → su2 := fun i p =>
    adjointLinear ((R i p)⁻¹) (toActual (f p))
  have hsTransition (i j : S) (p : Complement K) :
      s j p = Z.coordChange i j p (s i p) := by
    rw [(hTDall i j p).2.2]
    change adjointLinear ((R j p)⁻¹) (toActual (f p)) =
      adjointLinear ((R j p)⁻¹ * R i p)
        (adjointLinear ((R i p)⁻¹) (toActual (f p)))
    rw [← Module.End.mul_apply, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g (toActual (f p))) (by group)
  have hsEq (i : S) (p : Complement K) (hp : p ∈ D.baseSet i) :
      s i p = toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
        (Xi i (kphiNativeCenteredCoordinates K z0 i.val p))) := by
    dsimp only [Xi]
    rw [(kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1 p]
    have hu := kphiNativeSU2_matrix_unitary (G0 (ai i) p)
    rw [cp140_step4_inverseGauge_eq_symm _ hu.1 hu.2]
    change s i p = toActual (cp134WeakGauge (Bframe i)
      ((cp134WeakGauge (G0 (ai i) p)).symm (f p)))
    rw [cp134WeakGauge_cancel_apply (R i p) (Bframe i) (G0 (ai i) p) (hG i p hp)]
    exact (cc_toActual_symmGauge (R i p) (f p)).symm
  let qhatH : S → Complement K → su2 := fun i p => qhatB i p - s i p
  have hShiftEq (i j : S) (p : Complement K) :
      primitiveShift Z qhatH i j p = primitiveShift Z qhatB i j p := by
    change (qhatB j p - s j p) - Z.coordChange i j p (qhatB i p - s i p) =
      qhatB j p - Z.coordChange i j p (qhatB i p)
    rw [map_sub, hsTransition i j p]
    abel
  have hshiftH : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatH i j x.val) := by
    intro i j
    have heq : (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatH i j x.val) =
        (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatB i j x.val) :=
      funext (fun x => hShiftEq i j x.val)
    rw [heq]
    exact hshiftB i j
  have hAEH : ∀ i : S,
      qhatH i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
          (Qh i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [hAEB i, ae_restrict_mem (D.isOpen_baseSet i).measurableSet] with p hp hpUi
    change qhatB i p - s i p = toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
      (QB i (kphiNativeCenteredCoordinates K z0 i.val p) -
        Xi i (kphiNativeCenteredCoordinates K z0 i.val p)))
    rw [hp, hsEq i p hpUi, map_sub, map_sub]
  have hH1Eq :
      groupCohomology.H1π (adjointRep rho) (primitiveMonodromyCocycle D P0 rho qhatH hshiftH) =
      groupCohomology.H1π (adjointRep rho) (primitiveMonodromyCocycle D P0 rho qhatB hshiftB) := by
    apply kphi_primitiveMonodromyH1_eq_of_localConstants D P0 rho qhatH qhatB hshiftH hshiftB
      (fun _ _ => 0)
    · intro i
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro x
      exact Filter.Eventually.of_forall (fun _ => rfl)
    · intro i j p hp
      change primitiveShift Z qhatH i j p - primitiveShift Z qhatB i j p =
        (0 : su2) - Z.coordChange i j p (0 : su2)
      rw [hShiftEq]
      simp only [sub_self, map_zero]
  have hFalse :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false
        K nu z0 A hA hreg hflat b Rgeom S D Bframe (u : H K nu)
        ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) := by
    refine ⟨Nq, hNq, hglobal, Qh, hQh, ?_, qhatH, hAEH, hshiftH, ?_⟩
    · intro hfalse
      cases hfalse
    · exact hclassB.trans hH1Eq.symm
  exact (hL.2.2.1 u ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) hFalse).symm

end GivenPhysicalSameClass

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_WEAK_SAME_CLASS\n"


/-! END connected draft integration: compat/PHYSICAL_SAME_CLASS.lean.txt -/

/-! BEGIN connected draft integration: glue_measure/GLOBAL_AESM_SNIPPET.lean.txt -/

/-
DRAFT TEXT ONLY. No parser, Native Lean, probe, registration, audit, or goal tool.
Insert inside namespace
  KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction
with the same open/context declarations as the existing constructor.
Required imports if absent:
  KnotHolonomy.ProofExecution20261021.Task0608KernelClassesR1
  Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
  Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
  Mathlib.MeasureTheory.Measure.WithDensity
  Batteries.Tactic.OpenPrivate
The actual public Data namespace remains Task0608KernelClasses (logical import R1).
-/

open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.ProofExecution20261021.Task0608KernelClasses

-- These four exact names only; no source-only LOCAL theorem is opened or consumed.
open private kphiNativeCenteredCoordinates_measurable
  kphiNativeCenteredPatch_subset_domain
  cp127_patchedMeasure_map_centered_nativeDensity
  kphiNativeGaugeAction_local_contMDiffAt
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

#n6cc_no_info in
/-- Pull a usual Euclidean AE measurable primitive through the actual centered
coordinate map. Only absolute continuity in this direction is needed. -/
private theorem n6cc_centeredCoordinates_quasiMeasurePreserving
    (K : Representative) (nu : ℝ) (z0 : Circle) (p0 : Complement K)
    (B : Set NativeWL1R3) (hB : MeasurableSet B)
    (hpatch : B ⊆ kphiNativeCenteredPatch K z0 p0) :
    Measure.QuasiMeasurePreserving
      (kphiNativeCenteredCoordinates K z0 p0)
      ((patchedConeMeasure K nu).restrict
        ((kphiNativeCenteredCoordinates K z0 p0) ⁻¹' B))
      ((volume : Measure NativeWL1R3).restrict B) := by
  let chi := kphiNativeCenteredCoordinates K z0 p0
  let psi := kphiNativePsi K z0 p0
  let muV := (patchedConeMeasure K nu).restrict (chi ⁻¹' B)
  let muB := (volume : Measure NativeWL1R3).restrict B
  have hchi : Measurable chi :=
    kphiNativeCenteredCoordinates_measurable K z0 p0
  have hBOmega : B ⊆ kphiNativeCenteredDomain K z0 p0 :=
    hpatch.trans (kphiNativeCenteredPatch_subset_domain K z0 p0)
  obtain ⟨c, hc, hmap0⟩ :=
    cp127_patchedMeasure_map_centered_nativeDensity K nu z0 p0
  let density : NativeWL1R3 → ℝ≥0∞ := fun x =>
    (c : ℝ≥0∞) * ENNReal.ofReal
      (nativeConeCoordinateDensity K nu z0 (psi x))
  have hmap : Measure.map chi muV = muB.withDensity density := by
    calc
      Measure.map chi muV =
          (Measure.map chi (patchedConeMeasure K nu)).restrict B :=
        (Measure.restrict_map hchi hB).symm
      _ = ((volume : Measure NativeWL1R3).withDensity density).restrict B := by
        rw [hmap0, Measure.restrict_restrict_of_subset hBOmega]
      _ = muB.withDensity density := restrict_withDensity hB density
  refine ⟨hchi, ?_⟩
  rw [hmap]
  exact withDensity_absolutelyContinuous muB density

#n6cc_no_info in
/-- A local jointly continuous actual gauge family can be applied to a merely
AE strongly measurable coefficient. The measurable extension is a proof device;
no weak primitive is asserted continuous. -/
private theorem n6cc_aestronglyMeasurable_of_local_gauge_family
    {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (mu : Measure X) (s : Set X) (hs : MeasurableSet s)
    (q : X → V) (hq : AEStronglyMeasurable q (mu.restrict s))
    (Gamma : X × V → V) (hGamma : ContinuousOn Gamma (s ×ˢ Set.univ))
    (f : X → V)
    (hAE : f =ᵐ[mu.restrict s] (fun p => Gamma (p, q p))) :
    AEStronglyMeasurable f (mu.restrict s) := by
  classical
  let omega : Set (X × V) := s ×ˢ Set.univ
  let GammaExt : X × V → V := omega.piecewise Gamma (fun _ => 0)
  have hOmega : MeasurableSet omega := hs.prod MeasurableSet.univ
  have hExt : Measurable GammaExt :=
    hGamma.measurable_piecewise continuous_const.continuousOn hOmega
  have hPair : AEMeasurable (fun p : X => (p, q p)) (mu.restrict s) :=
    measurable_id.aemeasurable.prodMk hq.aemeasurable
  have hComp : AEStronglyMeasurable
      (fun p : X => GammaExt (p, q p)) (mu.restrict s) :=
    (hExt.comp_aemeasurable hPair).aestronglyMeasurable
  have hExtAE : (fun p : X => GammaExt (p, q p)) =ᵐ[mu.restrict s]
      (fun p => Gamma (p, q p)) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    have hpOmega : (p, q p) ∈ omega := ⟨hp, Set.mem_univ _⟩
    change omega.piecewise Gamma (fun _ : X × V => (0 : V)) (p, q p) = Gamma (p, q p)
    exact Set.piecewise_eq_of_mem omega Gamma (fun _ : X × V => (0 : V)) hpOmega
  exact (hComp.congr hExtAE).congr hAE.symm

#n6cc_no_info in
/-- Global measurability of the actual raw glued potential. The input hAE is the
already constructed SAME-family patch identity; it is not a class provider.
Every analytic/gauge measurability fact is derived here from actual Native Data. -/
private theorem n6cc_raw_potential_aestronglyMeasurable
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : fixedGeometry K z0 Rgeom S D)
    (Nq : NativeField K)
    (F : WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)
    (c : S → NativeWL1HSU2) (fRaw : Complement K → NativeWL1HSU2)
    (hAE : ∀ i : S,
      fRaw =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => kphiNativeGaugeAction
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b i.val p)
          (F.1 i (kphiNativeCenteredCoordinates K z0 i.val p) + c i))) :
    AEStronglyMeasurable fRaw (patchedConeMeasure K nu) := by
  classical
  borelize NativeWL1HSU2
  rcases hgeometry with ⟨hScount, hRadius, hEach, hTranslate, hFinite⟩
  letI : Countable S := hScount.to_subtype
  let mu : Measure (Complement K) := patchedConeMeasure K nu
  have hLocal (i : S) : AEStronglyMeasurable fRaw (mu.restrict (D.baseSet i)) := by
    let r : ℝ := Rgeom i.val / 2
    let chi := kphiNativeCenteredCoordinates K z0 i.val
    let muB : Measure NativeWL1R3 := volume.restrict (Metric.ball 0 r)
    have hi := hEach i
    dsimp only at hi
    rcases hi with ⟨hr, hrR, hShape, hCenter, hInnerOuter, hOuterOpen,
      hOuterSimply, hCompact, hClosedSub, hImage, hPsi, hLeft⟩
    have hB : MeasurableSet (Metric.ball (0 : NativeWL1R3) r) :=
      Metric.isOpen_ball.measurableSet
    have hBpatch : Metric.ball (0 : NativeWL1R3) r ⊆
        kphiNativeCenteredPatch K z0 i.val := by
      intro x hx
      apply (hRadius i.val).2
      exact Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrR.le) hx)
    have hchi : Measure.QuasiMeasurePreserving chi
        (mu.restrict (D.baseSet i)) muB := by
      rw [hShape]
      exact n6cc_centeredCoordinates_quasiMeasurePreserving
        K nu z0 i.val (Metric.ball 0 r) hB hBpatch
    have hQ : AEStronglyMeasurable (F.1 i) muB :=
      (F.2.property.1 i).1
    have hQplus : AEStronglyMeasurable (fun x => F.1 i x + c i) muB :=
      hQ.add aestronglyMeasurable_const
    have hPull : AEStronglyMeasurable
        (fun p => F.1 i (chi p) + c i) (mu.restrict (D.baseSet i)) := by
      simpa only [Function.comp_def] using hQplus.comp_quasiMeasurePreserving hchi
    have hSub : D.baseSet i ⊆
        (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K i.val) := by
      intro p hp
      have hpBall :
          kphiNativeCenteredCoordinates K z0 i.val p ∈
            Metric.ball (0 : NativeWL1R3) (Rgeom i.val) := hInnerOuter hp
      have hpClosed :
          kphiNativeCenteredCoordinates K z0 i.val p ∈
            Metric.closedBall (0 : NativeWL1R3) (Rgeom i.val) :=
        Metric.ball_subset_closedBall hpBall
      have hpNative : p ∈
          (complementSimplyConnectedOpenCover K).baseSet
            ((complementSimplyConnectedOpenCover K).indexAt i.val) :=
        hClosedSub hpClosed
      change p ∈
        (complementSimplyConnectedOpenCover K).baseSet
          ((complementSimplyConnectedOpenCover K).indexAt i.val)
      exact hpNative
    let Gamma : Complement K × NativeWL1HSU2 → NativeWL1HSU2 := fun q =>
      kphiNativeGaugeAction
        (kphiNativeLocalGaugeMatrix K A hA hreg hflat b i.val q.1) q.2
    have hGamma : ContinuousOn Gamma (D.baseSet i ×ˢ Set.univ) := by
      intro q hq
      exact (kphiNativeGaugeAction_local_contMDiffAt
        K A hA hreg hflat b i.val q.1 (hSub hq.1) q.2).continuousAt.continuousWithinAt
    exact n6cc_aestronglyMeasurable_of_local_gauge_family mu
      (D.baseSet i) (D.isOpen_baseSet i).measurableSet
      (fun p => F.1 i (chi p) + c i) hPull Gamma hGamma fRaw (hAE i)
  have hUnion : AEStronglyMeasurable fRaw
      (mu.restrict (⋃ i : S, D.baseSet i)) :=
    AEStronglyMeasurable.iUnion hLocal
  have hCover : (⋃ i : S, D.baseSet i) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨D.indexAt p, D.mem_baseSet_at p⟩
  simpa only [hCover, Measure.restrict_univ] using hUnion

/-! END connected draft integration: glue_measure/GLOBAL_AESM_SNIPPET.lean.txt -/

/-! BEGIN exact public wrappers, graph/physical sign, class choice Data -/

/- DRAFT ONLY. Insert in the parent-owned connected constructor namespace.
Exact sealed contracts are stored independently in REGISTRATION_TYPES.json.
No source-header splitting, Native execution or registration performed here. -/

section FixedPublicCoreWrappers

#n6cc_no_info in
theorem actual_local_weak_primitive :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (R r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
  0 < r → r < R →
  let μR : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) R)
  let μr : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r)
  let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  (∀ i : Fin 3,
    AEStronglyMeasurable (a i) μR ∧
      Integrable (fun x => ‖a i x‖ ^ 2) μR) →
  (∀ (i j : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) R →
    (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
      (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)) →
  ∃ u : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2,
    AEStronglyMeasurable u μr ∧
    Integrable (fun x => ‖u x‖ ^ 2) μr ∧
    _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean r u = 0 ∧
    ∀ (i : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) r →
      (∫ x, inner ℝ (u x) v * (fderiv ℝ φ x (e i)) ∂μr) =
        -(∫ x, inner ℝ (a i x) v * φ x ∂μr) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  exact local_weak_primitive

#n6cc_no_info in
theorem actual_local_rigidity :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (center : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (r : ℝ) (f : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
  0 < r →
  let μr : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := volume.restrict (Metric.ball center r)
  let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  AEStronglyMeasurable f μr →
  Integrable (fun x => ‖f x‖ ^ 2) μr →
  (∀ (i : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball center r →
    (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
  ∃ w : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2, f =ᵐ[μr] (fun _ => w) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  exact _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity.weak_gradient_zero_ae_constant_on_ball

#n6cc_no_info in
theorem actual_weakFamily_total :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq (toH K nu z0 Nq hNq) →
 Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu Nq hNq hNW
  exact cc_ae_family_total K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes Nq hNq hNW

#n6cc_no_info in
theorem actual_weakFamily_class_unique :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (N1 N2 : NativeField K)
 (hN1 : NativeMemL2 K nu z0 N1) (hN2 : NativeMemL2 K nu z0 N2)
 (F1 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N1) (F2 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N2),
 toH K nu z0 N1 hN1 = toH K nu z0 N2 hN2 →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N1 F1 = _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N2 F2 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu N1 N2 hN1 hN2 F1 F2 hSame
  exact cc_ae_weakFamily_class_unique K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes
    N1 N2 hN1 hN2 F1 F2 hSame

#n6cc_no_info in
theorem actual_weakFamily_class_linear :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (N1 N2 N3 : NativeField K)
 (hN1 : NativeMemL2 K nu z0 N1) (hN2 : NativeMemL2 K nu z0 N2) (hN3 : NativeMemL2 K nu z0 N3)
 (F1 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N1) (F2 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N2) (F3 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N3) (a0 b0 : ℝ),
 toH K nu z0 N3 hN3 = a0 • toH K nu z0 N1 hN1 + b0 • toH K nu z0 N2 hN2 →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N3 F3 = a0 • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N1 F1 + b0 • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N2 F2 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu N1 N2 N3 hN1 hN2 hN3 F1 F2 F3 a0 b0 hSame
  exact cc_ae_weakFamily_class_linear K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes
    N1 N2 N3 hN1 hN2 hN3 F1 F2 F3 a0 b0 hSame

#n6cc_no_info in
theorem actual_weakFamily_realizes :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq) (u : H K nu),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u →
 ∀ F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq,
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe u
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu Nq hNq u hNW F
  exact cc_ae_realizes_of_weakFamily false K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe u Nq hNq hNW F (by intro hfalse; cases hfalse)

#n6cc_no_info in
theorem actual_normalized_weakFamily_total :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (u : H K nu) (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u →
 ∃ F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq,
  (∀ i : S,
   _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
    (Rgeom i.val / 2) (F.1 i) = 0) ∧
  _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe u
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu u Nq hNq hNW
  exact cc_ae_normalized_family_of_nativeWitness K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes
    u Nq hNq hNW

#n6cc_no_info in
/-- Arbitrary weak-family choice, with no normalization claim. -/
noncomputable def classOfNative :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)),
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
fun K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq hF =>
  _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq (Classical.choice hF)

#n6cc_no_info in
theorem classOfNative_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
@classOfNative =
 (fun (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)) =>
  _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq (Classical.choice hF)) := rfl

end FixedPublicCoreWrappers

/- DRAFT ONLY; insert in existing Task0608KernelClassConstruction namespace,
after physical same-class helpers. Full type keeps the eight fixed dictionaries.
This is the authorized bounded reuse of the existing same-class algebra tail,
with frozenG graph→Xi as its localization supplier; no graph→physical reversal. -/
section GraphAndWeakExactZeroWrappers

open private cp140_step4_inverseGauge_eq_symm
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarLocalization

open private kphiNativeSU2_matrix_unitary
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

#n6cc_no_info in
theorem actual_graph_weak_correction_preserves_original_class :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D →
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe →
    ∀ L : T.ker →ₗ[ℝ]
      _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
      (
        (∀ u : T.ker,
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
      ) →
    ∀ (u : T.ker)
      (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA),
      let NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p =>
        (0, _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm.toContinuousLinearMap.comp (B.val p))
      ∀ (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB)
        (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        let Nxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p => (xi p, 0)
        ∀ hNxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nxi,
          (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nxi hNxi,
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
              _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
              _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB) ∈ T.graph →
          L u = (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms K A hA hAr).mkQ B
 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu hnu z0 A hA hreg hflat b
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := minimalHessian K hnu z0 A hA hreg
  intro Rgeom S D Bframe hgeom hframe L hL u Bclosed hNB xi hNxi hgraph
  let NB : NativeField K := fun p =>
    (0, toActual.symm.toContinuousLinearMap.comp (Bclosed.val p))
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  have hg := hgeom
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry] at hg
  obtain ⟨hScount, hRadius, hEach, htranslation, hfinite⟩ := hg
  have hf :
      (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (ai i)) ∧
      (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
        G0 (ai i) p = R i p * Bframe i) ∧
      (∀ (i j : S) (p : Complement K),
        representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
        Z.coordChange i j p =
          (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
        ∀ v : su2, Z.coordChange i j p v =
          adjointLinear ((R j p)⁻¹ * R i p) v) := hframe
  obtain ⟨hsub, hG, hTDall⟩ := hf
  rcases hL.1 u with ⟨Nq, hNq, hglobal, hrest⟩
  have hRep : toH K nu z0 Nq hNq =
      (u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu) := hglobal.1

  let Nxi : NativeField K := fun p => (xi p, 0)
  let Ndiff : NativeField K := NB - Nq
  have hNdiff : NativeMemL2 K nu z0 Ndiff := cc_nativeMemL2_sub K nu z0 hNB hNq
  have hDiffH : toH K nu z0 Ndiff hNdiff =
      toH K nu z0 NB hNB -
        ((u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu)) := by
    calc
      toH K nu z0 Ndiff hNdiff = toH K nu z0 NB hNB - toH K nu z0 Nq hNq :=
        cc_toH_sub K nu z0 NB Nq hNB hNq
      _ = toH K nu z0 NB hNB -
          ((u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu)) := by rw [hRep]
  have hGraphDiff :
      (toH K nu z0 Nxi hNxi, -(toH K nu z0 Ndiff hNdiff)) ∈ T.graph := by
    have hsign : -(toH K nu z0 Ndiff hNdiff) =
        (u : H K nu) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : H K nu) -
          toH K nu z0 NB hNB := by
      rw [hDiffH]
      abel
    rw [hsign]
    exact hgraph
  have hNBphysical (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      toActual ((NB p).2 v) = Bclosed.val p v := by
    change toActual (toActual.symm (Bclosed.val p v)) = Bclosed.val p v
    exact ContinuousLinearEquiv.apply_symm_apply toActual _
  obtain ⟨QB, hQB, qhatB, hAEB, hshiftB, hclassB⟩ :=
    cc_smooth_fixed_cover_family K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeom hframe Bclosed NB hNB hNBphysical
  let Xi : S → NativeWL1R3 → NativeWL1HSU2 := fun i x =>
    kphiNativeGaugeAction ((G0 (ai i) (kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
      (xi (kphiNativePsi K z0 i.val x))
  have hXi (i : S) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
        (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Ndiff) (Xi i) := by
    exact _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCohomologyComparison.kphi_original_scalar_graph_local_weak_gradient
      K hnu z0 A hA hreg hflat b i.val (Rgeom i.val)
      (hRadius i.val).1 (hRadius i.val).2 xi hNxi Ndiff hNdiff hGraphDiff
  let Qh : S → NativeWL1R3 → NativeWL1HSU2 := fun i x => QB i x - Xi i x
  have hQh (i : S) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
        (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Qh i) := by
    let aB := kphiNativeCoefficients K z0 A hA hreg hflat b i.val NB
    let aD := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Ndiff
    let aQ := kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq
    have haB := cc_coefficients_memLp_inner K hnu z0 A hA hreg hflat b i.val
      (Rgeom i.val) (hRadius i.val).1 (hRadius i.val).2 NB hNB
    have haD := cc_coefficients_memLp_inner K hnu z0 A hA hreg hflat b i.val
      (Rgeom i.val) (hRadius i.val).1 (hRadius i.val).2 Ndiff hNdiff
    have hc := cp134_weak_primitive_combination (Rgeom i.val / 2) (hEach i).1
      (1 : ℝ) (-1 : ℝ) aB aD (QB i) (Xi i) (hQB i) (hXi i) haB haD
    have heqA : (fun k x => (1 : ℝ) • aB k x + (-1 : ℝ) • aD k x) = aQ := by
      funext k x
      dsimp only [aB, aD, aQ, Ndiff]
      rw [cc_coefficients_sub]
      simp only [one_smul, neg_one_smul]
      abel
    have heqQ : (fun x => (1 : ℝ) • QB i x + (-1 : ℝ) • Xi i x) = Qh i := by
      funext x
      simp only [Qh, one_smul, neg_one_smul, sub_eq_add_neg]
    rw [heqA, heqQ] at hc
    exact hc
  let s : S → Complement K → su2 := fun i p =>
    adjointLinear ((R i p)⁻¹) (toActual (xi p))
  have hsTransition (i j : S) (p : Complement K) :
      s j p = Z.coordChange i j p (s i p) := by
    rw [(hTDall i j p).2.2]
    change adjointLinear ((R j p)⁻¹) (toActual (xi p)) =
      adjointLinear ((R j p)⁻¹ * R i p)
        (adjointLinear ((R i p)⁻¹) (toActual (xi p)))
    rw [← Module.End.mul_apply, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g (toActual (xi p))) (by group)
  have hsEq (i : S) (p : Complement K) (hp : p ∈ D.baseSet i) :
      s i p = toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
        (Xi i (kphiNativeCenteredCoordinates K z0 i.val p))) := by
    dsimp only [Xi]
    rw [(kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1 p]
    have hu := kphiNativeSU2_matrix_unitary (G0 (ai i) p)
    rw [cp140_step4_inverseGauge_eq_symm _ hu.1 hu.2]
    change s i p = toActual (cp134WeakGauge (Bframe i)
      ((cp134WeakGauge (G0 (ai i) p)).symm (xi p)))
    rw [cp134WeakGauge_cancel_apply (R i p) (Bframe i) (G0 (ai i) p) (hG i p hp)]
    exact (cc_toActual_symmGauge (R i p) (xi p)).symm
  let qhatH : S → Complement K → su2 := fun i p => qhatB i p - s i p
  have hShiftEq (i j : S) (p : Complement K) :
      primitiveShift Z qhatH i j p = primitiveShift Z qhatB i j p := by
    change (qhatB j p - s j p) - Z.coordChange i j p (qhatB i p - s i p) =
      qhatB j p - Z.coordChange i j p (qhatB i p)
    rw [map_sub, hsTransition i j p]
    abel
  have hshiftH : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatH i j x.val) := by
    intro i j
    have heq : (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatH i j x.val) =
        (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhatB i j x.val) :=
      funext (fun x => hShiftEq i j x.val)
    rw [heq]
    exact hshiftB i j
  have hAEH : ∀ i : S,
      qhatH i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
          (Qh i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [hAEB i, ae_restrict_mem (D.isOpen_baseSet i).measurableSet] with p hp hpUi
    change qhatB i p - s i p = toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
      (QB i (kphiNativeCenteredCoordinates K z0 i.val p) -
        Xi i (kphiNativeCenteredCoordinates K z0 i.val p)))
    rw [hp, hsEq i p hpUi, map_sub, map_sub]
  have hH1Eq :
      groupCohomology.H1π (adjointRep rho) (primitiveMonodromyCocycle D P0 rho qhatH hshiftH) =
      groupCohomology.H1π (adjointRep rho) (primitiveMonodromyCocycle D P0 rho qhatB hshiftB) := by
    apply kphi_primitiveMonodromyH1_eq_of_localConstants D P0 rho qhatH qhatB hshiftH hshiftB
      (fun _ _ => 0)
    · intro i
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro x
      exact Filter.Eventually.of_forall (fun _ => rfl)
    · intro i j p hp
      rw [hShiftEq]
      simp only [Z, sub_self, map_zero]
  have hFalse :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false
        K nu z0 A hA hreg hflat b Rgeom S D Bframe (u : H K nu)
        ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) := by
    refine ⟨Nq, hNq, hglobal, Qh, hQh, ?_, qhatH, hAEH, hshiftH, ?_⟩
    · intro hfalse
      cases hfalse
    · exact hclassB.trans hH1Eq.symm
  exact (hL.2.2.1 u ((complementOriginalExactOneForms K A hA hAr).mkQ Bclosed) hFalse).symm

/- Exact C-WEAK-EXACT-ZERO: build the family of one GIVEN physical f,
whose affine shifts are identically zero, then use class uniqueness. -/
#n6cc_no_info in
theorem actual_weak_exact_zero_class :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
 (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
 simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
  boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
let P0 := actualComplementReferencePaths K b
let rho := complementFlatHolonomy K A hA hAr hflat b
let Z := adjointBundleCore D P0 rho
∀ (f : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2) (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
 (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta)
 (F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta),
 (∀ᵐ p ∂patchedConeMeasure K nu, (Neta p).1 = 0) →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
 K hnu z0 A hA hAr f (fun p => (Neta p).2) →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta F = 0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  intro f hf Neta hNeta F hscalar0 hphysical
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  have hFrame := hframes
  dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames] at hFrame
  obtain ⟨hsub, hG, hTDall⟩ := hFrame
  let Xi : S → NativeWL1R3 → NativeWL1HSU2 := fun i x =>
    kphiNativeGaugeAction ((G0 (ai i) (kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
      (f (kphiNativePsi K z0 i.val x))
  have hLocal := cc_physical_global_localPotential K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe hgeometry hframes f hf Neta hNeta hphysical
  have hXi (i : S) :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.weakPrimitive
        (Rgeom i.val / 2)
        (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Neta) (Xi i) :=
    hLocal.2 i
  let qhat : S → Complement K → su2 := fun i p =>
    adjointLinear ((R i p)⁻¹) (toActual (f p))
  have hTransition (i j : S) (p : Complement K) :
      qhat j p = Z.coordChange i j p (qhat i p) := by
    rw [(hTDall i j p).2.2]
    change adjointLinear ((R j p)⁻¹) (toActual (f p)) =
      adjointLinear ((R j p)⁻¹ * R i p)
        (adjointLinear ((R i p)⁻¹) (toActual (f p)))
    rw [← Module.End.mul_apply, ← adjointLinear_mul]
    exact congrArg (fun g : SU2 => adjointLinear g (toActual (f p))) (by group)
  have hShiftZero (i j : S) (p : Complement K) :
      primitiveShift Z qhat i j p = 0 := by
    change qhat j p - Z.coordChange i j p (qhat i p) = 0
    rw [hTransition, sub_self]
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z qhat i j x.val) := by
    intro i j
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    exact Filter.Eventually.of_forall (fun y =>
      (hShiftZero i j y.val).trans (hShiftZero i j x.val).symm)
  have hGauge (i : S) (p : Complement K) (hp : p ∈ D.baseSet i) :
      qhat i p = toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
        (Xi i (kphiNativeCenteredCoordinates K z0 i.val p))) := by
    dsimp only [Xi]
    rw [(kphi_fixed_native_coordinate_facts K z0 i.val).2.2.1 p]
    have hu := kphiNativeSU2_matrix_unitary (G0 (ai i) p)
    rw [cp140_step4_inverseGauge_eq_symm _ hu.1 hu.2]
    change qhat i p = toActual (cp134WeakGauge (Bframe i)
      ((cp134WeakGauge (G0 (ai i) p)).symm (f p)))
    rw [cp134WeakGauge_cancel_apply (R i p) (Bframe i) (G0 (ai i) p) (hG i p hp)]
    exact (cc_toActual_symmGauge (R i p) (f p)).symm
  have hAE : ∀ i : S,
      qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => toActual (kphiNativeGaugeAction (Bframe i : Matrix2)
          (Xi i (kphiNativeCenteredCoordinates K z0 i.val p)))) := by
    intro i
    filter_upwards [ae_restrict_mem (D.isOpen_baseSet i).measurableSet] with p hp
    exact hGauge i p hp
  let F0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily
      K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta :=
    ⟨Xi, qhat, hXi, hAE, hshift⟩
  let Storsor := adjointPrimitiveCore D P0 rho qhat hshift
  let sigma : Complement K → Storsor.TotalSpace := fun p => ⟨p, ⟨(0 : su2)⟩⟩
  have hSigma_chart (i : S) (p : Complement K) (hp : p ∈ D.baseSet i) :
      ((Storsor.localTriv i (sigma p)).2).value = 0 := by
    change Z.coordChange (D.indexAt p) i p 0 -
      primitiveShift Z qhat (D.indexAt p) i p = 0
    rw [map_zero, hShiftZero, sub_self]
  have hSigma_continuous : Continuous sigma := by
    apply continuous_discreteCurve_of_local_germs Storsor sigma continuous_id
    intro p i hp
    change p ∈ D.baseSet i at hp
    filter_upwards [(D.isOpen_baseSet i).mem_nhds hp] with q hq
    apply DiscretePrimitiveFiber.ext
    rw [hSigma_chart i q hq, hSigma_chart i p hp]
  let sigmaC : C(Complement K, Storsor.TotalSpace) := ⟨sigma, hSigma_continuous⟩
  have hSigma_proj : Storsor.proj ∘ sigmaC = id := by
    funext p
    rfl
  have hH1zero :
      groupCohomology.H1π (adjointRep rho)
        (primitiveMonodromyCocycle D P0 rho qhat hshift) = 0 :=
    primitiveMonodromy_H1_zero_of_section D P0 rho qhat hshift sigmaC hSigma_proj
  let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  have hClassZero :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass
        K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta F0 = 0 := by
    change E.symm (groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho qhat hshift)) = 0
    rw [hH1zero]
    exact map_zero E.symm
  have hSame := cc_ae_weakFamily_class_unique K hnu z0 A hA hreg hflat b
    Rgeom S D Bframe hgeometry hframes Neta Neta hNeta hNeta F F0 rfl
  exact hSame.trans hClassZero

end GraphAndWeakExactZeroWrappers

/-! BEGIN connected constant/closed-input integration: ADD_CONSTANT_SNIPPET.lean.txt -/

/-!
Plaintext integration fragment only. Insert inside the single constructor namespace.
Public shared Data come from Task0608KernelClasses; aliases NativeR3/NativeHSU2
are the literal frozen Native carriers. No new public endpoint/provider is added.
No Lean parser, compiler, probe, registration or goal operation was run.
-/

open Set Function MeasureTheory Manifold
open KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
open scoped ContDiff InnerProductSpace ENNReal

#n6cc_no_info in
/-- Compact scalar tests have zero integral of every directional derivative.
The proof uses genuine public Haar-measure integration by parts, f=1 and g=phi. -/
private theorem cc_compact_test_directional_derivative_integral_zero
    (r : ℝ) (φ : NativeR3 → ℝ) (w : NativeR3)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hcompact : HasCompactSupport φ)
    (hsupport : tsupport φ ⊆ Metric.ball (0 : NativeR3) r) :
    (∫ x, fderiv ℝ φ x w ∂volume.restrict (Metric.ball (0 : NativeR3) r)) = 0 := by
  classical
  let d : NativeR3 → ℝ := fun x => fderiv ℝ φ x w
  have hdcont : Continuous d :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcompact : HasCompactSupport d := hcompact.fderiv_apply ℝ w
  have hdint : Integrable d (volume : Measure NativeR3) :=
    hdcont.integrable_of_hasCompactSupport hdcompact
  have hφint : Integrable φ (volume : Measure NativeR3) :=
    hφ.continuous.integrable_of_hasCompactSupport hcompact
  have hFDzero : Integrable (fun x : NativeR3 =>
      fderiv ℝ (fun _ : NativeR3 => (1 : ℝ)) x w * φ x) volume := by
    refine ⟨?_, ?_⟩
    · simpa only [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul] using
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : NativeR3 => (0 : ℝ)) volume)
    · rw [hasFiniteIntegral_iff_norm]
      simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul,
        norm_zero, ENNReal.ofReal_zero, lintegral_zero, ENNReal.zero_lt_top]
  have hDprod : Integrable (fun x : NativeR3 =>
      (1 : ℝ) * fderiv ℝ φ x w) volume := by
    simpa only [one_mul] using hdint
  have hφprod : Integrable (fun x : NativeR3 => (1 : ℝ) * φ x) volume := by
    simpa only [one_mul] using hφint
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure NativeR3))
    (f := fun _ : NativeR3 => (1 : ℝ)) (g := φ) (v := w)
    hFDzero hDprod hφprod
    (fun x _ => differentiableAt_const (c := (1 : ℝ)))
    (fun x _ => hφ.differentiable (by simp) x)
  have hglobal : (∫ x, d x ∂(volume : Measure NativeR3)) = 0 := by
    simpa only [d, one_mul, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      zero_mul, integral_zero, neg_zero] using hIBP
  have hdSupport : Function.support d ⊆ Metric.ball (0 : NativeR3) r :=
    (subset_tsupport d).trans
      ((tsupport_fderiv_apply_subset (f := φ) ℝ w).trans hsupport)
  have hzeroOutside : ∀ x : NativeR3,
      x ∉ Metric.ball (0 : NativeR3) r → d x = 0 := by
    intro x hx
    by_contra hdx
    exact hx (hdSupport hdx)
  change (∫ x in Metric.ball (0 : NativeR3) r, d x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutside]
  exact hglobal

#n6cc_no_info in
/-- Add a Hilbert-fiber constant to an unnormalized primitive on the actual ball. -/
private theorem cc_weakPrimitive_add_const
    (r : ℝ) (hr : 0 < r)
    (a : Fin 3 → NativeR3 → NativeHSU2)
    (Q : NativeR3 → NativeHSU2)
    (hQ : weakPrimitive r a Q) (c : NativeHSU2) :
    weakPrimitive r a (fun x => Q x + c) := by
  classical
  let μ : Measure NativeR3 := volume.restrict (Metric.ball (0 : NativeR3) r)
  let e : Fin 3 → NativeR3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  letI : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict (μ := (volume : Measure NativeR3))
      (s := Metric.ball (0 : NativeR3) r)).2 measure_ball_ne_top
  rcases hQ with ⟨hQm, hQsq, hQweak⟩
  have hQ2 : MemLp Q 2 μ :=
    (memLp_two_iff_integrable_sq_norm hQm).2 hQsq
  have hc2 : MemLp (fun _ : NativeR3 => c) 2 μ := memLp_const c
  have hsum2 : MemLp (fun x => Q x + c) 2 μ := hQ2.add hc2
  refine ⟨hsum2.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hsum2.aestronglyMeasurable).1 hsum2, ?_⟩
  intro k φ v hφ hcompact hsupport
  let dφ : NativeR3 → ℝ := fun x => fderiv ℝ φ x (e k)
  have hdcont : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcompact : HasCompactSupport dφ := hcompact.fderiv_apply ℝ (e k)
  have hd2 : MemLp dφ 2 μ := hdcont.memLp_of_hasCompactSupport hdcompact
  have hQD : Integrable (fun x => inner ℝ (Q x) v * dφ x) μ :=
    (hQ2.inner_const v).integrable_mul hd2
  have hcD : Integrable (fun x => inner ℝ c v * dφ x) μ :=
    (hc2.inner_const v).integrable_mul hd2
  have hdZero : (∫ x, dφ x ∂μ) = 0 :=
    cc_compact_test_directional_derivative_integral_zero
      r φ (e k) hφ hcompact hsupport
  have hcZero : (∫ x, inner ℝ c v * dφ x ∂μ) = 0 := by
    rw [integral_const_mul, hdZero, mul_zero]
  have hQid := hQweak k φ v hφ hcompact hsupport
  change (∫ x, inner ℝ (Q x + c) v * dφ x ∂μ) =
    -(∫ x, inner ℝ (a k x) v * φ x ∂μ)
  calc
    (∫ x, inner ℝ (Q x + c) v * dφ x ∂μ) =
        (∫ x, inner ℝ (Q x) v * dφ x ∂μ) +
          ∫ x, inner ℝ c v * dφ x ∂μ := by
      simp only [inner_add_left, add_mul]
      exact integral_add hQD hcD
    _ = -(∫ x, inner ℝ (a k x) v * φ x ∂μ) := by
      rw [hcZero, add_zero]
      exact hQid

#n6cc_no_info in
/-- AE replacement preserves every unnormalized weak-primitive field. -/
private theorem cc_weakPrimitive_congr_ae
    (r : ℝ) (a : Fin 3 → NativeR3 → NativeHSU2)
    (Q Q' : NativeR3 → NativeHSU2)
    (hQ : weakPrimitive r a Q)
    (hQQ' : Q' =ᵐ[volume.restrict (Metric.ball (0 : NativeR3) r)] Q) :
    weakPrimitive r a Q' := by
  rcases hQ with ⟨hQm, hQsq, hQweak⟩
  refine ⟨hQm.congr hQQ'.symm, hQsq.congr ?_, ?_⟩
  · exact hQQ'.symm.mono (fun x hx => by
      change ‖Q x‖ ^ 2 = ‖Q' x‖ ^ 2
      exact congrArg (fun z : NativeHSU2 => ‖z‖ ^ 2) hx)
  · intro k φ v hφ hcompact hsupport
    calc
      (∫ x, inner ℝ (Q' x) v *
          fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
          ∂volume.restrict (Metric.ball (0 : NativeR3) r)) =
        (∫ x, inner ℝ (Q x) v *
          fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
          ∂volume.restrict (Metric.ball (0 : NativeR3) r)) := by
            apply integral_congr_ae
            exact hQQ'.mono (fun x hx => by
              change inner ℝ (Q' x) v *
                  fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) =
                inner ℝ (Q x) v *
                  fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
              exact congrArg (fun z : NativeHSU2 => inner ℝ z v *
                fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) hx)
      _ = -(∫ x, inner ℝ (a k x) v * φ x
          ∂volume.restrict (Metric.ball (0 : NativeR3) r)) :=
        hQweak k φ v hφ hcompact hsupport

/-! BEGIN connected constant/closed-input integration: FRAMES_WRAPPER_SNIPPET.lean.txt -/

/- Plaintext only: insert after the private geometry/frame snippet in the
same constructor namespace. No additional Data/model or import is introduced. -/

universe uCCFrames

#n6cc_no_info in
theorem actual_native_to_chosen_frame_constant_on_patch
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K) {κ : Type uCCFrames}
    (D : SimplyConnectedOpenCover (Complement K) κ)
    (a : κ → Complement K)
    (hsub : ∀ i, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (a i)) :
    letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hreg hflat
    let Upar := complementParallelFrame K A hA hreg hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
    let P0 := actualComplementReferencePaths K b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    ∀ i : κ, ∃ B : SU2, ∀ x : Complement K, x ∈ D.baseSet i →
      complementTransportedFrame K A hA hreg hflat b (a i) x = R i x * B := by
  exact native_to_chosen_frame_constant_on_patch
    K A hA hreg hflat b D a hsub

/-! BEGIN connected constant/closed-input integration: NATIVE_COMMON_WRAPPER_SNIPPET.lean.txt -/


/- Exact sealed C-NATIVE-LOCAL-INPUT endpoint: no D or full fixedGeometry input. -/
#n6cc_no_info in
theorem actual_fixed_native_common_q :
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : kphiNativeCanonicalRegularity K A)
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K)
  (Rgeom : Complement K → ℝ)
  (hgeom : ∀ p : Complement K,
    0 < Rgeom p ∧ Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆
      kphiNativeCenteredPatch K z0 p)
  (S : Set (Complement K)),
  ∀ (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph),
  ∃ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
    toH K nu z0 Nq hNq =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
    (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
    (∀ c : S,
      let p := c.val
      let R := Rgeom p
      let a := kphiNativeCoefficients K z0 A hA hreg hflat b p Nq
      let μR : Measure NativeWL1R3 := volume.restrict (Metric.ball (0 : NativeWL1R3) R)
      let e : Fin 3 → NativeWL1R3 := fun i =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
      (∀ i : Fin 3, AEStronglyMeasurable (a i) μR ∧
        Integrable (fun x => ‖a i x‖ ^ 2) μR) ∧
      (∀ (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
        (∫ x, inner ℝ (a j x) v * fderiv ℝ φ x (e i) ∂μR) =
          (∫ x, inner ℝ (a i x) v * fderiv ℝ φ x (e j) ∂μR))) := by
  exact kphi_fixed_geometry_common_q

/-! BEGIN actual zero-class global local-potential construction -/

/-!
DRAFT ONLY — insert inside the existing single constructor namespace, after
GLOBAL_AESM_SNIPPET and ADD_CONSTANT_SNIPPET. No import changes are required:
PrimitiveCorrectionSection imports PrimitiveGlobalExactness, which imports
PrimitiveSectionGluing and PrimitiveMonodromyCohomology.

This fragment consumes the exact frozen R1 Data and the current constructor's
private gauge/coordinate helpers. It assumes neither continuity of Q nor of qhat.
Only the tagged correction-cover section is continuous. This file has not been
parsed, elaborated, compiled, probed, registered or adopted.
-/

section ZeroClassGlobalLocalPotential

open private kphiNativeSU2_matrix_unitary
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

open private cp140_step4_inverseGauge_eq_symm
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarLocalization

#n6cc_no_info in
private theorem cc_zero_inverseGauge_apply (g : SU2) (v : NativeWL1HSU2) :
    kphiNativeGaugeAction ((g : Matrix2)⁻¹) v =
      (cp134WeakGauge g).symm v := by
  have hu := kphiNativeSU2_matrix_unitary g
  exact cp140_step4_inverseGauge_eq_symm (g : Matrix2) hu.1 hu.2 v

#n6cc_no_info in
/-- Zero of the actual original class supplies a global measurable local weak
potential. No global L2 conclusion or minimal scalar-domain premise occurs. -/
theorem actual_class_zero_global_localPotential :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq) (F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F = 0 →
 ∃ f : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.localPotential K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq f := by
  dsimp only
  intro K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu Nq hNq F hclass
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  let G0 : Complement K → Complement K → SU2 :=
    complementTransportedFrame K A hA hAr hflat b
  let ai : S → Complement K := fun i => kphiNativePatchIndex K i.val
  let Q : S → NativeWL1R3 → NativeWL1HSU2 := F.1
  let q : S → Complement K → su2 := F.2.val
  have hQ (i : S) : weakPrimitive (Rgeom i.val / 2)
      (kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i) :=
    F.2.property.1 i
  have hPatch (i : S) : q i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
      (fun p => toActual (cp134WeakGauge (Bframe i)
        (Q i (kphiNativeCenteredCoordinates K z0 i.val p)))) :=
    F.2.property.2.1 i
  have hshift : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val) :=
    F.2.property.2.2
  have hlinear : ∀ i j : S, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val) :=
    adjointBundleCore_locallyConstant D P0 rho
  have hg := hgeometry
  dsimp only [fixedGeometry] at hg
  obtain ⟨hScount, hRadius, hEach, hTranslate, hFinite⟩ := hg
  have hInner (i : S) :
      0 < Rgeom i.val / 2 ∧ Rgeom i.val / 2 < Rgeom i.val ∧
      D.baseSet i = kphiNativeCenteredCoordinates K z0 i.val ⁻¹'
        Metric.ball (0 : NativeWL1R3) (Rgeom i.val / 2) ∧
      i.val ∈ D.baseSet i :=
    ⟨(hEach i).1, (hEach i).2.1, (hEach i).2.2.1, (hEach i).2.2.2.1⟩
  have hf :
      (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (ai i)) ∧
      (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
        G0 (ai i) p = R i p * Bframe i) ∧
      (∀ (i j : S) (p : Complement K),
        representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
        Z.coordChange i j p =
          (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
        ∀ v : su2, Z.coordChange i j p v =
          adjointLinear ((R j p)⁻¹ * R i p) v) := hframes
  obtain ⟨hsub, hG, hTDall⟩ := hf

  -- This is the actual deRham/group equivalence used by familyClass, not a
  -- replacement isomorphism. Its symm is injective and preserves zero.
  let E := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  have hclassExpanded :
      E.symm (groupCohomology.H1π (adjointRep rho)
        (primitiveMonodromyCocycle D P0 rho q hshift)) = 0 := by
    simpa only [familyClass, E, P0, rho, q, hAr] using hclass
  have hzero : groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho q hshift) = 0 := by
    apply E.symm.injective
    simpa only [map_zero] using hclassExpanded
  obtain ⟨s, hs⟩ := primitiveCover_section_of_H1_zero D P0 rho q hshift hzero
  let T := adjointPrimitiveCore D P0 rho q hshift
  let c : Complement K → DiscretePrimitiveFiber su2 := fun p =>
    ⟨discreteBundleValue T (s p)⟩
  have hc : Continuous (fun p => (⟨p, c p⟩ : T.TotalSpace)) := by
    have he : (fun p => (⟨p, c p⟩ : T.TotalSpace)) = s :=
      funext (discreteSection_reconstruct T s hs)
    rw [he]
    exact s.continuous
  let t : S → Complement K → su2 := fun i p =>
    ((T.localTriv i (⟨p, c p⟩ : T.TotalSpace)).2).value
  have htLC (i : S) : IsLocallyConstant (fun p : D.baseSet i => t i p.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro p
    have he := correction_local_germ
      Z q hlinear hshift c hc i p.property
    have heS := (continuous_subtype_val.tendsto p).eventually he
    filter_upwards [heS] with y hy
    exact congrArg DiscretePrimitiveFiber.value hy
  let ti : S → su2 := fun i => t i i.val
  have htConst (i : S) (p : Complement K) (hp : p ∈ D.baseSet i) :
      t i p = ti i := by
    letI : PreconnectedSpace ↥(D.baseSet i) :=
      Subtype.preconnectedSpace
        (IsConnected.isPreconnected
          (IsPathConnected.isConnected ((D.simplyConnected i).isPathConnected)))
    exact (htLC i).apply_eq_of_preconnectedSpace
      (⟨p, hp⟩ : D.baseSet i) (⟨i.val, (hInner i).2.2.2⟩ : D.baseSet i)
  let ci : S → NativeWL1HSU2 := fun i =>
    (cp134WeakGauge (Bframe i)).symm (toActual.symm (ti i))

  -- Distinguished coordinates need not be continuous. All exact compatibility
  -- here is supplied by the actual tagged affine-cover transition equation.
  let fRaw : Complement K → NativeWL1HSU2 := fun p =>
    cp134WeakGauge (R (Z.indexAt p) p)
      (toActual.symm (q (Z.indexAt p) p + (c p).value))
  have hCoordinate (i : S) (p : Complement K) :
      Z.coordChange (Z.indexAt p) i p
          (q (Z.indexAt p) p + (c p).value) = q i p + t i p :=
    sectionCoordinate_primitiveGluedSection
      Z q hlinear hshift c i p
  have hRawInverse (i : S) (p : Complement K) :
      (cp134WeakGauge (R i p)).symm (fRaw p) =
        toActual.symm (q i p + t i p) := by
    calc
      (cp134WeakGauge (R i p)).symm (fRaw p) =
          toActual.symm (Z.coordChange (Z.indexAt p) i p
            (q (Z.indexAt p) p + (c p).value)) := by
        dsimp only [fRaw]
        rw [(hTDall (Z.indexAt p) i p).2.2 _]
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          (cp134WeakGauge_relative (R (Z.indexAt p) p) (R i p)
            (toActual.symm (q (Z.indexAt p) p + (c p).value))).symm
      _ = toActual.symm (q i p + t i p) :=
        congrArg toActual.symm (hCoordinate i p)
  have hRaw (i : S) (p : Complement K) :
      fRaw p = cp134WeakGauge (R i p) (toActual.symm (q i p + t i p)) := by
    calc
      fRaw p = cp134WeakGauge (R i p)
          ((cp134WeakGauge (R i p)).symm (fRaw p)) :=
        ((cp134WeakGauge (R i p)).apply_symm_apply (fRaw p)).symm
      _ = cp134WeakGauge (R i p) (toActual.symm (q i p + t i p)) :=
        congrArg (cp134WeakGauge (R i p)) (hRawInverse i p)
  have hPhysical (i : S) : fRaw =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
      (fun p => cp134WeakGauge (G0 (ai i) p)
        (Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i)) := by
    filter_upwards [hPatch i, ae_restrict_mem (D.isOpen_baseSet i).measurableSet]
      with p hpQ hpU
    calc
      fRaw p = cp134WeakGauge (R i p) (toActual.symm (q i p + ti i)) := by
        rw [hRaw i p, htConst i p hpU]
      _ = cp134WeakGauge (R i p)
          (cp134WeakGauge (Bframe i) (Q i (kphiNativeCenteredCoordinates K z0 i.val p)) +
            toActual.symm (ti i)) := by
        rw [hpQ, map_add, ContinuousLinearEquiv.symm_apply_apply]
      _ = cp134WeakGauge (R i p)
          (cp134WeakGauge (Bframe i)
            (Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i)) := by
        congr 1
        simp only [map_add, ci, LinearIsometryEquiv.apply_symm_apply]
      _ = cp134WeakGauge (G0 (ai i) p)
          (Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i) := by
        rw [hG i p hpU, cp134WeakGauge_mul_apply]
  have hPhysicalNative (i : S) :
      fRaw =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
        (fun p => kphiNativeGaugeAction
          (kphiNativeLocalGaugeMatrix K A hA hreg hflat b i.val p)
          (F.1 i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i)) :=
    hPhysical i
  have hRawAESM : AEStronglyMeasurable fRaw (patchedConeMeasure K nu) :=
    n6cc_raw_potential_aestronglyMeasurable K nu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry Nq F ci fRaw hPhysicalNative

  -- First take a physical AE equality, then transport it to the centered ball.
  -- This does not restrict or evaluate a raw Lp representative at one point.
  have hPhysicalInverse (i : S) :
      (fun p => kphiNativeGaugeAction ((G0 (ai i) p : Matrix2)⁻¹) (fRaw p))
        =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
      (fun p => Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i) := by
    filter_upwards [hPhysical i] with p hp
    rw [cc_zero_inverseGauge_apply, hp]
    exact (cp134WeakGauge (G0 (ai i) p)).symm_apply_apply _
  refine ⟨fRaw, ?_⟩
  constructor
  · exact hRawAESM
  · intro i
    let r : ℝ := Rgeom i.val / 2
    let a : Fin 3 → NativeWL1R3 → NativeWL1HSU2 :=
      kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq
    let qf : NativeWL1R3 → NativeWL1HSU2 := fun x =>
      kphiNativeGaugeAction
        ((G0 (ai i) (kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
        (fRaw (kphiNativePsi K z0 i.val x))
    have hBpatch : Metric.ball (0 : NativeWL1R3) r ⊆
        kphiNativeCenteredPatch K z0 i.val := by
      intro x hx
      apply (hRadius i.val).2
      exact Metric.ball_subset_closedBall
        ((Metric.ball_subset_ball ((hInner i).2.1.le)) hx)
    have hPhysicalOnPreimage :
        ∀ᵐ p ∂(patchedConeMeasure K nu).restrict
            (kphiNativeCenteredCoordinates K z0 i.val ⁻¹' Metric.ball (0 : NativeWL1R3) r),
          kphiNativeGaugeAction ((G0 (ai i) p : Matrix2)⁻¹) (fRaw p) =
            Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i := by
      rw [← (hInner i).2.2.1]
      exact hPhysicalInverse i
    have hPull := (kphi_f4_native_ae_on_centered_set_iff K hnu z0 i.val
      (Metric.ball (0 : NativeWL1R3) r) Metric.isOpen_ball.measurableSet hBpatch
      (fun p => kphiNativeGaugeAction ((G0 (ai i) p : Matrix2)⁻¹) (fRaw p) =
        Q i (kphiNativeCenteredCoordinates K z0 i.val p) + ci i)).mp hPhysicalOnPreimage
    have hInverseAE : qf =ᵐ[volume.restrict (Metric.ball (0 : NativeWL1R3) r)]
        (fun x => Q i x + ci i) := by
      filter_upwards [hPull, ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with x hx hxB
      have hchi := (kphi_fixed_native_coordinate_facts K z0 i.val).2.2.2 x (hBpatch hxB)
      simpa only [qf, hchi.1] using hx
    have hShift : weakPrimitive r a (fun x => Q i x + ci i) :=
      cc_weakPrimitive_add_const r (hInner i).1 a (Q i) (hQ i) (ci i)
    exact cc_weakPrimitive_congr_ae r a (fun x => Q i x + ci i) qf hShift hInverseAE

end ZeroClassGlobalLocalPotential

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_ZERO_GLUE\n"


/-! BEGIN explicit actual scalar H0 reconstruction and original three branches -/

open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts


/- 1. Actual H0/transport Data. These definitions are literal C-H0 formulas.
The irrelevant geometry/frame arguments of ExpectedParallelScalar are absent;
the connected owner can prove its equation by rfl after unfolding that Data. -/
section ActualTransport
variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)

private abbrev n6h0Rho := complementFlatHolonomy K A hA hAr hflat b
private abbrev n6h0H0 := groupCohomology.H0 (adjointRep (n6h0Rho K A hA hAr hflat b))

#n6cc_no_info in
private def n6h0ParallelScalar (a : n6h0H0 K A hA hAr hflat b)
    (p : Complement K) : HilbertSU2 :=
  gaugeIsometry
    (complementFlatTransport K A hA hAr hflat (actualComplementReferencePaths K b p))
    (toActual.symm
      (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val))

#n6cc_no_info in
private theorem n6h0ParallelScalar_norm (a : n6h0H0 K A hA hAr hflat b)
    (p : Complement K) :
    ‖n6h0ParallelScalar K A hA hAr hflat b a p‖ =
      ‖toActual.symm
        (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)‖ := by
  exact (gaugeIsometry _).norm_map _

#n6cc_no_info in
private theorem n6h0ParallelScalar_base (a : n6h0H0 K A hA hAr hflat b) :
    n6h0ParallelScalar K A hA hAr hflat b a b =
      toActual.symm
        (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val) := by
  let v := toActual.symm
    (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)
  change gaugeIsometry
    (complementFlatTransport K A hA hAr hflat (actualComplementReferencePaths K b b)) v = v
  rw [actualComplementReferencePaths_base]
  have hT : complementFlatTransport K A hA hAr hflat
      (Path.Homotopic.Quotient.refl b) = 1 := by
    exact parallelFrameTransport_refl (E := ComplementCoordinates)
      (complementParallelCover K A hA hAr hflat) A
      (complementParallelFrame K A hA hAr hflat)
      (complementParallelFrame_mdifferentiableAt K A hA hAr hflat)
      (complementParallelFrame_mvfderiv K A hA hAr hflat) b
  rw [hT, gaugeIsometry_apply, gaugeLinear_one]


#n6cc_no_info in
private theorem n6h0Invariant_transport_path_independent
    (v : (adjointRep (n6h0Rho K A hA hAr hflat b)).ρ.invariants)
    {p : Complement K} (γ η : Path.Homotopic.Quotient b p) :
    adjointLinear (complementFlatTransport K A hA hAr hflat γ) v.val =
      adjointLinear (complementFlatTransport K A hA hAr hflat η) v.val := by
  let G := complementFlatTransport K A hA hAr hflat γ
  let H := complementFlatTransport K A hA hAr hflat η
  have hloop : complementFlatTransport K A hA hAr hflat (γ.trans η.symm) = H⁻¹ * G := by
    have ht := parallelFrameTransport_trans (E := ComplementCoordinates)
      (complementParallelCover K A hA hAr hflat) A
      (complementParallelFrame K A hA hAr hflat)
      (complementParallelFrame_mdifferentiableAt K A hA hAr hflat)
      (complementParallelFrame_mvfderiv K A hA hAr hflat) γ η.symm
    have hi := parallelFrameTransport_symm (E := ComplementCoordinates)
      (complementParallelCover K A hA hAr hflat) A
      (complementParallelFrame K A hA hAr hflat)
      (complementParallelFrame_mdifferentiableAt K A hA hAr hflat)
      (complementParallelFrame_mvfderiv K A hA hAr hflat) η
    change complementFlatTransport K A hA hAr hflat (γ.trans η.symm) =
      (complementFlatTransport K A hA hAr hflat η)⁻¹ *
        complementFlatTransport K A hA hAr hflat γ
    exact ht.trans (congrArg
      (fun g : SU2 => g * complementFlatTransport K A hA hAr hflat γ) hi)
  have hfix := v.property (γ.trans η.symm)
  change adjointLinear
    (complementFlatTransport K A hA hAr hflat (γ.trans η.symm)) v.val = v.val at hfix
  rw [hloop] at hfix
  have hcancel : adjointLinear H (adjointLinear (H⁻¹ * G) v.val) =
      adjointLinear G v.val := by
    change (adjointLinear H * adjointLinear (H⁻¹ * G)) v.val = _
    rw [← adjointLinear_mul, mul_inv_cancel_left]
  exact hcancel.symm.trans (congrArg (adjointLinear H) hfix)

#n6cc_no_info in
/-- The literal H0 formula agrees with transport along every actual based path.
This applies in particular to each localFrameAt path of the fixed D. -/
private theorem n6h0ParallelScalar_eq_path
    (a : n6h0H0 K A hA hAr hflat b)
    {p : Complement K} (γ : Path.Homotopic.Quotient b p) :
    n6h0ParallelScalar K A hA hAr hflat b a p =
      gaugeIsometry (complementFlatTransport K A hA hAr hflat γ)
        (toActual.symm
          (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)) := by
  simp only [n6h0ParallelScalar, gaugeIsometry_apply, gaugeLinear_apply,
    toActual.apply_symm_apply]
  exact congrArg toActual.symm
    (n6h0Invariant_transport_path_independent K A hA hAr hflat b
      ((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a)
      (actualComplementReferencePaths K b p) γ)

#n6cc_no_info in
private def n6h0H0FromInvariant (s : HilbertSU2)
    (hinv : toActual s ∈ (adjointRep (n6h0Rho K A hA hAr hflat b)).ρ.invariants) :
    n6h0H0 K A hA hAr hflat b :=
  (groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv.symm
    ⟨toActual s, hinv⟩

#n6cc_no_info in
private theorem n6h0H0FromInvariant_apply (s : HilbertSU2)
    (hinv : toActual s ∈ (adjointRep (n6h0Rho K A hA hAr hflat b)).ρ.invariants) :
    (groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv
      (n6h0H0FromInvariant K A hA hAr hflat b s hinv) = ⟨toActual s, hinv⟩ := by
  exact LinearEquiv.apply_symm_apply _ _

#n6cc_no_info in
private theorem n6h0ParallelScalar_base_invariant (a : n6h0H0 K A hA hAr hflat b) :
    toActual (n6h0ParallelScalar K A hA hAr hflat b a b) ∈
      (adjointRep (n6h0Rho K A hA hAr hflat b)).ρ.invariants := by
  rw [n6h0ParallelScalar_base, toActual.apply_symm_apply]
  exact ((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).property

#n6cc_no_info in
private theorem n6h0H0_parallelScalar_inverse (a : n6h0H0 K A hA hAr hflat b) :
    n6h0H0FromInvariant K A hA hAr hflat b
      (n6h0ParallelScalar K A hA hAr hflat b a b)
      (n6h0ParallelScalar_base_invariant K A hA hAr hflat b a) = a := by
  apply (groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv.injective
  rw [n6h0H0FromInvariant_apply]
  apply Subtype.ext
  change toActual (n6h0ParallelScalar K A hA hAr hflat b a b) =
    ((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val
  simpa only [toActual.apply_symm_apply] using
    congrArg toActual (n6h0ParallelScalar_base K A hA hAr hflat b a)

#n6cc_no_info in
private theorem n6h0ParallelScalar_add (a c : n6h0H0 K A hA hAr hflat b) :
    n6h0ParallelScalar K A hA hAr hflat b (a + c) =
      n6h0ParallelScalar K A hA hAr hflat b a +
        n6h0ParallelScalar K A hA hAr hflat b c := by
  funext p
  simp only [n6h0ParallelScalar, map_add, Submodule.coe_add, Pi.add_apply]

#n6cc_no_info in
private theorem n6h0ParallelScalar_smul (r : ℝ) (a : n6h0H0 K A hA hAr hflat b) :
    n6h0ParallelScalar K A hA hAr hflat b (r • a) =
      r • n6h0ParallelScalar K A hA hAr hflat b a := by
  funext p
  simp only [n6h0ParallelScalar, map_smul, Submodule.coe_smul, Pi.smul_apply]
#n6cc_no_info in
/-- Literal expression in one genuine canonical frame; the equality is total,
while frame smoothness/PDE are consumed only on the actual patch. -/
private theorem n6h0ParallelScalar_eq_frame
    (a : n6h0H0 K A hA hAr hflat b) (i : Complement K) :
    n6h0ParallelScalar K A hA hAr hflat b a =
      (fun p => toActual.symm
        (adjointLinear (complementTransportedFrame K A hA hAr hflat b i p)
          (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val))) := by
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  funext p
  rw [n6h0ParallelScalar_eq_path K A hA hAr hflat b a
    (localFrameAt (actualComplementReferencePaths K b)
      ((complementSimplyConnectedOpenCover K).simplyConnected i) p)]
  simp only [gaugeIsometry_apply, gaugeLinear_apply, toActual.apply_symm_apply]
  rfl

#n6cc_no_info in
private theorem n6h0ParallelScalar_contMDiff
    (a : n6h0H0 K A hA hAr hflat b) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞
      (n6h0ParallelScalar K A hA hAr hflat b a) := by
  intro p
  let i := (complementSimplyConnectedOpenCover K).indexAt p
  have hp := (complementSimplyConnectedOpenCover K).mem_baseSet_at p
  have hG := complementTransportedFrame_contMDiffAt K A hA hAr hflat b i p hp
  have hact := adjointFrame_contMDiffAt (𝓡 3)
    (fun q => complementTransportedFrame K A hA hAr hflat b i q)
    (fun _ => (((groupCohomology.H0Iso (adjointRep
      (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val))
    hG contMDiffAt_const
  rw [n6h0ParallelScalar_eq_frame K A hA hAr hflat b a i]
  exact toActual.symm.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt hact

#n6cc_no_info in
private def n6h0ParallelSmooth (a : n6h0H0 K A hA hAr hflat b) :
    ConeSmoothSection K HilbertSU2 where
  toFun := n6h0ParallelScalar K A hA hAr hflat b a
  contMDiff_toFun :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (n6h0ParallelScalar_contMDiff K A hA hAr hflat b a)

#n6cc_no_info in
private theorem n6h0ParallelSmooth_parallel
    (a : n6h0H0 K A hA hAr hflat b) (p : Complement K) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (n6h0ParallelSmooth K A hA hAr hflat b a) p = 0 := by
  let i := (complementSimplyConnectedOpenCover K).indexAt p
  have hp := (complementSimplyConnectedOpenCover K).mem_baseSet_at p
  let G : Complement K → SU2 :=
    fun q => complementTransportedFrame K A hA hAr hflat b i q
  let v : su2 := (((groupCohomology.H0Iso (adjointRep
    (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun q => (G q : Matrix2)) p :=
    (complementTransportedFrame_contMDiffAt K A hA hAr hflat b i p hp).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2)
      (fun q => adjointLinear (G q) v) p :=
    adjointLinear_mdifferentiableAt (𝓡 3) G (fun _ => v) hG mdifferentiableAt_const
  apply ContinuousLinearMap.ext
  intro w
  change hilbertNativeAdjointConnection (𝓡 3) A hA
    (n6h0ParallelScalar K A hA hAr hflat b a) p w = 0
  rw [n6h0ParallelScalar_eq_frame K A hA hAr hflat b a i]
  change hilbertNativeAdjointConnection (𝓡 3) A hA
    (fun q => toActual.symm (adjointLinear (G q) v)) p w = 0
  rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA
    (fun q => adjointLinear (G q) v) p w hF]
  rw [parallelFrame_adjoint_nativeDerivative (𝓡 3) A hA G (fun _ => v)
    hG mdifferentiableAt_const
      (fun u => complementTransportedFrame_mvfderiv K A hA hAr hflat b i p hp u) w]
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, map_zero]

end ActualTransport

/- 2. SAME physical scalar admission, with the smooth/parallel object stated
explicitly. This is a reusable finite utility, not a claim that construction of
that smooth object has already been supplied. The final owner must construct
sigma from n6h0ParallelScalar via transportedLocalFrame smoothness/PDE. -/
#n6cc_no_info in
private theorem n6h0_mem_ker_iff_zero_graph
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E →ₗ.[ℝ] F) (x : E) :
    x ∈ T.ker ↔ (x, 0) ∈ T.graph := by
  constructor
  · intro hx
    obtain ⟨y, hy, hy0⟩ := (LinearPMap.mem_ker_iff (f := T)).mp hx
    exact (LinearPMap.mem_graph_iff T).mpr ⟨y, hy.symm, hy0⟩
  · intro hx
    obtain ⟨y, hy, hy0⟩ := (LinearPMap.mem_graph_iff T).mp hx
    exact (LinearPMap.mem_ker_iff (f := T)).mpr ⟨y, hy.symm, hy0⟩

#n6cc_no_info in
private theorem n6h0SmoothParallel_scalar_kernel
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2)
    (hσ : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) :
    smoothZeroH K hnu z0 σ c hc ∈
      (minimalHessian K hnu z0 A hA hreg).ker ⊓
        LinearMap.ker
          ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
              K nu).toLinearMap - LinearMap.id) := by
  have hclosed := smoothParallel_mem_closedCompactHessianGraph
    K hnu z0 A hA hreg σ hσ c hc
  have hgraphEq :
      ((minimalHessian K hnu z0 A hA hreg).graph : Set (H K nu × H K nu)) =
        closedCompactHessianGraph K hnu z0 A hA hreg :=
    minimalHessian_graph K hnu z0 A hA hreg
  have hg : (smoothZeroH K hnu z0 σ c hc, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph := by
    change (smoothZeroH K hnu z0 σ c hc, 0) ∈
      ((minimalHessian K hnu z0 A hA hreg).graph : Set (H K nu × H K nu))
    rw [hgraphEq]
    exact hclosed
  refine ⟨(n6h0_mem_ker_iff_zero_graph _ _).mpr hg, ?_⟩
  change KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
    K nu (smoothZeroH K hnu z0 σ c hc) - smoothZeroH K hnu z0 σ c hc = 0
  apply sub_eq_zero.mpr
  unfold smoothZeroH
  rw [KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH]
  apply (toH_eq_iff K hnu.ne' z0 _ _ _ _).mpr
  exact Eventually.of_forall (fun p => rfl)

/- 3. Exact pure-scalar representative extraction. No value is evaluated at b
until the missing smooth unique-representative construction has been completed. -/
#n6cc_no_info in
private theorem n6h0Scalar_representative
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u : H K nu)
    (hscalar : KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u = u) :
    ∃ (f : Complement K → HilbertSU2)
      (hf : NativeMemL2 K nu z0 (nativeZeroForm K f)),
      toH K nu z0 (nativeZeroForm K f) hf = u := by
  obtain ⟨N, hN, hrep⟩ := toH_surjective K hnu.ne' z0 u
  let f : Complement K → HilbertSU2 := fun p => (N p).1
  have hf : NativeMemL2 K nu z0 (nativeZeroForm K f) :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection_memL2
      K nu z0 N hN
  refine ⟨f, hf, ?_⟩
  calc
    toH K nu z0 (nativeZeroForm K f) hf =
      KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu (toH K nu z0 N hN) :=
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH
        K nu z0 N hN).symm
    _ = u := by rw [hrep, hscalar]

/- 4. Frozen ScalarG, exactly Neta=0, followed by the retained actual Rigidity585.
The conclusion is the genuine inverse-frame scalar AE constant on R/2. This
snippet does not assume a new weakgradient or local-regularity provider. -/
#n6cc_no_info in
private theorem n6h0Scalar_graph_local_constant
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (f : Complement K → NativeWL1HSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hgraph : (toH K nu z0 (nativeZeroForm K f) hf, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let Xi : NativeWL1R3 → NativeWL1HSU2 := fun x =>
      kphiNativeGaugeAction
        ((complementTransportedFrame K A hA hAr hflat b
          (kphiNativePatchIndex K p0) (kphiNativePsi K z0 p0 x) : Matrix2)⁻¹)
        (f (kphiNativePsi K z0 p0 x))
    ∃ w : NativeWL1HSU2,
      Xi =ᵐ[volume.restrict (Metric.ball (0 : NativeWL1R3) (R / 2))] (fun _ => w) := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  let Xi : NativeWL1R3 → NativeWL1HSU2 := fun x =>
    kphiNativeGaugeAction
      ((complementTransportedFrame K A hA hAr hflat b
        (kphiNativePatchIndex K p0) (kphiNativePsi K z0 p0 x) : Matrix2)⁻¹)
      (f (kphiNativePsi K z0 p0 x))
  let N0 : NativeField K := nativeZeroForm K (fun _ => (0 : HilbertSU2))
  have hN0 : NativeMemL2 K nu z0 N0 :=
    nativeZeroForm_memL2 K hnu z0 continuous_const 0 (fun p => by simp)
  have hzsq : ‖toH K nu z0 N0 hN0‖ ^ 2 = 0 := by
    have ht := nativeZeroForm_toH_norm_sq_of_constant_norm K hnu.ne' z0
      (fun _ => (0 : HilbertSU2)) hN0 0 (fun p => by simp)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using ht
  have hz : toH K nu z0 N0 hN0 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (toH K nu z0 N0 hN0)]
  have hc0 : kphiNativeCoefficients K z0 A hA hreg hflat b p0 N0 = 0 := by
    funext i x
    simp [kphiNativeCoefficients, N0, nativeZeroForm]
  have hGPair :
      (toH K nu z0 (fun p => (f p, 0)) hf,
        -(toH K nu z0 N0 hN0)) =
      (toH K nu z0 (nativeZeroForm K f) hf, (0 : H K nu)) := by
    apply Prod.ext
    · rfl
    · rw [hz, neg_zero]
  have hGInput :
      (toH K nu z0 (fun p => (f p, 0)) hf,
        -(toH K nu z0 N0 hN0)) ∈
        (minimalHessian K hnu z0 A hA hreg).graph := by
    exact Eq.mpr
      (congrArg
        (fun z : H K nu × H K nu =>
          z ∈ (minimalHessian K hnu z0 A hA hreg).graph)
        hGPair)
      hgraph
  have hlocal :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCohomologyComparison.kphi_original_scalar_graph_local_weak_gradient
      K hnu z0 A hA hreg hflat b p0 R hR hpatch f hf N0 hN0 hGInput
  let μ := volume.restrict (Metric.ball (0 : NativeWL1R3) (R / 2))
  let e : Fin 3 → NativeWL1R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  change AEStronglyMeasurable Xi μ ∧ Integrable (fun x => ‖Xi x‖ ^ 2) μ ∧
    (∀ (i : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) (R / 2) →
      (∫ x, inner ℝ (Xi x) v * fderiv ℝ φ x (e i) ∂μ) =
        -(∫ x, inner ℝ (kphiNativeCoefficients K z0 A hA hreg hflat b p0 N0 i x) v * φ x ∂μ)) at hlocal
  apply KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity.weak_gradient_zero_ae_constant_on_ball
    (0 : NativeWL1R3) (R / 2) Xi (half_pos hR) hlocal.1 hlocal.2.1
  intro i φ v hφ hcomp hsupp
  simpa only [hc0, Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, neg_zero]
    using hlocal.2.2 i φ v hφ hcomp hsupp

/- 5. Actual smooth scalar uniqueness and the fixed countable gluing utility.
These consume the concrete local sigma_i/AE outputs of step 4, once the centered
AE/gauge dictionary is supplied. They do not postulate those missing outputs. -/
#n6cc_no_info in
private theorem n6h0ContinuousScalar_toH_injective
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (f g : Complement K → HilbertSU2) (hfcont : Continuous f) (hgcont : Continuous g)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hg : NativeMemL2 K nu z0 (nativeZeroForm K g))
    (heq : toH K nu z0 (nativeZeroForm K f) hf =
      toH K nu z0 (nativeZeroForm K g) hg) : f = g := by
  letI := patchedConeMeasure_fullSupport K hnu.ne'
  have hnative := (toH_eq_iff K hnu.ne' z0 _ _ hf hg).mp heq
  have hfg : f =ᵐ[patchedConeMeasure K nu] g :=
    hnative.mono (fun p hp => congrArg Prod.fst hp)
  exact MeasureTheory.Measure.eq_of_ae_eq hfg hfcont hgcont

#n6cc_no_info in
private def n6h0GlueScalar (K : Representative) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (q : S → Complement K → HilbertSU2) : Complement K → HilbertSU2 :=
  fun p => q (D.indexAt p) p

#n6cc_no_info in
private theorem n6h0GlueScalar_eventually_eq
    (K : Representative) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (q : S → Complement K → HilbertSU2)
    (hagree : ∀ i j, EqOn (q i) (q j) (D.baseSet i ∩ D.baseSet j))
    (p : Complement K) :
    n6h0GlueScalar K S D q =ᶠ[𝓝 p] q (D.indexAt p) := by
  filter_upwards [(D.isOpen_baseSet (D.indexAt p)).mem_nhds (D.mem_baseSet_at p)] with y hy
  exact hagree (D.indexAt y) (D.indexAt p) ⟨D.mem_baseSet_at y, hy⟩

#n6cc_no_info in
private theorem n6h0LocalAE_agree
    (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (f : Complement K → HilbertSU2) (q : S → Complement K → HilbertSU2)
    (hsmooth : ∀ i p, p ∈ D.baseSet i →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (q i) p)
    (hae : ∀ i, q i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)] f) :
    ∀ i j, EqOn (q i) (q j) (D.baseSet i ∩ D.baseSet j) := by
  letI := patchedConeMeasure_fullSupport K hnu.ne'
  intro i j
  have hi : q i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i ∩ D.baseSet j)] f :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae i)
  have hj : q j =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i ∩ D.baseSet j)] f :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae j)
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq (hi.trans hj.symm)
    ((D.isOpen_baseSet i).inter (D.isOpen_baseSet j))
    (fun p hp => (hsmooth i p hp.1).continuousAt.continuousWithinAt)
    (fun p hp => (hsmooth j p hp.2).continuousAt.continuousWithinAt)

#n6cc_no_info in
private theorem n6h0GlueScalar_contMDiff
    (K : Representative) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (q : S → Complement K → HilbertSU2)
    (hagree : ∀ i j, EqOn (q i) (q j) (D.baseSet i ∩ D.baseSet j))
    (hsmooth : ∀ i p, p ∈ D.baseSet i →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (q i) p) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (n6h0GlueScalar K S D q) := by
  intro p
  exact (hsmooth (D.indexAt p) p (D.mem_baseSet_at p)).congr_of_eventuallyEq
    (n6h0GlueScalar_eventually_eq K S D q hagree p)

#n6cc_no_info in
private theorem n6h0GlueScalar_ae
    (K : Representative) (nu : ℝ) (S : Set (Complement K)) (hS : S.Countable)
    (D : SimplyConnectedOpenCover (Complement K) S)
    (f : Complement K → HilbertSU2) (q : S → Complement K → HilbertSU2)
    (hae : ∀ i, q i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)] f) :
    n6h0GlueScalar K S D q =ᵐ[patchedConeMeasure K nu] f := by
  letI : Countable S := hS.to_subtype
  have hall : ∀ᵐ p ∂patchedConeMeasure K nu,
      ∀ i : S, p ∈ D.baseSet i → q i p = f p :=
    ae_all_iff.mpr (fun i => ae_imp_of_ae_restrict (hae i))
  filter_upwards [hall] with p hp
  exact hp (D.indexAt p) (D.mem_baseSet_at p)

#n6cc_no_info in
private theorem n6h0GlueScalar_parallel
    (K : Representative) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (q : S → Complement K → HilbertSU2)
    (hagree : ∀ i j, EqOn (q i) (q j) (D.baseSet i ∩ D.baseSet j))
    (hparallel : ∀ i p, p ∈ D.baseSet i →
      hilbertNativeAdjointConnection (𝓡 3) A hA (q i) p = 0)
    (p : Complement K) :
    hilbertNativeAdjointConnection (𝓡 3) A hA (n6h0GlueScalar K S D q) p = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [hilbertNativeAdjointConnection_apply,
    mvfderiv_eq_of_eventuallyEq (𝓡 3)
      (n6h0GlueScalar_eventually_eq K S D q hagree p)]
  have hv := congrArg
    (fun L : TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 => L v)
    (hparallel (D.indexAt p) p (D.mem_baseSet_at p))
  simpa only [hilbertNativeAdjointConnection_apply, n6h0GlueScalar, zero_apply] using hv


#n6cc_no_info in
private def n6h0ParallelKernelWitness
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (a : n6h0H0 K A hA hAr hflat b) :
    ↥((minimalHessian K hnu z0 A hA hAr).ker ⊓
      LinearMap.ker
        ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
            K nu).toLinearMap - LinearMap.id)) :=
  let σ := n6h0ParallelSmooth K A hA hAr hflat b a
  let c := ‖toActual.symm
    (((groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)‖
  let hc : ∀ p, ‖σ p‖ = c :=
    fun p => n6h0ParallelScalar_norm K A hA hAr hflat b a p
  ⟨smoothZeroH K hnu z0 σ c hc,
    n6h0SmoothParallel_scalar_kernel K hnu z0 A hA hAr σ
      (n6h0ParallelSmooth_parallel K A hA hAr hflat b a) c hc⟩
/- 7. B1: same-file actual gauge dictionary. cp134WeakGauge_toActual is
provided by the newly written AE_CORE_IN_NAMESPACE text in THIS module.
Matrix.inv_eq_right_inv handles the literal Matrix inverse in frozen ScalarG. -/
#n6cc_no_info in
private theorem n6h0Matrix_inv_SU2 (G : SU2) :
    (G : Matrix2)⁻¹ = ((G⁻¹ : SU2) : Matrix2) := by
  apply Matrix.inv_eq_right_inv
  change ((G * G⁻¹ : SU2) : Matrix2) = 1
  rw [mul_inv_cancel]
  rfl

#n6cc_no_info in
private theorem n6h0NativeInverseGauge_eq (G : SU2) :
    kphiNativeGaugeAction ((G : Matrix2)⁻¹) = gaugeIsometry G⁻¹ := by
  rw [n6h0Matrix_inv_SU2]
  change cp134WeakGauge G⁻¹ = gaugeIsometry G⁻¹
  apply LinearIsometryEquiv.ext
  intro w
  apply toActual.injective
  rw [cp134WeakGauge_toActual]
  simp only [gaugeIsometry_apply, gaugeLinear_apply, toActual.apply_symm_apply]

#n6cc_no_info in
private theorem n6h0NativeInverseGauge_cancel
    (G : SU2) (v w : HilbertSU2)
    (h : kphiNativeGaugeAction ((G : Matrix2)⁻¹) v = w) :
    gaugeIsometry G w = v := by
  rw [n6h0NativeInverseGauge_eq] at h
  have hh := congrArg (gaugeIsometry G) h
  simpa only [gaugeIsometry_apply, ← gaugeLinear_mul, mul_inv_cancel,
    gaugeLinear_one] using hh.symm

#n6cc_no_info in
private theorem n6h0FrameConstant_contMDiffAt
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b i : Complement K)
    (w : HilbertSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞
      (fun q => gaugeIsometry (complementTransportedFrame K A hA hAr hflat b i q) w) p := by
  have hG := complementTransportedFrame_contMDiffAt K A hA hAr hflat b i p hp
  have hact := adjointFrame_contMDiffAt (𝓡 3)
    (fun q => complementTransportedFrame K A hA hAr hflat b i q)
    (fun _ => toActual w) hG contMDiffAt_const
  have h := toActual.symm.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt hact
  convert h using 1 <;> rfl

#n6cc_no_info in
private theorem n6h0FrameConstant_parallel
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b i : Complement K)
    (w : HilbertSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => gaugeIsometry (complementTransportedFrame K A hA hAr hflat b i q) w) p = 0 := by
  let G : Complement K → SU2 :=
    fun q => complementTransportedFrame K A hA hAr hflat b i q
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun q => (G q : Matrix2)) p :=
    (complementTransportedFrame_contMDiffAt K A hA hAr hflat b i p hp).mdifferentiableAt (by simp)
  have hF := adjointLinear_mdifferentiableAt (𝓡 3) G (fun _ => toActual w)
    hG mdifferentiableAt_const
  apply ContinuousLinearMap.ext
  intro v
  change hilbertNativeAdjointConnection (𝓡 3) A hA
    (fun q => toActual.symm (adjointLinear (G q) (toActual w))) p v = 0
  rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA
    (fun q => adjointLinear (G q) (toActual w)) p v hF]
  rw [parallelFrame_adjoint_nativeDerivative (𝓡 3) A hA G (fun _ => toActual w)
    hG mdifferentiableAt_const
      (fun u => complementTransportedFrame_mvfderiv K A hA hAr hflat b i p hp u) v]
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, map_zero]

/- 8. B2: actual local physical representative, then fixed countable gluing.
No smoothness is assumed of the original physical L2 representative f. -/
#n6cc_no_info in
private theorem n6h0Scalar_graph_local_physical
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : NativeWL1R3) R ⊆ kphiNativeCenteredPatch K z0 p0)
    (hbase : (kphiNativeCenteredCoordinates K z0 p0) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (R / 2) ⊆
      (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K p0))
    (f : Complement K → HilbertSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hgraph : (toH K nu z0 (nativeZeroForm K f) hf, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph) :
    ∃ q : Complement K → HilbertSU2,
      (∀ p, p ∈ (kphiNativeCenteredCoordinates K z0 p0) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (R / 2) →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ q p) ∧
      (∀ p, p ∈ (kphiNativeCenteredCoordinates K z0 p0) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (R / 2) →
        hilbertNativeAdjointConnection (𝓡 3) A hA q p = 0) ∧
      q =ᵐ[(patchedConeMeasure K nu).restrict
        ((kphiNativeCenteredCoordinates K z0 p0) ⁻¹'
          Metric.ball (0 : NativeWL1R3) (R / 2))] f := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  obtain ⟨w, hw⟩ := n6h0Scalar_graph_local_constant K hnu z0 A hA hreg hflat
    b p0 R hR hpatch f hf hgraph
  let G : Complement K → SU2 := fun p =>
    complementTransportedFrame K A hA hAr hflat b (kphiNativePatchIndex K p0) p
  let q : Complement K → HilbertSU2 := fun p => gaugeIsometry (G p) w
  refine ⟨q, ?_, ?_, ?_⟩
  · intro p hp
    exact n6h0FrameConstant_contMDiffAt K A hA hAr hflat b
      (kphiNativePatchIndex K p0) w p (hbase hp)
  · intro p hp
    exact n6h0FrameConstant_parallel K A hA hAr hflat b
      (kphiNativePatchIndex K p0) w p (hbase hp)
  · have hsmall : Metric.ball (0 : NativeWL1R3) (R / 2) ⊆
        kphiNativeCenteredPatch K z0 p0 := by
      exact (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hpatch
    apply (kphi_f4_native_ae_on_centered_set_iff K hnu z0 p0
      (Metric.ball (0 : NativeWL1R3) (R / 2)) measurableSet_ball hsmall
      (fun p => q p = f p)).mpr
    filter_upwards [hw] with x hx
    exact n6h0NativeInverseGauge_cancel
      (G (kphiNativePsi K z0 p0 x)) (f (kphiNativePsi K z0 p0 x)) w hx

#n6cc_no_info in
private theorem n6h0Scalar_graph_smooth_representative
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeom : cp133_ActualFixedGeometry K z0 Rgeom S D)
    (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph)
    (hscalar : KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u = u) :
    ∃ σ : ConeSmoothSection K HilbertSU2,
      (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) ∧
      ∃ hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ),
        toH K nu z0 (nativeZeroForm K σ) hσ = u := by
  classical
  obtain ⟨f, hf, hfu⟩ := n6h0Scalar_representative K hnu z0 u hscalar
  have hfgraph : (toH K nu z0 (nativeZeroForm K f) hf, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph := by rw [hfu]; exact hu
  have hloc (i : S) : ∃ q : Complement K → HilbertSU2,
      (∀ p, p ∈ D.baseSet i → ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ q p) ∧
      (∀ p, p ∈ D.baseSet i → hilbertNativeAdjointConnection (𝓡 3) A hA q p = 0) ∧
      q =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)] f := by
    have hRi := hgeom.2.1 i.val
    rcases hgeom.2.2.1 i with
      ⟨hr, hrR, hbase, hcenter, hinc, hopen, hsc, hcompact, hclosedSub,
        himage, hpsi, hleft⟩
    have hcanon : (kphiNativeCenteredCoordinates K z0 i.val) ⁻¹'
        Metric.ball (0 : NativeWL1R3) (Rgeom i.val / 2) ⊆
        (complementSimplyConnectedOpenCover K).baseSet (kphiNativePatchIndex K i.val) := by
      intro p hp
      apply hclosedSub
      change kphiNativeCenteredCoordinates K z0 i.val p ∈
        Metric.closedBall (0 : NativeWL1R3) (Rgeom i.val)
      exact (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hrR.le)) hp
    obtain ⟨q, hs, hp, hae⟩ := n6h0Scalar_graph_local_physical K hnu z0 A hA
      hreg hflat b i.val (Rgeom i.val) hRi.1 hRi.2 hcanon f hf hfgraph
    refine ⟨q, ?_, ?_, ?_⟩
    · intro p hpi
      exact hs p (by simpa only [hbase] using hpi)
    · intro p hpi
      exact hp p (by simpa only [hbase] using hpi)
    · simpa only [hbase] using hae
  let q : S → Complement K → HilbertSU2 := fun i => Classical.choose (hloc i)
  have hqs i := (Classical.choose_spec (hloc i)).1
  have hqp i := (Classical.choose_spec (hloc i)).2.1
  have hqa i := (Classical.choose_spec (hloc i)).2.2
  have hagree := n6h0LocalAE_agree K hnu S D f q hqs hqa
  let σ : ConeSmoothSection K HilbertSU2 := {
    toFun := n6h0GlueScalar K S D q
    contMDiff_toFun :=
      (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
        (n6h0GlueScalar_contMDiff K S D q hagree hqs) }
  have hσae : (σ : Complement K → HilbertSU2) =ᵐ[patchedConeMeasure K nu] f :=
    n6h0GlueScalar_ae K nu S hgeom.1 D f q hqa
  have hσL : NativeMemL2 K nu z0 (nativeZeroForm K σ) := by
    apply hf.ae_eq
    rw [nativeZeroForm_coordinates, nativeZeroForm_coordinates]
    exact hσae.symm.mono (fun p hp => congrArg zeroFormInclusion hp)
  refine ⟨σ, n6h0GlueScalar_parallel K S D A hA q hagree hqp, hσL, ?_⟩
  rw [← hfu]
  apply (toH_eq_iff K hnu.ne' z0 _ _ hσL hf).mpr
  exact hσae.mono (fun p hp => Prod.ext hp rfl)
/- 9. C: genuine tagged zero-shift covering transport of an actual smooth
parallel scalar. Every Path.Homotopic.Quotient is handled by native covering
lift uniqueness; no differentiable-path representative is assumed. -/
#n6cc_no_info in
private theorem n6h0SmoothParallel_actual_transport
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) :
    ∀ {a z : Complement K} (γ : Path.Homotopic.Quotient a z),
      toActual (σ z) = adjointLinear
        (complementFlatTransport K A hA hAr hflat γ) (toActual (σ a)) := by
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let D := complementSimplyConnectedOpenCover K
  let P0 := actualComplementReferencePaths K b
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hU :
      ∀ i x, x ∈ Cpar.baseSet i →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
          (fun y => (Upar i y : Matrix2)) x :=
    fun i x hx =>
      complementParallelFrame_mdifferentiableAt K A hA hAr hflat i x hx
  let hPDE :
      ∀ i x, x ∈ Cpar.baseSet i →
        ∀ v : TangentSpace (𝓡 3) x,
          mvfderiv (𝓡 3) (fun y => (Upar i y : Matrix2)) x v =
            -(A x v * (Upar i x : Matrix2)) :=
    fun i x hx v =>
      complementParallelFrame_mvfderiv K A hA hAr hflat i x hx v
  let ρ : FundamentalGroup (Complement K) b →* SU2 :=
    parallelFrameHolonomy (E := ComplementCoordinates)
      Cpar A Upar hU hPDE b
  have hρ_actual : ρ = complementFlatHolonomy K A hA hAr hflat b := by
    rfl
  let Z := adjointBundleCore D P0 ρ
  let ψ : Complement K → su2 := fun x => toActual (σ x)
  let τ : (x : Complement K) → Z.Fiber x :=
    reconstructedAdjointInverseSection Cpar A Upar hU hPDE D P0 ψ
  have hσsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ σ :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff
  have hψsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ ψ := by
    intro x
    exact toActual.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt (hσsmooth x)
  have hτsmooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
      (fun x => (⟨x, τ x⟩ : Z.TotalSpace)) := by
    intro x
    exact reconstructedAdjointInverseSection_contMDiffAt Cpar A Upar hU hPDE D P0
      (complementParallelFrame_contMDiffAt K A hA hAr hflat) ψ (hψsmooth x)
  have hτmd : MDifferentiable (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun x => (⟨x, τ x⟩ : Z.TotalSpace)) :=
    fun x => (hτsmooth x).mdifferentiableAt (by simp)
  have hrecfun : reconstructedAdjointSection Cpar A Upar hU hPDE D P0 τ = ψ := by
    funext x
    exact reconstructedAdjoint_right_inv Cpar A Upar hU hPDE D P0 x (ψ x)
  have hτzero : ∀ x, coreChartConnection (𝓡 3) Z τ x = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    have hconn := reconstructedAdjointSection_connection Cpar A Upar hU hPDE D P0
      hA τ (hτmd x) v
    rw [hrecfun] at hconn
    have hzeroH :
        toActual
          (hilbertNativeAdjointConnection (𝓡 3) A hA σ x v) = 0 := by
      have hv := congrArg
        (fun L : TangentSpace (𝓡 3) x →L[ℝ] HilbertSU2 =>
          toActual (L v))
        (hparallel x)
      simpa only [zero_apply, map_zero] using hv

    have hψzero :=
      (hilbertNativeAdjointConnection_toActual
        (𝓡 3) A hA σ x v
        ((hσsmooth x).mdifferentiableAt (by simp))).symm.trans hzeroH
    have hmap0 := hconn.symm.trans hψzero

    apply (reconstructedAdjointEquiv Cpar A Upar hU hPDE D P0 x).injective
    change
      reconstructedAdjointMap Cpar A Upar hU hPDE D P0 x
        ((coreChartConnection (𝓡 3) Z).toFun τ x v) =
      reconstructedAdjointMap Cpar A Upar hU hPDE D P0 x 0
    have hmap0' :
        reconstructedAdjointMap Cpar A Upar hU hPDE D P0 x
          ((coreChartConnection (𝓡 3) Z).toFun τ x v) = 0 := by
      have hmap0su2 := congrArg
        (fun y : Bundle.Trivial
            (_root_.KnotHolonomy.Family.KnotComplement.Complement K) su2 x =>
          (show su2 from y))
        hmap0
      exact hmap0su2
    exact hmap0'.trans
      (map_zero
        (reconstructedAdjointMap Cpar A Upar hU hPDE D P0 x)).symm
  let q0 : Complement K → Complement K → su2 := fun _ _ => 0
  let hlinear := adjointBundleCore_locallyConstant D P0 ρ
  let hshift0 : ∀ i j, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q0 i j x.val) := by
    intro i j
    exact (hlinear i j).comp (fun L : su2 →L[ℝ] su2 => (0 : su2) - L 0)
  let AD := adjointDiscreteBundleCore D P0 ρ
  have hZ : ∀ i j x, x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x := by
    intro i j x hx
    exact adjointTransition_eventually_eq D P0 ρ i j hx
  have hq0 : ∀ i x, x ∈ Z.baseSet i →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) (q0 i) x := by
    intro i x hx
    exact mdifferentiableAt_const
  let B0 : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ] Z.Fiber x := fun _ => 0
  have hB0 : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection (𝓡 3) Z (sectionFromCoordinate Z i (q0 i)) x = B0 x := by
    intro i x hx
    rw [coreChartConnection_fromCoordinate (𝓡 3) Z hZ i (q0 i) hx mdifferentiableAt_const]
    apply ContinuousLinearMap.ext
    intro v
    change Z.coordChange i (Z.indexAt x) x
      (mvfderiv (𝓡 3) (fun _ : Complement K => (0 : su2)) x v) = 0
    rw [mvfderiv_const, zero_apply]
    exact map_zero _
  let sfun : Complement K → AD.TotalSpace :=
    primitiveCorrectionMap Z q0 hlinear hshift0 τ
  have hscont : Continuous sfun :=
    primitiveCorrectionMap_continuous Z q0 hlinear hshift0 hZ hq0 B0 hB0 τ hτmd hτzero
  let s : C(Complement K, AD.TotalSpace) := ⟨sfun, hscont⟩
  have hs : AD.proj ∘ s = id := rfl
  let c : Complement K → su2 := fun x => discreteBundleValue AD (s x)
  let R : Complement K → SU2 := fun x =>
    transportedLocalFrame Cpar A Upar hU hPDE D P0 (D.indexAt x) x
  have hrec : ∀ x, adjointLinear (R x) (c x) = ψ x := by
    intro x
    have hc : c x = (show su2 from τ x) := by
      change (show su2 from τ x) - (0 : su2) = (show su2 from τ x)
      exact sub_zero _
    rw [hc]
    change reconstructedAdjointMap Cpar A Upar hU hPDE D P0 x (τ x) = ψ x
    exact reconstructedAdjoint_right_inv Cpar A Upar hU hPDE D P0 x (ψ x)
  intro a z γ
  have hm := discreteMonodromy_section AD s hs γ
  change discreteMonodromyValue (adjointDiscreteBundleCore D P0 ρ) γ (c a) = c z at hm
  rw [adjointDiscreteMonodromy D P0 ρ γ (c a)] at hm
  have hR :
      R z * representationTransport ρ (bundlePathFrame D P0) γ =
        complementFlatTransport K A hA hAr hflat γ * R a := by
    have ht :
        representationTransport ρ (bundlePathFrame D P0) γ =
          (R z)⁻¹ * (complementFlatTransport K A hA hAr hflat γ * R a) := by
      change
        parallelFrameTransport Cpar A Upar hU hPDE
          (((bundlePathFrame D P0 a).trans γ).trans
            (bundlePathFrame D P0 z).symm) =
          (R z)⁻¹ * (parallelFrameTransport Cpar A Upar hU hPDE γ * R a)
      rw [parallelFrameTransport_trans (E := ComplementCoordinates)
          Cpar A Upar hU hPDE ((bundlePathFrame D P0 a).trans γ)
            (bundlePathFrame D P0 z).symm,
        parallelFrameTransport_trans (E := ComplementCoordinates)
          Cpar A Upar hU hPDE (bundlePathFrame D P0 a) γ,
        parallelFrameTransport_symm (E := ComplementCoordinates)
          Cpar A Upar hU hPDE (bundlePathFrame D P0 z)]
      rfl
    rw [ht]
    exact mul_inv_cancel_left _ _
  change ψ z = adjointLinear (complementFlatTransport K A hA hAr hflat γ) (ψ a)
  calc
    ψ z = adjointLinear (R z) (c z) := (hrec z).symm
    _ = adjointLinear (R z)
        (adjointLinear (representationTransport ρ (bundlePathFrame D P0) γ) (c a)) := by
      rw [hm]
    _ = adjointLinear (R z * representationTransport ρ (bundlePathFrame D P0) γ) (c a) := by
      rw [adjointLinear_mul]
      rfl
    _ = adjointLinear (complementFlatTransport K A hA hAr hflat γ * R a) (c a) := by rw [hR]
    _ = adjointLinear (complementFlatTransport K A hA hAr hflat γ)
        (adjointLinear (R a) (c a)) := by
      rw [adjointLinear_mul]
      rfl
    _ = adjointLinear (complementFlatTransport K A hA hAr hflat γ) (ψ a) := by rw [hrec a]

#n6cc_no_info in
private theorem n6h0SmoothParallel_base_invariant
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) :
    toActual (σ b) ∈
      (adjointRep (complementFlatHolonomy K A hA hAr hflat b)).ρ.invariants := by
  intro γ
  change adjointLinear (complementFlatTransport K A hA hAr hflat γ)
    (toActual (σ b)) = toActual (σ b)
  exact (n6h0SmoothParallel_actual_transport K A hA hAr hflat b σ hparallel γ).symm

#n6cc_no_info in
private theorem n6h0SmoothParallel_reference_transport
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (p : Complement K) :
    σ p = gaugeIsometry (complementFlatTransport K A hA hAr hflat
      (actualComplementReferencePaths K b p)) (σ b) := by
  apply toActual.injective
  simp only [gaugeIsometry_apply, gaugeLinear_apply, toActual.apply_symm_apply]
  exact n6h0SmoothParallel_actual_transport K A hA hAr hflat b σ hparallel
    (actualComplementReferencePaths K b p)
/- 10. D: construct a linear H0 realization without assuming any choice map
linear; full-support uniqueness and the explicit all-path result prove bijection.
Its inverse is exactly basepoint evaluation on the unique smooth representative. -/
#n6cc_no_info in
private theorem n6h0Scalar_toH_add
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (f g h : Complement K → HilbertSU2) (hpoint : ∀ p, h p = f p + g p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hg : NativeMemL2 K nu z0 (nativeZeroForm K g))
    (hh : NativeMemL2 K nu z0 (nativeZeroForm K h)) :
    toH K nu z0 (nativeZeroForm K h) hh =
      toH K nu z0 (nativeZeroForm K f) hf + toH K nu z0 (nativeZeroForm K g) hg := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z0 (nativeZeroForm K h) hh,
    toH_ae K nu z0 (nativeZeroForm K f) hf,
    toH_ae K nu z0 (nativeZeroForm K g) hg,
    Lp.coeFn_add (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0 (nativeZeroForm K g) hg)] with p hhp hfp hgp hadd
  simp only [nativeZeroForm_coordinates] at hhp hfp hgp
  simp only [Pi.add_apply] at hadd
  rw [hadd, hhp, hfp, hgp, hpoint p, map_add]

#n6cc_no_info in
private theorem n6h0Scalar_toH_smul
    (K : Representative) (nu : ℝ) (z0 : Circle) (r : ℝ)
    (f h : Complement K → HilbertSU2) (hpoint : ∀ p, h p = r • f p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hh : NativeMemL2 K nu z0 (nativeZeroForm K h)) :
    toH K nu z0 (nativeZeroForm K h) hh = r • toH K nu z0 (nativeZeroForm K f) hf := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z0 (nativeZeroForm K h) hh,
    toH_ae K nu z0 (nativeZeroForm K f) hf,
    Lp.coeFn_smul r (toH K nu z0 (nativeZeroForm K f) hf)] with p hhp hfp hsmul
  simp only [nativeZeroForm_coordinates] at hhp hfp
  simp only [Pi.smul_apply] at hsmul
  rw [hsmul, hhp, hfp, hpoint p, map_smul]

section H0LinearRealization
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)

include hnu in
private theorem n6h0ParallelScalar_memL2 (a : n6h0H0 K A hA hAr hflat b) :
    NativeMemL2 K nu z0 (nativeZeroForm K (n6h0ParallelScalar K A hA hAr hflat b a)) :=
  nativeZeroForm_memL2 K hnu z0
    (n6h0ParallelScalar_contMDiff K A hA hAr hflat b a).continuous
    ‖toActual.symm (((groupCohomology.H0Iso (adjointRep
      (n6h0Rho K A hA hAr hflat b))).toLinearEquiv a).val)‖
    (fun p => (n6h0ParallelScalar_norm K A hA hAr hflat b a p).le)

#n6cc_no_info in
private def n6h0ParallelKernelLinear :
    n6h0H0 K A hA hAr hflat b →ₗ[ℝ]
      ↥((minimalHessian K hnu z0 A hA hAr).ker ⊓
        LinearMap.ker
          ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
            K nu).toLinearMap - LinearMap.id)) where
  toFun a := ⟨toH K nu z0 (nativeZeroForm K (n6h0ParallelScalar K A hA hAr hflat b a))
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a), by
    exact (n6h0ParallelKernelWitness K hnu z0 A hA hAr hflat b a).property⟩
  map_add' a c := by
    apply Subtype.ext
    exact n6h0Scalar_toH_add K nu z0
      (n6h0ParallelScalar K A hA hAr hflat b a)
      (n6h0ParallelScalar K A hA hAr hflat b c)
      (n6h0ParallelScalar K A hA hAr hflat b (a + c))
      (fun p => congrFun (n6h0ParallelScalar_add K A hA hAr hflat b a c) p)
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a)
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b c)
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b (a + c))
  map_smul' r a := by
    apply Subtype.ext
    exact n6h0Scalar_toH_smul K nu z0 r
      (n6h0ParallelScalar K A hA hAr hflat b a)
      (n6h0ParallelScalar K A hA hAr hflat b (r • a))
      (fun p => congrFun (n6h0ParallelScalar_smul K A hA hAr hflat b r a) p)
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a)
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b (r • a))

#n6cc_no_info in
private theorem n6h0ParallelKernelLinear_injective :
    Function.Injective (n6h0ParallelKernelLinear K hnu z0 A hA hAr hflat b) := by
  intro a c hac
  have hH := congrArg Subtype.val hac
  have hs := n6h0ContinuousScalar_toH_injective K hnu z0
    (n6h0ParallelScalar K A hA hAr hflat b a)
    (n6h0ParallelScalar K A hA hAr hflat b c)
    (n6h0ParallelScalar_contMDiff K A hA hAr hflat b a).continuous
    (n6h0ParallelScalar_contMDiff K A hA hAr hflat b c).continuous
    (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a)
    (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b c) hH
  apply (groupCohomology.H0Iso (adjointRep (n6h0Rho K A hA hAr hflat b))).toLinearEquiv.injective
  apply Subtype.ext
  have hb := congrArg (fun f : Complement K → HilbertSU2 => toActual (f b)) hs
  simpa only [n6h0ParallelScalar_base, toActual.apply_symm_apply] using hb

#n6cc_no_info in
private theorem n6h0SmoothParallel_equals_explicit
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) :
    n6h0ParallelScalar K A hA hAr hflat b
      (n6h0H0FromInvariant K A hA hAr hflat b (σ b)
        (n6h0SmoothParallel_base_invariant K A hA hAr hflat b σ hparallel)) = σ := by
  funext p
  simp only [n6h0ParallelScalar, n6h0H0FromInvariant,
    LinearEquiv.apply_symm_apply, toActual.symm_apply_apply]
  exact (n6h0SmoothParallel_reference_transport K A hA hAr hflat b σ hparallel p).symm

#n6cc_no_info in
private theorem n6h0ParallelKernelLinear_surjective
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeom : cp133_ActualFixedGeometry K z0 Rgeom S D) :
    Function.Surjective (n6h0ParallelKernelLinear K hnu z0 A hA hAr hflat b) := by
  intro u
  let hreg : kphiNativeCanonicalRegularity K A := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hAr
  have hu : ((u : H K nu), 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph := by
    exact (n6h0_mem_ker_iff_zero_graph _ _).mp u.property.1
  have hP := u.property.2
  change KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
    K nu (u : H K nu) - (u : H K nu) = 0 at hP
  obtain ⟨σ, hparallel, hσ, hσu⟩ := n6h0Scalar_graph_smooth_representative K hnu z0
    A hA hreg hflat b Rgeom S D hgeom (u : H K nu) hu (sub_eq_zero.mp hP)
  let a := n6h0H0FromInvariant K A hA hAr hflat b (σ b)
    (n6h0SmoothParallel_base_invariant K A hA hAr hflat b σ hparallel)
  have heq : n6h0ParallelScalar K A hA hAr hflat b a = σ :=
    n6h0SmoothParallel_equals_explicit K A hA hAr hflat b σ hparallel
  refine ⟨a, ?_⟩
  apply Subtype.ext
  change toH K nu z0 (nativeZeroForm K (n6h0ParallelScalar K A hA hAr hflat b a))
    (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a) = (u : H K nu)
  rw [← hσu]
  apply (toH_eq_iff K hnu.ne' z0 _ _ _ hσ).mpr
  exact Eventually.of_forall (fun p => Prod.ext (congrFun heq p) rfl)

#n6cc_no_info in
private def n6h0ScalarSectorEquiv
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeom : cp133_ActualFixedGeometry K z0 Rgeom S D) :
    ↥((minimalHessian K hnu z0 A hA hAr).ker ⊓
      LinearMap.ker
        ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
          K nu).toLinearMap - LinearMap.id)) ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) :=
  (LinearEquiv.ofBijective (n6h0ParallelKernelLinear K hnu z0 A hA hAr hflat b)
    ⟨n6h0ParallelKernelLinear_injective K hnu z0 A hA hAr hflat b,
      n6h0ParallelKernelLinear_surjective K hnu z0 A hA hAr hflat b Rgeom S D hgeom⟩).symm

#n6cc_no_info in
/-- The selected equivalence is the required basepoint map on EVERY genuine
smooth parallel SAME-L2 representative of u. This proves representative
independence and identifies its linear forward map without linear choice. -/
private theorem n6h0ScalarSectorEquiv_apply_smooth
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S)
    (hgeom : cp133_ActualFixedGeometry K z0 Rgeom S D)
    (u : ↥((minimalHessian K hnu z0 A hA hAr).ker ⊓
      LinearMap.ker
        ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
          K nu).toLinearMap - LinearMap.id)))
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ))
    (hσu : toH K nu z0 (nativeZeroForm K σ) hσ = (u : H K nu)) :
    n6h0ScalarSectorEquiv K hnu z0 A hA hAr hflat b Rgeom S D hgeom u =
      n6h0H0FromInvariant K A hA hAr hflat b (σ b)
        (n6h0SmoothParallel_base_invariant K A hA hAr hflat b σ hparallel) := by
  let a := n6h0H0FromInvariant K A hA hAr hflat b (σ b)
    (n6h0SmoothParallel_base_invariant K A hA hAr hflat b σ hparallel)
  have heq : n6h0ParallelScalar K A hA hAr hflat b a = σ :=
    n6h0SmoothParallel_equals_explicit K A hA hAr hflat b σ hparallel
  have ha : n6h0ParallelKernelLinear K hnu z0 A hA hAr hflat b a = u := by
    apply Subtype.ext
    change toH K nu z0 (nativeZeroForm K (n6h0ParallelScalar K A hA hAr hflat b a))
      (n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a) = (u : H K nu)
    rw [← hσu]
    apply (toH_eq_iff K hnu.ne' z0 _ _ _ hσ).mpr
    exact Eventually.of_forall (fun p => Prod.ext (congrFun heq p) rfl)
  apply (n6h0ParallelKernelLinear_injective K hnu z0 A hA hAr hflat b)
  rw [ha]
  exact (LinearEquiv.ofBijective (n6h0ParallelKernelLinear K hnu z0 A hA hAr hflat b)
    ⟨n6h0ParallelKernelLinear_injective K hnu z0 A hA hAr hflat b,
      n6h0ParallelKernelLinear_surjective K hnu z0 A hA hAr hflat b Rgeom S D hgeom⟩).apply_symm_apply u
end H0LinearRealization
/- 11. Public literal C-H0 Data and representative properties. Unused cover/
frame parameters match the sealed preformal full Data; no provider is added. -/
#n6cc_no_info in
def actualParallelScalar
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
      Complement K → HilbertSU2 := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  exact n6h0ParallelScalar K A hA hAr hflat b

#n6cc_no_info in
def actualH0FromSmoothScalar
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (σ : ConeSmoothSection K HilbertSU2) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let ρ := complementFlatHolonomy K A hA hAr hflat b
    toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ) := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  exact n6h0H0FromInvariant K A hA hAr hflat b (σ b)


#n6cc_no_info in
/-- Whole typed function value of the literal physical H0 transport Data. -/
theorem actualParallelScalar_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
(@actualParallelScalar :
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
  (Complement K → HilbertSU2)
) = (
fun (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) =>
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
fun a p => gaugeIsometry
  (complementFlatTransport K A hA hAr hflat (actualComplementReferencePaths K b p))
  (toActual.symm (((groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv a).val))
) := by
  rfl

#n6cc_no_info in
/-- Whole typed function value of the literal original-H0 basepoint Data. -/
theorem actualH0FromSmoothScalar_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
(@actualH0FromSmoothScalar :
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ)
) = (
fun (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2) =>
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
fun hinv => (groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv.symm
  ⟨toActual (σ b), hinv⟩
) := by
  rfl

#n6cc_no_info in
theorem actualParallelScalar_representative
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let ρ := complementFlatHolonomy K A hA hAr hflat b
    ∀ a : groupCohomology.H0 (adjointRep ρ),
      ∃ (σ : ConeSmoothSection K HilbertSU2)
        (hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ))
        (hinv : toActual (σ b) ∈ (adjointRep ρ).ρ.invariants),
        (∀ p, σ p = actualParallelScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe a p) ∧
        (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) ∧
        (∀ p, ‖σ p‖ = ‖toActual.symm
          (((groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv a).val)‖) ∧
        toH K nu z0 (nativeZeroForm K σ) hσ ∈
          (minimalHessian K hnu z0 A hA hreg).ker ⊓
            LinearMap.ker
              ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                K nu).toLinearMap - LinearMap.id) ∧
        actualH0FromSmoothScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe σ hinv = a := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  dsimp only
  intro a
  let σ := n6h0ParallelSmooth K A hA hAr hflat b a
  let c := ‖toActual.symm (((groupCohomology.H0Iso
    (adjointRep (complementFlatHolonomy K A hA hAr hflat b))).toLinearEquiv a).val)‖
  have hc : ∀ p, ‖σ p‖ = c := n6h0ParallelScalar_norm K A hA hAr hflat b a
  let hσ := n6h0ParallelScalar_memL2 K hnu z0 A hA hAr hflat b a
  let hinv := n6h0ParallelScalar_base_invariant K A hA hAr hflat b a
  refine ⟨σ, hσ, hinv, ?_, ?_, hc, ?_, ?_⟩
  · intro p
    rfl
  · exact n6h0ParallelSmooth_parallel K A hA hAr hflat b a
  · exact n6h0SmoothParallel_scalar_kernel K hnu z0 A hA hAr σ
      (n6h0ParallelSmooth_parallel K A hA hAr hflat b a) c hc
  · exact n6h0H0_parallelScalar_inverse K A hA hAr hflat b a

#n6cc_no_info in
theorem actual_scalar_H0_equivalence_basepoint
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
      K z0 Rgeom S D) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let ρ := complementFlatHolonomy K A hA hAr hflat b
    ∃ e : ↥((minimalHessian K hnu z0 A hA hreg).ker ⊓
        LinearMap.ker
          ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
            K nu).toLinearMap - LinearMap.id)) ≃ₗ[ℝ] groupCohomology.H0 (adjointRep ρ),
      ∀ (u : ↥((minimalHessian K hnu z0 A hA hreg).ker ⊓
        LinearMap.ker
          ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
            K nu).toLinearMap - LinearMap.id)))
        (σ : ConeSmoothSection K HilbertSU2)
        (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
        (hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ))
        (hσu : toH K nu z0 (nativeZeroForm K σ) hσ = (u : H K nu))
        (hinv : toActual (σ b) ∈ (adjointRep ρ).ρ.invariants),
        e u = actualH0FromSmoothScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe σ hinv := by
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  dsimp only
  refine ⟨n6h0ScalarSectorEquiv K hnu z0 A hA hAr hflat b Rgeom S D hgeom, ?_⟩
  intro u σ hparallel hσ hσu hinv
  exact n6h0ScalarSectorEquiv_apply_smooth K hnu z0 A hA hAr hflat b Rgeom S D hgeom
    u σ hparallel hσ hσu

#n6cc_no_info in
/-- Exact original scalar-sector H0 equivalences in all three actual branches. -/
theorem actual_scalar_H0_equivalence :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
let Expected_cp133_ActualFixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop := (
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
let Expected_cp133_ActualWeakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop := (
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
let Expected_cp133_ActualGlobalNativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop := (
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
let Expected_cp133_ActualFixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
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
let Expected_cp133_Realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  fun c =>
    ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
      (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
      Expected_cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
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
let Expected_cp133_ActualForwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D ∧
    ∃ Bframe : S → SU2,
      Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe ∧
      ∃ L : T.ker →ₗ[ℝ]
          _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
let Expected_cp133_ClosedActualForwardClassGoal : Prop := (
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
    Expected_cp133_ActualForwardClassGoal K hnu z0 A hA hreg hflat b
)

let CR3 : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
let CHS : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
let ExpectedWeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 Σ Q : S → CR3 → CHS,
  { qhat : S → Complement K → su2 //
   (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
   (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
    (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
     (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
   (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
    primitiveShift Z qhat i j x.val)) }
let ExpectedFamilyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : ExpectedWeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
  (groupCohomology.H1π (adjointRep rho)
   (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))
let ExpectedGlobalLocalPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → CHS) : Prop :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
 ∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
  (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
 ((complementTransportedFrame K A hA hAr hflat b
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
 (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))

let ExpectedParallelScalar (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
   Complement K → CHS) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 fun a p => _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.gaugeIsometry
  (complementFlatTransport K A hA hAr hflat (P0 p))
  (toActual.symm (((groupCohomology.H0Iso (adjointRep rho)).toLinearEquiv a).val))
let ExpectedH0FromSmoothScalar (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (sigma : ConeSmoothSection K CHS) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  let rho := complementFlatHolonomy K A hA hAr hflat b
  toActual (sigma b) ∈ (adjointRep rho).ρ.invariants → groupCohomology.H0 (adjointRep rho)) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 fun hinv => (groupCohomology.H0Iso (adjointRep rho)).toLinearEquiv.symm
  ⟨toActual (sigma b), hinv⟩

∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
  _root_.KnotHolonomy.FullContracts20261013.IndexContracts.SpatialClosureAt m hm nu hnu →
  ∀ z₀ : Circle,
    let K := targetRepresentative m
    let b := targetBasepoint m
    let P : H K (nu : ℝ) →ₗ[ℝ] H K (nu : ℝ) :=
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K (nu : ℝ)).toLinearMap
    let SB : Submodule ℝ (H K (nu : ℝ)) :=
      (_root_.KnotHolonomy.FullContracts20261013.AnalyticDomains.BaselineAt m hm nu hnu z₀).ker ⊓
        LinearMap.ker (P - LinearMap.id)
    let rhoB := complementFlatHolonomy K (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat b
    Nonempty (SB ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoB)) ∧
    ∀ lambda : birthTargetResidueInterval m,
      birthTargetLowerResidue m < lambda.val →
      let SF : Submodule ℝ (H K (nu : ℝ)) :=
        (_root_.KnotHolonomy.ProofContracts20261013.ConeSpatial.MinimalAt m hm nu hnu z₀ lambda).ker ⊓
          LinearMap.ker (P - LinearMap.id)
      let SR : Submodule ℝ (H K (nu : ℝ)) :=
        (_root_.KnotHolonomy.FullContracts20261013.AnalyticDomains.ReferenceAt m hm nu hnu z₀ lambda).ker ⊓
          LinearMap.ker (P - LinearMap.id)
      let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm
          (targetFullResidueParameter m hm lambda) x) b
      let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val) b
      Nonempty (SF ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoF)) ∧
      Nonempty (SR ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoR)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro m hm nu hnu hSpatial z₀
  obtain ⟨Rgeom, S, D, hgeom⟩ := fixed_geometry_exists (targetRepresentative m) z₀
  constructor
  · refine ⟨?_⟩
    simpa only [KnotHolonomy.FullContracts20261013.AnalyticDomains.BaselineAt] using
      (n6h0ScalarSectorEquiv (targetRepresentative m) hnu z₀
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2
        (targetBaseline m hm).smooth (targetBaseline m hm).flat (targetBasepoint m)
        Rgeom S D hgeom)
  · intro lambda hlambda
    constructor
    · refine ⟨?_⟩
      simpa only [KnotHolonomy.ProofContracts20261013.ConeSpatial.MinimalAt] using
        (n6h0ScalarSectorEquiv (targetRepresentative m) hnu z₀
          (targetFullResidueForm m hm lambda)
          (targetFullResidueForm_mem_su2 m hm lambda)
          (targetFullResidueForm_contMDiff m hm lambda)
          (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
          (targetBasepoint m) Rgeom S D hgeom)
    · refine ⟨?_⟩
      simpa only [KnotHolonomy.FullContracts20261013.AnalyticDomains.ReferenceAt] using
        (n6h0ScalarSectorEquiv (targetRepresentative m) hnu z₀
          (targetReferenceForm m hm lambda.val)
          (targetReferenceForm_mem_su2 m hm lambda.val)
          (targetReferenceForm_contMDiff m hm lambda.val)
          (targetReferenceForm_flat m hm lambda.val)
          (targetBasepoint m) Rgeom S D hgeom)

/- All statements/bodies above are unelaborated DRAFT TEXT. C-H0 retains the
same supplied SpatialClosureAt and the original full strict lambda range; this
scalar argument requires no extra Spatial/finite-dimensional/dense premise.
The exact public theorem type is saved directly from sealed JSON fields plus
explicit actual-FQN normalization in HANDOFF.json, never cut at an inner := by.
-/

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_AFTER_H0_THREE_BRANCHES\n"

end KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation

set_option linter.unreachableTactic true
set_option linter.unusedTactic true

meta section
private def n6ccPostSourceCommandObserver (ownerName : Lean.Name) :
    Lean.Elab.Command.Linter where
  name := `n6ccPostSourceCommandObserver
  run := fun stx => do
    let currentOwner := (← Lean.getEnv).header.mainModule
    if currentOwner != ownerName then
      return
    let phase ← liftM <| IO.FS.readFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt"
    if phase != "N6CC_SOURCE_EOF_BEFORE_EXPECTED\n" then
      return
    let preview := String.ofList ((stx.reprint.getD "").toList.take 120)
    liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_POST_SOURCE_COMMAND_LAST.txt"
      (toString stx.getKind ++ "\n" ++ reprStr (stx.getPos?) ++ "\n" ++ preview ++ "\n")
run_cmd do
  let ownerName := (← Lean.getEnv).header.mainModule
  let phase ← liftM <| IO.FS.readFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt"
  let phaseByteCount : Nat := phase.toUTF8.size
  liftM <| Lean.Elab.Command.addLinter (n6ccPostSourceCommandObserver ownerName)
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_POST_SOURCE_REGISTRATION.txt"
    ("ownerName=" ++ toString ownerName ++ "\nphase_utf8_bytes=" ++
      toString phaseByteCount ++ "\nphase_begin\n" ++ phase ++ "phase_end\n")
end

run_elab do
  liftM <| IO.FS.writeFile ".lake/build/log_a51801bf68b5_NATIVE_PROGRESS.txt" "N6CC_SOURCE_EOF_BEFORE_EXPECTED\n"

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
