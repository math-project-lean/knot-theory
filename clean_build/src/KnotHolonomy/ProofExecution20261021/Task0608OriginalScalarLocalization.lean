import KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
import KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology
import KnotHolonomy.Dots.Development.FlatCorrespondence.OriginalDeRhamEquivalence
import Mathlib.MeasureTheory.Function.L2Space
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCohomologyComparison

open private cp127_nativeCoordinates_memLp_ball
  cp127_gaugeFamily_continuousOn_ball
  kphiNativeLocalGaugeMatrix_unitary
  kphiNativeGaugeAction_matrix
  kphiNativeGaugeAction_symm_matrix
  kphiNativeLocalGaugeVector_contMDiffAt
  kphiNativeLocalGaugeVector_parallel
  cp127_patchedMeasure_map_centered_nativeDensity
  cp127_centeredCoordinates_measurableEmbedding
  from KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput

private def cp140_ActualWeakPrimitive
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

private def cp140_pureScalarField (K : Representative)
    (xi : Complement K → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) :
    NativeField K := fun p => (xi p, 0)

private theorem cp140_step1_minimal_graph_core_pairing :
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
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (x y : H K nu)
    (hgraph : (x, -y) ∈ (minimalHessian K hnu z0 A hA hreg).graph)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u))),
    inner ℝ x
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u))
        (compactHessian_output_memL2 K hnu z0 A hA hreg u hu)) =
      -inner ℝ y
        (toH K nu z0 (smoothNativeField K u)
          (smoothNativeField_memL2 K hnu z0 u hu)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu hnu z0 A hA hreg x y hgraph u hu
  have hclosed : (x, -y) ∈ closedCompactHessianGraph K hnu z0 A hA hreg := by
    rw [← minimalHessian_graph K hnu z0 A hA hreg]
    exact hgraph
  have htest :
      (toH K nu z0 (smoothNativeField K u)
          (smoothNativeField_memL2 K hnu z0 u hu),
        toH K nu z0
          (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u))
          (compactHessian_output_memL2 K hnu z0 A hA hreg u hu)) ∈
        compactHessianGraph K hnu z0 A hA hreg := by
    exact ⟨u, hu, rfl⟩
  have hgreen := closedCompactHessianGraph_green_test K hnu z0 A hA hreg hclosed htest
  simpa only [inner_neg_left] using hgreen.symm

private theorem cp140_step1_scalar_graph_integral_pairing :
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
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (xi : Complement K →
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hNxi : NativeMemL2 K nu z0 (cp140_pureScalarField K xi))
    (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta)
    (hgraph :
      (toH K nu z0 (cp140_pureScalarField K xi) hNxi,
        -(toH K nu z0 Neta hNeta)) ∈
          (minimalHessian K hnu z0 A hA hreg).graph)
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport
      (fieldCoordinates K nu z0
        (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))),
    (∫ p, inner ℝ (xi p)
      (coneSmoothCoordinateDivergence K hnu.ne' z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) beta p)
      ∂patchedConeMeasure K nu) =
      -(∫ p, coloredCometric K nu z0 p (Neta p).2 (beta p)
        ∂patchedConeMeasure K nu) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu hnu z0 A hA hreg xi hNxi Neta hNeta hgraph beta hbeta
  let u : SmoothExtended K := ((0 : ConeSmoothSection K HilbertSU2), beta)
  have hu : HasCompactSupport
      (fieldCoordinates K nu z0 (smoothNativeField K u)) := hbeta
  have hpair := cp140_step1_minimal_graph_core_pairing K hnu z0 A hA hreg
    (toH K nu z0 (cp140_pureScalarField K xi) hNxi)
    (toH K nu z0 Neta hNeta) hgraph u hu
  have hleft :
      inner ℝ (toH K nu z0 (cp140_pureScalarField K xi) hNxi)
        (toH K nu z0
          (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u))
          (compactHessian_output_memL2 K hnu z0 A hA hreg u hu)) =
        ∫ p, inner ℝ (xi p)
          (coneSmoothCoordinateDivergence K hnu.ne' z0
            (hilbertNativeAdjointConnection (𝓡 3) A hA)
            (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) beta p)
          ∂patchedConeMeasure K nu := by
    rw [toH_inner K hnu.ne' z0]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      simp [extendedInner, cp140_pureScalarField, smoothNativeField, u,
        nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
        coloredCometric, patchedConeCometric, patchedConeCovectorCoordinates, dotProduct])
  have hright :
      inner ℝ (toH K nu z0 Neta hNeta)
        (toH K nu z0 (smoothNativeField K u)
          (smoothNativeField_memL2 K hnu z0 u hu)) =
        ∫ p, coloredCometric K nu z0 p (Neta p).2 (beta p)
          ∂patchedConeMeasure K nu := by
    rw [toH_inner K hnu.ne' z0]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      simp [extendedInner, smoothNativeField, u])
  rw [hleft, hright] at hpair
  exact hpair

private def cp140_step4_scalarFirstProjection :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm →L[ℝ] KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  exact PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) (0 : Fin 4)

private theorem cp140_step4_scalarFirstProjection_norm_le :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
‖cp140_step4_scalarFirstProjection‖ ≤ 1 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v (0 : Fin 4)‖ ≤ 1 * ‖v‖
  simpa only [one_mul] using PiLp.norm_apply_le v (0 : Fin 4)

private theorem cp140_step4_scalarFirstProjection_recover :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
    (xi : Complement K → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (p : Complement K),
    cp140_step4_scalarFirstProjection
        (fieldCoordinates K nu z0 (fun q => (xi q, 0)) p) = xi p := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 xi p
  rfl

/-- The arbitrary-NativeField parent is specialized to the exact pure scalar
field, then composed with the bounded first-slot projection on the SAME ball. -/

private theorem cp140_step4_scalar_memLp_ball :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (p0 : Complement K) (xi : Complement K → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hNxi : NativeMemL2 K nu z0 (fun p => (xi p, 0)))
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0),
    MemLp (fun x => xi (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)) 2
      (volume.restrict (Metric.ball (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu hnu z0 p0 xi hNxi R hR hpatch
  have hpatchSmall : Metric.closedBall (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2) ⊆
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0 := by
    intro x hx
    exact hpatch (Metric.closedBall_subset_closedBall (half_lt_self hR).le hx)
  have hfull := cp127_nativeCoordinates_memLp_ball K hnu z0 p0
    (fun p => (xi p, 0)) hNxi (R / 2) (half_pos hR) hpatchSmall
  have hscalar := hfull.continuousLinearMap_comp cp140_step4_scalarFirstProjection
  simpa only [cp140_step4_scalarFirstProjection_recover] using hscalar

/-- The exact inverse matrix action equals the already continuous symmetric
unitary action. The action remains the original Hilbert-trace isometry. -/

private theorem cp140_step4_inverseGauge_eq_symm :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (g : Matrix2)
    (hgL : Matrix.conjTranspose g * g = 1)
    (hgR : g * Matrix.conjTranspose g = 1)
    (v : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
    KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (g⁻¹) v = (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm v := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro g hgL hgR v
  have hinv : g⁻¹ = Matrix.conjTranspose g := Matrix.inv_eq_left_inv hgL
  have hiL : Matrix.conjTranspose (g⁻¹) * g⁻¹ = 1 := by
    rw [hinv, Matrix.conjTranspose_conjTranspose]
    exact hgR
  have hiR : g⁻¹ * Matrix.conjTranspose (g⁻¹) = 1 := by
    rw [hinv, Matrix.conjTranspose_conjTranspose]
    exact hgL
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (g⁻¹) v) =
    toMatrix ((KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm v)
  rw [kphiNativeGaugeAction_matrix (g⁻¹) hiL hiR v,
    kphiNativeGaugeAction_symm_matrix g hgL hgR v,
    hinv, Matrix.conjTranspose_conjTranspose]

/-- EXACT Step4 same-ball output. All premises are already present in the
fixed COMMON_IO; no gauge, density, local-Lp or weak-regularity provider is added.
The graph and Neta premises are not needed for this measure/L2 substep. -/

private theorem cp140_step4_actual_inverseGauge_scalar_L2 :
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
    (hreg : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hpatch : Metric.closedBall (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (xi : Complement K → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hNxi : NativeMemL2 K nu z0 (fun p => (xi p, 0))),
    let Xi : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
        ((KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
          (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))⁻¹)
        (xi (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))
    AEStronglyMeasurable Xi
        (volume.restrict (Metric.ball (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))) ∧
      Integrable (fun x => ‖Xi x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu hnu z0 A hA hreg hflat b p0 R hR hpatch xi hNxi
  classical
  let r : ℝ := R / 2
  let μ : Measure KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 :=
    volume.restrict (Metric.ball (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r)
  let raw : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
    xi (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
  let Xi : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
    KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      ((KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
        (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))⁻¹) (raw x)
  change AEStronglyMeasurable Xi μ ∧ Integrable (fun x => ‖Xi x‖ ^ 2) μ
  have hraw : MemLp raw 2 μ := by
    exact cp140_step4_scalar_memLp_ball K hnu z0 p0 xi hNxi R hR hpatch
  have hpatchSmall : Metric.closedBall (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ⊆
      KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0 := by
    intro x hx
    exact hpatch (Metric.closedBall_subset_closedBall (half_lt_self hR).le hx)
  let S : Set (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 × KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) :=
    Metric.ball (0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ×ˢ Set.univ
  let F : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 × KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun q =>
    (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 q.1))).symm q.2
  have hF : ContinuousOn F S :=
    cp127_gaugeFamily_continuousOn_ball K z0 A hA hreg hflat b p0 r hpatchSmall
  let F0 : KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 × KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 → KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 :=
    S.piecewise F (fun _ => 0)
  have hS : MeasurableSet S :=
    Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hF0 : Measurable F0 :=
    hF.measurable_piecewise continuous_const.continuousOn hS
  have hpair : AEMeasurable (fun x => (x, raw x)) μ :=
    aemeasurable_id.prodMk hraw.aestronglyMeasurable.aemeasurable
  have hF0raw : AEStronglyMeasurable (fun x => F0 (x, raw x)) μ :=
    (hF0.comp_aemeasurable hpair).aestronglyMeasurable
  have hsymm : AEStronglyMeasurable (fun x => F (x, raw x)) μ := by
    apply hF0raw.congr
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx
    change F0 (x, raw x) = F (x, raw x)
    simp only [F0, S, Set.piecewise, Set.mem_prod, Set.mem_univ, and_true, hx, if_pos]
  have hXi : AEStronglyMeasurable Xi μ := by
    apply hsymm.congr
    exact Filter.Eventually.of_forall fun x => by
      let g : Matrix2 := KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0
        (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
      obtain ⟨hgL, hgR⟩ := kphiNativeLocalGaugeMatrix_unitary
        K A hA hreg hflat b p0 (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
      change (KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm (raw x) =
        KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (g⁻¹) (raw x)
      exact (cp140_step4_inverseGauge_eq_symm g hgL hgR (raw x)).symm
  have hrawSq : Integrable (fun x => ‖raw x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hraw.aestronglyMeasurable).mp hraw
  have hXiSq : Integrable (fun x => ‖Xi x‖ ^ 2) μ := by
    apply hrawSq.congr
    exact Filter.Eventually.of_forall fun x => by
      simp only [Xi, LinearIsometryEquiv.norm_map]
  exact ⟨hXi, hXiSq⟩

private def cp140_step23_sigma :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 A hA hAr hflat b p0 v
  exact fun p => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      ((complementTransportedFrame K A hA hAr hflat b
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) p) : Matrix2) v

private def cp140_step23_rawDualTest :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (c : ℝ≥0) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
(p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hAr hflat b p0 c k phi v
  exact fun p =>
      (phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) /
        ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)) •
      ((patchedConeFlat K nu z0 p
        (complementCoordinateFrame K z0 p
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
            ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)))).smulRight
        (cp140_step23_sigma K z0 A hA hAr hflat b p0 v p))

private theorem cp140_step23_rawDualTest_zero :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (c : ℝ≥0) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (p : Complement K)
    (hphi : phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) = 0),
cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v p = 0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hAr hflat b p0 c k phi v p hphi
  ext w
  simp only [cp140_step23_rawDualTest, hphi, zero_div,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]

private theorem cp140_step23_flat_raised_coordinate :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p : Complement K) (a : ComplementCoordinates) (i : Fin 3),
patchedConeFlat K nu z0 p (complementCoordinateFrame K z0 p a)
    (nativeConeRaisedCoordinate K nu z0 p i) = a i := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu hnu z0 p a i
  rw [patchedConeFlat_apply,
    patchedConeInner_symmetric K nu p (complementCoordinateFrame K z0 p a)
      (nativeConeRaisedCoordinate K nu z0 p i)]
  change patchedConeInner K nu p
      (patchedConeSharp K nu z0 p (nativeCoordinateCovector K z0 p i))
      (complementCoordinateFrame K z0 p a) = a i
  rw [patchedConeInner_sharp K hnu z0 p
    (nativeCoordinateCovector K z0 p i) (complementCoordinateFrame K z0 p a)]
  change
    (mvfderiv (𝓡 3) (complementCoordinates K z0) p
      (complementCoordinateFrame K z0 p a)) i = a i
  rw [complementCoordinateFrame_velocity]

private theorem cp140_step23_rawDualTest_weighted_flux :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (hnu : 0 < nu) (c : ℝ≥0) (hc : 0 < (c : ℝ)) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (p : Complement K) (i : Fin 3),
nativeConeCoordinateDensity K nu z0 p •
      (cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v p
        (nativeConeRaisedCoordinate K nu z0 p i)) =
    (((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) i / (c : ℝ)) *
      phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p)) •
      cp140_step23_sigma K z0 A hA hAr hflat b p0 v p := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hAr hflat b p0 hnu c hc k phi v p i
  let a : ComplementCoordinates := WithLp.toLp 2 (
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
  let rho : ℝ := nativeConeCoordinateDensity K nu z0 p
  let phip : ℝ := phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p)
  let sigmap : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 :=
    cp140_step23_sigma K z0 A hA hAr hflat b p0 v p
  have hrho : rho ≠ 0 :=
    (nativeConeCoordinateDensity_pos K hnu.ne' z0 p).ne'
  have hdual := cp140_step23_flat_raised_coordinate K hnu.ne' z0 p a i
  simp only [cp140_step23_rawDualTest, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  change rho • ((phip / ((c : ℝ) * rho)) •
      ((patchedConeFlat K nu z0 p (complementCoordinateFrame K z0 p a)
        (nativeConeRaisedCoordinate K nu z0 p i)) • sigmap)) =
    ((a i / (c : ℝ)) * phip) • sigmap
  rw [hdual]
  simp only [smul_smul]
  apply congrArg (fun t : ℝ => t • sigmap)
  field_simp [hc.ne', hrho]
  <;> ring

private theorem cp140_step23_pack_smul_of_local_support :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (U : Set (Complement K))
    (psi : Complement K → ℝ)
    (s : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2)
    (hU : IsOpen U)
    (hpsi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ psi U)
    (hsupport : tsupport psi ⊆ U)
    (hs : ContMDiffOn (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)) ∞
      (fun p : Complement K =>
        (⟨p, s p⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
          (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] HilbertSU2))) U)
    (hcompact : HasCompactSupport psi),
  ∃ beta : ConeSmoothOneForm K HilbertSU2,
    (∀ p : Complement K, beta p = psi p • s p) ∧
    HasCompactSupport (fun p : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta p)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K U psi s hU hpsi hsupport hs hcompact
  let s0 : Complement K → (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2) :=
    fun p => (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2) from s p)
  have hcompact0 : HasCompactSupport (psi • s0) :=
    HasCompactSupport.smul_right
      (R := ℝ) (M := EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
      (f := psi) (f' := s0) hcompact
  have hSmooth : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2))
      (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun p : Complement K =>
        (⟨p, psi p • s p⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
            (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] HilbertSU2))) :=
    ContMDiffOn.smul_section_of_tsupport
      (𝕜 := ℝ) (M := Complement K) (I := 𝓡 3)
      (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
      (V := fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2)
      (n := (↑(⊤ : ℕ∞) : ℕ∞ω)) (u := U) (ψ := psi) (s := s)
      hpsi hU hsupport hs
  let beta : ConeSmoothOneForm K HilbertSU2 :=
    ⟨(fun p => psi p • s p), hSmooth⟩
  refine ⟨beta, ?_, ?_⟩
  · intro p
    rfl
  · change HasCompactSupport (psi • s0)
    exact hcompact0

private theorem cp140_step23_sigma_contMDiffOn :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
  ContMDiffOn (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) ∞
    (cp140_step23_sigma K z0 A hA hAr hflat b p0 v)
    ((complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 A hA hAr hflat b p0 v
  have hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hAr
  have hfun :
      (fun q : Complement K => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) =
      cp140_step23_sigma K z0 A hA hAr hflat b p0 v := by
    funext q
    unfold cp140_step23_sigma
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix
    rfl
  intro p hp
  have hs := kphiNativeLocalGaugeVector_contMDiffAt
    K A hA hreg hflat b p0 p hp v
  apply ContMDiffAt.contMDiffWithinAt
  rw [← hfun]
  exact hs

private theorem cp140_step23_sigma_parallel :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀
    (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)) (w : TangentSpace (𝓡 3) p),
  hilbertNativeAdjointConnection (𝓡 3) A hA
    (cp140_step23_sigma K z0 A hA hAr hflat b p0 v) p w = 0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 A hA hAr hflat b p0 v p hp w
  have hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hAr
  have hfun :
      (fun q : Complement K => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 q) v) =
      cp140_step23_sigma K z0 A hA hAr hflat b p0 v := by
    funext q
    unfold cp140_step23_sigma
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix
    rfl
  rw [← hfun]
  exact kphiNativeLocalGaugeVector_parallel K A hA hreg hflat b p0 p hp v w

private theorem cp140_support_chi_mem_domain :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 p : Complement K),
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 p
  change _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
    ((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (complementCoordinates K z0 p) -
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0) ∈
      complementCoordinateOpen K z0
  simpa only [sub_add_cancel, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm_apply_apply] using
    (complementCoordinates_mem K z0 p)

private theorem cp140_support_Psi_chi :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 p : Complement K),
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) = p := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 p
  classical
  have hx := cp140_support_chi_mem_domain K z0 p0 p
  have harg :
      (⟨_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0), hx⟩ :
          complementCoordinateOpen K z0) =
        complementCoordinateDiffeomorph K z0 p := by
    apply Subtype.ext
    change _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
      ((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (complementCoordinates K z0 p) -
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0) =
        complementCoordinates K z0 p
    simp only [sub_add_cancel, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm_apply_apply]
  rw [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi, dif_pos hx, harg]
  exact (complementCoordinateDiffeomorph K z0).symm_apply_apply p

private theorem cp140_support_Psi_continuousOn_domain :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K),
  ContinuousOn (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0) (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x.val)
  have harg : Continuous (fun x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 =>
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0)) :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm.continuous.comp
      (continuous_subtype_val.add continuous_const)
  have hargSub : Continuous (fun x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 =>
      (⟨_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0),
        x.property⟩ : complementCoordinateOpen K z0)) :=
    harg.subtype_mk (fun x => x.property)
  convert (complementCoordinateDiffeomorph K z0).symm.continuous.comp hargSub using 1
  funext x
  simp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi, dif_pos x.property, Function.comp_apply]

private theorem cp140_support_patch_subset_domain :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K),
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0 ⊆ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0
  intro x hx
  change x ∈ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0) ''
    ((complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)) at hx
  obtain ⟨p, _hp, hpx⟩ := hx
  rw [← hpx]
  exact cp140_support_chi_mem_domain K z0 p0 p

private theorem cp140_support_geometry :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (hcompact : HasCompactSupport phi)
    (hsupport : tsupport phi ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))
    (nu : ℝ) (c : ℝ≥0),
  let chi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
  let C := (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0) '' tsupport phi
  let amplitude := fun p : Complement K =>
    phi (chi p) / ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)
  IsCompact C ∧ C ⊆ (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) ∧
    tsupport (fun p : Complement K => phi (chi p)) ⊆ C ∧
    tsupport amplitude ⊆ C ∧ HasCompactSupport amplitude := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K z0 p0 R hR hguard phi hcompact hsupport nu c
  let chi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
  let psi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0
  let U : Set (Complement K) := (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)
  let C : Set (Complement K) := psi '' tsupport phi
  let amplitude : Complement K → ℝ := fun p =>
    phi (chi p) / ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)
  have hBall : Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2) ⊆
      Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R := by
    intro x hx
    change dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ≤ R
    have hx' : dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) < R / 2 := hx
    linarith
  have hSOmega : tsupport phi ⊆ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 := by
    intro x hx
    exact cp140_support_patch_subset_domain K z0 p0
      (hguard (hBall (hsupport hx)))
  have hS : IsCompact (tsupport phi) := hcompact
  have hC : IsCompact C := hS.image_of_continuousOn
    ((cp140_support_Psi_continuousOn_domain K z0 p0).mono hSOmega)
  have hCU : C ⊆ U := by
    intro p hp
    obtain ⟨x, hx, hxp⟩ := hp
    have hxPatch := hguard (hBall (hsupport hx))
    change x ∈ chi '' U at hxPatch
    obtain ⟨q, hqU, hqx⟩ := hxPatch
    have hPsiX : psi x = q := by
      rw [← hqx]
      exact cp140_support_Psi_chi K z0 p0 q
    rw [← hxp, hPsiX]
    exact hqU
  have hnumSupport : Function.support (fun p : Complement K => phi (chi p)) ⊆ C := by
    intro p hp
    have hx : chi p ∈ tsupport phi := by
      change chi p ∈ closure (Function.support phi)
      exact subset_closure hp
    exact ⟨chi p, hx, cp140_support_Psi_chi K z0 p0 p⟩
  have hnum : tsupport (fun p : Complement K => phi (chi p)) ⊆ C := by
    change closure (Function.support (fun p : Complement K => phi (chi p))) ⊆ C
    exact closure_minimal hnumSupport hC.isClosed
  have hampSupport : Function.support amplitude ⊆ C := by
    intro p hp
    have hphiNZ : phi (chi p) ≠ 0 := by
      intro hz
      apply hp
      change phi (chi p) / ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p) = 0
      simp only [hz, zero_div]
    have hx : chi p ∈ tsupport phi := by
      change chi p ∈ closure (Function.support phi)
      exact subset_closure hphiNZ
    exact ⟨chi p, hx, cp140_support_Psi_chi K z0 p0 p⟩
  have hamp : tsupport amplitude ⊆ C := by
    change closure (Function.support amplitude) ⊆ C
    exact closure_minimal hampSupport hC.isClosed
  have hampCompact : HasCompactSupport amplitude :=
    hC.of_isClosed_subset (isClosed_tsupport amplitude) hamp
  exact ⟨hC, hCU, hnum, hamp, hampCompact⟩

private theorem cp140_metric_coordinate_sumLift_contMDiffAt :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (a : ComplementCoordinates)
    (u0 : TangentBundle (𝓡 3) (Complement K)),
    ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        (⟨u.proj, complementCoordinateFrame K z0 u.proj a + u.2⟩ :
          TangentBundle (𝓡 3) (Complement K))) u0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K z0 a u0
  let e := trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3)) u0.proj
  have hi :=
    (Bundle.contMDiffAt_totalSpace (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace (𝓡 3)) (IM := (𝓡 3).tangent) (IB := (𝓡 3)) (n := ∞)).mp
      (show ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞
        (fun u : TangentBundle (𝓡 3) (Complement K) => u) u0 from contMDiffAt_id)
  have hcLift : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        (⟨u.proj, complementCoordinateFrame K z0 u.proj a⟩ :
          TangentBundle (𝓡 3) (Complement K))) u0 :=
    (complementCoordinateFrame_contMDiff K z0 a).contMDiffAt.comp u0 hi.1
  have hc :=
    (Bundle.contMDiffAt_totalSpace (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace (𝓡 3)) (IM := (𝓡 3).tangent) (IB := (𝓡 3)) (n := ∞)).mp hcLift
  apply (Bundle.contMDiffAt_totalSpace (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace (𝓡 3)) (IM := (𝓡 3).tangent) (IB := (𝓡 3)) (n := ∞)).mpr
  refine ⟨hi.1, ?_⟩
  apply (hc.2.add hi.2).congr_of_eventuallyEq
  have hbase : e.baseSet ∈ 𝓝 u0.proj :=
    e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace (𝓡 3)) (b := u0.proj))
  have hnear : ∀ᶠ u : TangentBundle (𝓡 3) (Complement K) in 𝓝 u0,
      u.proj ∈ e.baseSet := hi.1.continuousAt.eventually hbase
  filter_upwards [hnear] with u hu
  change (e ⟨u.proj, complementCoordinateFrame K z0 u.proj a + u.2⟩).2 =
    (e ⟨u.proj, complementCoordinateFrame K z0 u.proj a⟩).2 +
      (e ⟨u.proj, u.2⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hu
      (complementCoordinateFrame K z0 u.proj a + u.2),
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hu
      (complementCoordinateFrame K z0 u.proj a),
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hu u.2]
  exact map_add _ _ _

private theorem cp140_metricFlat_coordinate_uncurry_contMDiff :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle) (a : ComplementCoordinates),
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        patchedConeFlat K nu z0 u.proj
          (complementCoordinateFrame K z0 u.proj a) u.2) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 a
  have heq :
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        patchedConeFlat K nu z0 u.proj
          (complementCoordinateFrame K z0 u.proj a) u.2) =
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        (patchedConeInner K nu u.proj
            (complementCoordinateFrame K z0 u.proj a + u.2)
            (complementCoordinateFrame K z0 u.proj a + u.2) -
          patchedConeInner K nu u.proj
            (complementCoordinateFrame K z0 u.proj a)
            (complementCoordinateFrame K z0 u.proj a) -
          patchedConeInner K nu u.proj u.2 u.2) * (2 : ℝ)⁻¹) := by
    funext u
    rw [patchedConeFlat_apply]
    simp only [patchedConeInner_add_left, patchedConeInner_add_right]
    rw [patchedConeInner_symmetric K nu u.proj u.2
      (complementCoordinateFrame K z0 u.proj a)]
    ring
  rw [heq]
  intro u0
  have hi :=
    (Bundle.contMDiffAt_totalSpace (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace (𝓡 3)) (IM := (𝓡 3).tangent) (IB := (𝓡 3)) (n := ∞)).mp
      (show ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞
        (fun u : TangentBundle (𝓡 3) (Complement K) => u) u0 from contMDiffAt_id)
  have hcLift : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        (⟨u.proj, complementCoordinateFrame K z0 u.proj a⟩ :
          TangentBundle (𝓡 3) (Complement K))) u0 :=
    (complementCoordinateFrame_contMDiff K z0 a).contMDiffAt.comp u0 hi.1
  have hsum := (patchedConeInner_quadratic_contMDiff K nu).contMDiffAt.comp u0
    (cp140_metric_coordinate_sumLift_contMDiffAt K z0 a u0)
  have hconst := (patchedConeInner_quadratic_contMDiff K nu).contMDiffAt.comp u0 hcLift
  have hquad : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) =>
        patchedConeInner K nu u.proj u.2 u.2) u0 :=
    (patchedConeInner_quadratic_contMDiff K nu).contMDiffAt
  have hhalf : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 3) (Complement K) => (2 : ℝ)⁻¹) u0 :=
    contMDiffAt_const
  exact ((hsum.sub hconst).sub hquad).mul hhalf

private theorem cp140_step23_smulRight_normedWithinAt :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (U : Set (Complement K)) (p : Complement K)
    (a : Complement K → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (sigma : Complement K → HilbertSU2)
    (ha : ContMDiffWithinAt (𝓡 3)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞ a U p)
    (hsigma : ContMDiffWithinAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ sigma U p),
  ContMDiffWithinAt (𝓡 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2) ∞
    (fun q => (a q).smulRight (sigma q)) U p := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K U p a sigma ha hsigma
  have hmul : ContDiff ℝ ∞
      (fun x : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) × HilbertSU2 =>
        x.1.smulRight x.2) :=
    (isBoundedBilinearMap_smulRight
      (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := HilbertSU2)).contDiff
  exact hmul.comp_contMDiffWithinAt (ha.prodMk_space hsigma)

private theorem cp140_step23_metric_uncurry_to_HomBundle :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle) (a : ComplementCoordinates),
  ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
    (fun u : TangentBundle (𝓡 3) (Complement K) =>
      patchedConeFlat K nu z0 u.proj
        (complementCoordinateFrame K z0 u.proj a) u.2) →
  ContMDiff (𝓡 3)
    ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
    (fun p : Complement K =>
      (⟨p, patchedConeFlat K nu z0 p (complementCoordinateFrame K z0 p a)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] ℝ))) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 a hEval p
  refine (contMDiffAt_hom_bundle
    (fun q : Complement K =>
      (⟨q, patchedConeFlat K nu z0 q (complementCoordinateFrame K z0 q a)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (fun r : Complement K => TangentSpace (𝓡 3) r →L[ℝ] ℝ)))).2
    ⟨contMDiffAt_id, ?_⟩
  have hFinite
      (F : Complement K → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (hF : ∀ w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => F q w) p) :
      ContMDiffAt (𝓡 3)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞ F p := by
    apply contMDiffAt_iff_source.mpr
    apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
    apply contDiffWithinAt_clm_apply.mpr
    intro w
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (contMDiffAt_iff_source.mp (hF w))
  apply hFinite
  intro w
  let e := trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3)) p
  have he : p ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt
      (F := EuclideanSpace ℝ (Fin 3))
      (E := fun q : Complement K => TangentSpace (𝓡 3) q) (b := p)
  have hSinv : ContMDiffAt
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (𝓡 3).tangent ∞ e.toOpenPartialHomeomorph.symm
      (p, w) :=
    (e.contMDiffOn_symm (IB := 𝓡 3) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr he))
  have hEvalW := hEval.contMDiffAt.comp p
    (hSinv.comp p (contMDiffAt_id.prodMk contMDiffAt_const))
  apply hEvalW.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with q hq
  dsimp only [Function.comp_apply, id]
  rw [ContinuousLinearMap.inCoordinates_eq hq (by simp)]
  rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) q hq w]
  simp [e]
  rfl

private theorem cp140_step23_local_HomBundle_smulRight :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (U : Set (Complement K))
    (alpha : ConeSmoothOneForm K ℝ) (sigma : Complement K → HilbertSU2)
    (hsigma : ContMDiffOn (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ sigma U),
  ContMDiffOn (𝓡 3)
    ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)) ∞
    (fun p : Complement K =>
      (⟨p, (alpha p).smulRight (sigma p)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
          (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] HilbertSU2))) U := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K U alpha sigma hsigma p hp
  let fa := fun q : Complement K =>
    (⟨q, alpha q⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (fun r : Complement K => TangentSpace (𝓡 3) r →L[ℝ] ℝ))
  have ha := (contMDiffWithinAt_hom_bundle fa).1
    (alpha.contMDiff_toFun.contMDiffOn p hp)
  have hcoord := cp140_step23_smulRight_normedWithinAt K U p
    (fun q => ContinuousLinearMap.inCoordinates
      (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3))
      ℝ (Bundle.Trivial (Complement K) ℝ) p q p q (alpha q))
    sigma ha.2 (hsigma p hp)
  refine (contMDiffWithinAt_hom_bundle
    (fun q : Complement K =>
      (⟨q, (alpha q).smulRight (sigma q)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] HilbertSU2)
          (fun r : Complement K => TangentSpace (𝓡 3) r →L[ℝ] HilbertSU2)))).2
    ⟨contMDiffWithinAt_id, ?_⟩
  refine hcoord.congr_of_eventuallyEq_of_mem ?_ hp
  apply Filter.Eventually.of_forall
  intro q
  ext w
  have htrivH :
      trivializationAt HilbertSU2 (fun _ : Complement K => HilbertSU2) p =
        Bundle.Trivial.trivialization (Complement K) HilbertSU2 := rfl
  have htrivR :
      trivializationAt ℝ (Bundle.Trivial (Complement K) ℝ) p =
        Bundle.Trivial.trivialization (Complement K) ℝ := rfl
  simp only [ContinuousLinearMap.inCoordinates, htrivH, htrivR,
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]

private theorem actual_globally_smooth_compact_dual_test_packing :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K)
    (hnu : 0 < nu) (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (c : ℝ≥0) (hc : 0 < (c : ℝ)) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hphi : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi)
    (hcompact : HasCompactSupport phi)
    (hsupport : tsupport phi ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2)),
  ∃ beta : ConeSmoothOneForm K _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
    (∀ p : Complement K,
      beta p = cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v p) ∧
    HasCompactSupport (fun p : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta p)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu z0 A hA hAr hflat b p0 hnu R hR hguard c hc k phi v hphi hcompact hsupport
  let U : Set (Complement K) := (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)
  let psi : Complement K → ℝ := fun p =>
    phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) /
      ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)
  let s : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 := fun p =>
    (patchedConeFlat K nu z0 p
      (complementCoordinateFrame K z0 p
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)))).smulRight
      (cp140_step23_sigma K z0 A hA hAr hflat b p0 v p)
  have hsigma := cp140_step23_sigma_contMDiffOn K z0 A hA hAr hflat b p0 v
  change ∃ beta : ConeSmoothOneForm K HilbertSU2,
    (∀ p : Complement K, beta p = psi p • s p) ∧
    HasCompactSupport (fun p : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta p))
  have hgeometry := cp140_support_geometry K z0 p0 R hR hguard
    phi hcompact hsupport nu c
  refine cp140_step23_pack_smul_of_local_support K U psi s ?_ ?_ ?_ ?_ ?_
  · exact (complementSimplyConnectedOpenCover K).isOpen_baseSet
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)
  · have hchi : ContMDiff (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0) := by
      change ContMDiff (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞
        (fun p : Complement K => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
          (complementCoordinates K z0 p) - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0)
      exact (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.contDiff.contMDiff.comp
        (complementCoordinates_contMDiff K z0)).sub contMDiff_const
    have hnum := hphi.contMDiff.comp hchi
    have hden : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun p : Complement K => (c : ℝ) * nativeConeCoordinateDensity K nu z0 p) :=
      contMDiff_const.mul (nativeConeCoordinateDensity_contMDiff K hnu.ne' z0)
    exact (hnum.div₀ hden (fun p => mul_ne_zero hc.ne'
      (nativeConeCoordinateDensity_pos K hnu.ne' z0 p).ne')).contMDiffOn
  · exact hgeometry.2.2.2.1.trans hgeometry.2.1
  · let a : ComplementCoordinates := WithLp.toLp 2 (
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
    let alpha : ConeSmoothOneForm K ℝ :=
      ⟨(fun p => patchedConeFlat K nu z0 p (complementCoordinateFrame K z0 p a)),
        cp140_step23_metric_uncurry_to_HomBundle K nu z0 a
          (cp140_metricFlat_coordinate_uncurry_contMDiff K nu z0 a)⟩
    have halpha (q : Complement K) :
        alpha q = patchedConeFlat K nu z0 q
          (complementCoordinateFrame K z0 q a) := by
      rfl
    simpa only [halpha, s, a] using
      (cp140_step23_local_HomBundle_smulRight K U alpha
        (cp140_step23_sigma K z0 A hA hAr hflat b p0 v) hsigma)
  · exact hgeometry.2.2.2.2

private theorem cp140_step23_scalar_chain_frame :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (p : Complement K) (u : ComplementCoordinates),
  mvfderiv (𝓡 3)
      (fun q => phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 q)) p
      (complementCoordinateFrame K z0 p u) =
    fderiv ℝ phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p)
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE u) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K z0 p0 phi hphi p u
  let CE :
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 ≃L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
  let center := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0
  let kappa : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 :=
    complementCoordinates K z0
  let F : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 → ℝ := fun z => phi (CE z - center)
  have hFCont : ContDiff ℝ ∞ F :=
    hphi.comp (CE.toContinuousLinearMap.contDiff.sub contDiff_const)
  have hFM : MDifferentiableAt 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3) 𝓘(ℝ, ℝ)
      F (kappa p) := hFCont.contMDiff.mdifferentiable (by simp) (kappa p)
  have hkappa : MDifferentiableAt (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3)
      kappa p := (complementCoordinates_contMDiff K z0).mdifferentiable (by simp) p
  have hFD : HasFDerivAt F
      ((fderiv ℝ phi (CE (kappa p) - center)).comp CE.toContinuousLinearMap)
      (kappa p) :=
    ((hphi.differentiable (by simp) (CE (kappa p) - center)).hasFDerivAt).comp
      (kappa p) (CE.toContinuousLinearMap.hasFDerivAt.sub_const center)
  have hcomp := mvfderiv_comp_apply (f := kappa) (g := F) p hFM hkappa
    (complementCoordinateFrame K z0 p u.ofLp)
  have hvelocity : mvfderiv (𝓡 3) kappa p
      (complementCoordinateFrame K z0 p u.ofLp) = u.ofLp :=
    complementCoordinateFrame_velocity K z0 p u.ofLp
  change mvfderiv (𝓡 3) (F ∘ kappa) p
      (complementCoordinateFrame K z0 p u.ofLp) =
    fderiv ℝ phi (CE (kappa p) - center) (CE u.ofLp)
  calc
    _ = fderiv ℝ F (kappa p) (mvfderiv (𝓡 3) kappa p
        (complementCoordinateFrame K z0 p u.ofLp)) := by
      rw [hcomp, mvfderiv_eq_fderiv]
      rfl
    _ = fderiv ℝ F (kappa p) u.ofLp := by rw [hvelocity]
    _ = fderiv ℝ phi (CE (kappa p) - center) (CE u.ofLp) := by
      rw [hFD.fderiv]
      rfl

private theorem cp140_step23_packedDualTest_divergence :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b p0 : Complement K) (hnu : 0 < nu)
    (c : ℝ≥0) (hc : 0 < (c : ℝ)) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (beta : ConeSmoothOneForm K _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hbeta : ∀ q : Complement K,
      beta q = cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat
        b p0 c k phi v q)
    (p : Complement K)
    (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)),
  coneSmoothCoordinateDivergence K hnu.ne' z0
      (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta p =
    ((((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)⁻¹) *
      fderiv ℝ phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p)
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) •
      cp140_step23_sigma K z0 A hA hAr hflat b p0 v p := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hAr hflat b p0 hnu c hc k phi hphi v beta hbeta p hp
  let rho : Complement K → ℝ := nativeConeCoordinateDensity K nu z0
  let chi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
  let a : ComplementCoordinates := WithLp.toLp 2 (
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
  let sigma : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 :=
    cp140_step23_sigma K z0 A hA hAr hflat b p0 v
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr
  let D : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 →L[ℝ] ℝ := fderiv ℝ phi (chi p)
  have hU : IsOpen ((complementSimplyConnectedOpenCover K).baseSet
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)) :=
    (complementSimplyConnectedOpenCover K).isOpen_baseSet _
  have hsigmaAt : ContMDiffAt (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) ∞ sigma p :=
    (cp140_step23_sigma_contMDiffOn K z0 A hA hAr hflat b p0 v).contMDiffAt
      (hU.mem_nhds hp)
  have hsigmaSection : ContMDiffAt (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)) ∞
      (fun q => (⟨q, sigma q⟩ : TotalSpace _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
        (Bundle.Trivial (Complement K) _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2))) p := by
    rw [contMDiffAt_section]
    simpa using hsigmaAt
  have hsigmaD : MDifferentiableAt (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2))
      (fun q => (⟨q, sigma q⟩ : TotalSpace _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
        (Bundle.Trivial (Complement K) _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2))) p :=
    hsigmaSection.mdifferentiableAt (by simp)
  have hcoords := complementCoordinates_contMDiff K z0
  have hCE : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.toContinuousLinearMap.contDiff.contMDiff
  have hchi : ContMDiff (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞ chi := by
    change ContMDiff (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞
      (fun q => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (complementCoordinates K z0 q) -
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0)
    exact (hCE.comp hcoords).sub contMDiff_const
  have hphiChi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun q => phi (chi q)) p :=
    (hphi.contMDiff.comp hchi).mdifferentiable (by simp) p
  have hflux (i : Fin 3) :
      (fun q : Complement K => rho q • beta q (nativeConeRaisedCoordinate K nu z0 q i)) =
        (fun q => (((a i / (c : ℝ)) * phi (chi q)) • sigma q)) := by
    funext q
    rw [hbeta q]
    simpa only [rho, a, chi, sigma] using
      (cp140_step23_rawDualTest_weighted_flux
        K z0 A hA hAr hflat b p0 hnu c hc k phi v q i)
  have hcoeff (i : Fin 3) :
      mvfderiv (𝓡 3) (fun q => (a i / (c : ℝ)) * phi (chi q)) p
          (complementCoordinateFrame K z0 p (Pi.single i 1)) =
        (a i / (c : ℝ)) * D
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
            (Pi.single i 1)) := by
    have hchain := cp140_step23_scalar_chain_frame K z0 p0 phi hphi p
      (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
    have hchain' :
        mvfderiv (𝓡 3) (fun q => phi (chi q)) p
            (complementCoordinateFrame K z0 p (Pi.single i 1)) =
          D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
            (Pi.single i 1)) := by
      simpa only [chi, D] using hchain
    change mvfderiv (𝓡 3)
        ((fun _ : Complement K => a i / (c : ℝ)) * (fun q => phi (chi q))) p
          (complementCoordinateFrame K z0 p (Pi.single i 1)) =
        (a i / (c : ℝ)) * D
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
            (Pi.single i 1))
    rw [mvfderiv_mul mdifferentiableAt_const hphiChi, mvfderiv_const]
    simp only [smul_zero, add_zero, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hchain']
  have hterm (i : Fin 3) :
      cov (fun q => rho q • beta q (nativeConeRaisedCoordinate K nu z0 q i)) p
          (complementCoordinateFrame K z0 p (Pi.single i 1)) =
        ((a i / (c : ℝ)) * D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (Pi.single i 1))) • sigma p := by
    rw [hflux i]
    have hfi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun q => (a i / (c : ℝ)) * phi (chi q)) p :=
      mdifferentiableAt_const.mul hphiChi
    rw [coneCovariant_smul_apply K cov
      (fun q => (a i / (c : ℝ)) * phi (chi q)) sigma p hfi hsigmaD]
    have hparallel : cov sigma p
        (complementCoordinateFrame K z0 p (Pi.single i 1)) = 0 :=
      cp140_step23_sigma_parallel K z0 A hA hAr hflat b p0 v p hp _
    rw [hparallel]
    simp only [smul_zero, zero_add]
    rw [hcoeff i]
  have ha :
      (∑ i : Fin 3, a.ofLp i •
        (Pi.single i (1 : ℝ) :
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3)) =
        a.ofLp := by
    ext j
    simp [Pi.single_apply]
  have hsum :
      (∑ i : Fin 3, (a i / (c : ℝ)) * D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (Pi.single i 1))) =
        (c : ℝ)⁻¹ * D ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k) := by
    calc
      _ = (c : ℝ)⁻¹ * ∑ i : Fin 3, a i * D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE (Pi.single i 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [div_eq_mul_inv]
        ring
      _ = (c : ℝ)⁻¹ * D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE a) := by
        congr 1
        have heval := congrArg (fun u => D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE u)) ha
        simpa only [map_sum, map_smul, smul_eq_mul] using heval
      _ = _ := by
        rw [show _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE a =
          (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k from
            _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.apply_symm_apply _]
  rw [coneSmoothCoordinateDivergence_apply]
  change (rho p)⁻¹ •
      (∑ i : Fin 3,
        cov (fun q => rho q • beta q (nativeConeRaisedCoordinate K nu z0 q i))
          p (complementCoordinateFrame K z0 p (Pi.single i 1))) =
    (((c : ℝ) * rho p)⁻¹ * D
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) • sigma p
  have hsumCov :
      (∑ i : Fin 3,
        cov (fun q => rho q • beta q (nativeConeRaisedCoordinate K nu z0 q i))
          p (complementCoordinateFrame K z0 p (Pi.single i 1))) =
        ∑ i : Fin 3,
          ((a i / (c : ℝ)) * D (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
            (Pi.single i 1))) • sigma p := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i
  rw [hsumCov, ← Finset.sum_smul, hsum, smul_smul]
  congr 1
  change (rho p)⁻¹ * ((c : ℝ)⁻¹ * D
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) =
    (((c : ℝ) * rho p)⁻¹) * D
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
  have hrho : rho p ≠ 0 := (nativeConeCoordinateDensity_pos K hnu.ne' z0 p).ne'
  field_simp [hc.ne', hrho]
  <;> ring

private theorem cp140_contraction_metric_dual :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p : Complement K)
    (eta : TangentSpace (𝓡 3) p →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (u : TangentSpace (𝓡 3) p) (sigma : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
  nativeConeOneFormInner K nu z0 p eta
    ((patchedConeFlat K nu z0 p u).smulRight sigma) =
      inner ℝ (eta u) sigma := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu hnu z0 p eta u sigma
  have hflat (i : Fin 3) :
      patchedConeFlat K nu z0 p u
        (nativeConeRaisedCoordinate K nu z0 p i) =
          nativeCoordinateCovector K z0 p i u := by
    rw [patchedConeFlat_apply,
      patchedConeInner_symmetric K nu p u
        (nativeConeRaisedCoordinate K nu z0 p i)]
    change patchedConeInner K nu p
      (patchedConeSharp K nu z0 p (nativeCoordinateCovector K z0 p i)) u =
        nativeCoordinateCovector K z0 p i u
    exact patchedConeInner_sharp K hnu z0 p
      (nativeCoordinateCovector K z0 p i) u
  rw [nativeConeOneFormInner_coordinate K hnu z0 p]
  simp_rw [ContinuousLinearMap.smulRight_apply, hflat, inner_smul_right]
  calc
    (∑ i : Fin 3, nativeCoordinateCovector K z0 p i u *
        inner ℝ
          (eta (complementCoordinateFrame K z0 p (Pi.single i 1))) sigma) =
      inner ℝ
        (eta (∑ i : Fin 3, nativeCoordinateCovector K z0 p i u •
          complementCoordinateFrame K z0 p (Pi.single i 1))) sigma := by
            simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
    _ = inner ℝ (eta u) sigma := by
      rw [nativeCoordinateFrame_expansion K z0 p u]

private theorem cp140_contraction_rawDualTest :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (hnu : nu ≠ 0) (c : ℝ≥0) (k : Fin 3) (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (p : Complement K)
    (eta : TangentSpace (𝓡 3) p →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
  nativeConeOneFormInner K nu z0 p eta
      (cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v p) =
    (phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) /
      ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)) *
    inner ℝ
      (eta (complementCoordinateFrame K z0 p
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))))
      (cp140_step23_sigma K z0 A hA hAr hflat b p0 v p) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu z0 A hA hAr hflat b p0 hnu c k phi v p eta
  let amp : ℝ := phi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p) /
    ((c : ℝ) * nativeConeCoordinateDensity K nu z0 p)
  let u : TangentSpace (𝓡 3) p := complementCoordinateFrame K z0 p
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k))
  let sigma : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := cp140_step23_sigma K z0 A hA hAr hflat b p0 v p
  change nativeConeOneFormInner K nu z0 p eta
      (amp • ((patchedConeFlat K nu z0 p u).smulRight sigma)) =
    amp * inner ℝ (eta u) sigma
  have hhom : nativeConeOneFormInner K nu z0 p eta
        (amp • ((patchedConeFlat K nu z0 p u).smulRight sigma)) =
      amp * nativeConeOneFormInner K nu z0 p eta
        ((patchedConeFlat K nu z0 p u).smulRight sigma) := by
    rw [nativeConeOneFormInner_coordinate K hnu z0 p,
      nativeConeOneFormInner_coordinate K hnu z0 p]
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right, Finset.mul_sum]
  rw [hhom, cp140_contraction_metric_dual K hnu z0 p eta u sigma]

private theorem cp140_contraction_coordinate_Psi :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0),
  complementCoordinates K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) =
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm (x + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 x hx
  classical
  rw [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi, dif_pos hx]
  have h := congrArg
    (fun y : complementCoordinateOpen K z0 => (y.val : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3))
    ((complementCoordinateDiffeomorph K z0).apply_symm_apply
      ⟨_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm (x + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0), hx⟩)
  simpa only [complementCoordinateDiffeomorph_apply] using h

private theorem cp140_contraction_chi_Psi :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0),
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) = x := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 x hx
  change _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
    (complementCoordinates K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)) -
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0 = x
  rw [cp140_contraction_coordinate_Psi K z0 p0 x hx]
  simp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.apply_symm_apply, add_sub_cancel_right]

private theorem cp140_contraction_Psi_contMDiffAt :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0),
  ContMDiffAt 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (𝓡 3) ∞ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0) x := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 x hx
  classical
  let Omega := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0
  let f : Omega → complementCoordinateOpen K z0 := fun y =>
    ⟨_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((y : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0), y.property⟩
  have hval : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ∞
      (fun y : Omega => (y : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)) := contMDiff_subtype_val
  have hlinear : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3) ∞
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm.contDiff.contMDiff
  have harg : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3) ∞
      (fun y : Omega => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm
        ((y : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) + _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0)) :=
    hlinear.comp (hval.add contMDiff_const)
  have hf : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (complementCoordinateOpen K z0) f).mp harg
  have hPsiOnSubtype : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (𝓡 3) ∞
      (fun y : Omega => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 y.val) := by
    have hcompose : ContMDiff 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (𝓡 3) ∞
        ((complementCoordinateDiffeomorph K z0).symm ∘ f) :=
      (complementCoordinateDiffeomorph K z0).symm.contMDiff.comp hf
    refine hcompose.congr
      (f₁ := fun y : Omega => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 y.val) ?_
    intro y
    have hy : y.val ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 := y.property
    dsimp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi, Function.comp_apply, f]
    rw [dif_pos hy]
  apply (contMDiffAt_subtype_iff
    (U := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0) (f := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0)
    (x := ⟨x, hx⟩)).mp
  exact hPsiOnSubtype.contMDiffAt

private theorem cp140_contraction_coordinateVector :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle) (p0 : Complement K)
    (k : Fin 3) (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0),
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoordinateVector K z0 p0 k x =
    complementCoordinateFrame K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 p0 k x hx
  let e : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  let L : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE.symm.toContinuousLinearMap
  let a0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 p0
  have hPsi : MDifferentiableAt 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (𝓡 3) (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0) x :=
    (cp140_contraction_Psi_contMDiffAt K z0 p0 x hx).mdifferentiableAt (by simp)
  have hKappa : MDifferentiableAt (𝓡 3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3)
      (complementCoordinates K z0) (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) :=
    (complementCoordinates_contMDiff K z0).contMDiffAt.mdifferentiableAt (by simp)
  have haff : HasFDerivAt (fun y : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 => L (y + a0)) L x := by
    simpa only [map_add] using (L.hasFDerivAt (x := x)).add_const (L a0)
  have hEq : (fun y : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 =>
      complementCoordinates K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 y)) =ᶠ[𝓝 x]
        (fun y => L (y + a0)) := by
    filter_upwards [(_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0).isOpen.mem_nhds hx] with y hy
    exact cp140_contraction_coordinate_Psi K z0 p0 y hy
  have hActual := haff.hasMFDerivAt.congr_of_eventuallyEq_abuse hEq
  have hderiv : mfderiv 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) 𝓘(ℝ, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3)
      (fun y => complementCoordinates K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 y)) x = L :=
    hActual.mfderiv
  have hchain := mfderiv_comp (x := x) hKappa hPsi
  have hmap := congrArg (fun q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeChartR3 => q e)
    (hchain.symm.trans hderiv)
  apply complementCoordinateDerivative_injective K z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
  rw [complementCoordinateFrame_velocity]
  exact hmap

private theorem cp140_contraction_coeff_pairing :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (Neta : NativeField K) (k : Fin 3) (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
    (hx : x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
  inner ℝ
      ((Neta (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)).2 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoordinateVector K z0 p0 k x))
      (cp140_step23_sigma K z0 A hA hAr hflat b p0 v (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)) =
    inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K z0 A hA hAr hreg hflat b p0 Neta k x hx v
  classical
  let g : Matrix2 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix K A hA hreg hflat b p0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
  let w : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := (Neta (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)).2 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoordinateVector K z0 p0 k x)
  have hsigma :
      cp140_step23_sigma K z0 A hA hAr hflat b p0 v (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) =
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g v := by
    rfl
  have hcoeff : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x =
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm w := by
    simp only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients, dif_pos hx, g, w]
  change inner ℝ w
      (cp140_step23_sigma K z0 A hA hAr hflat b p0 v (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)) =
    inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v
  rw [hsigma, hcoeff]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).inner_map_map ((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm w) v

private theorem cp140_contraction_rawDualTest_at_Psi :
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
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (c : ℝ≥0) (k : Fin 3) (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (Neta : NativeField K) (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
    (hx : x ∈ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2)),
  nativeConeOneFormInner K nu z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)
      ((Neta (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)).2)
      (cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)) =
    (phi x / ((c : ℝ) * nativeConeCoordinateDensity K nu z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))) *
      inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro K nu hnu z0 A hA hAr hreg hflat b p0 R hR hguard c k phi v Neta x hx
  have hxR : x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R := by
    change dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ≤ R
    have hx' : dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) < R / 2 := hx
    linarith
  have hxPatch := hguard hxR
  have hxOmega := cp140_support_patch_subset_domain K z0 p0 hxPatch
  have hraw := cp140_contraction_rawDualTest K z0 A hA hAr hflat b p0
    hnu.ne' c k phi v (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) ((Neta (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)).2)
  have hvector := cp140_contraction_coordinateVector K z0 p0 k x hxOmega
  have hpair := cp140_contraction_coeff_pairing K z0 A hA hAr hreg hflat b p0
    Neta k x hxPatch v
  rw [cp140_contraction_chi_Psi K z0 p0 x hxOmega, ← hvector, hpair] at hraw
  exact hraw

private theorem cp140_step23_packedDualTest_divergence_support :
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
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (c : ℝ≥0) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hcompact : HasCompactSupport phi)
    (hsupport : tsupport phi ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))
    (beta : ConeSmoothOneForm K _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hbeta : ∀ q : Complement K,
      beta q = cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat
        b p0 c k phi v q),
  let C := (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0) '' tsupport phi
  let D := coneSmoothCoordinateDivergence K hnu.ne' z0
    (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta
  tsupport (fun p : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta p)) ⊆ C ∧
    tsupport (fun p : Complement K => D p) ⊆ C ∧
    ∀ p : Complement K,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0 p ∉ tsupport phi →
      beta p = 0 ∧ D p = 0 := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu hnu z0 A hA hAr hflat b p0 R hR hguard c k phi v hcompact
    hsupport beta hbeta
  let chi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
  let Psi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0
  let C := Psi '' tsupport phi
  let D := coneSmoothCoordinateDivergence K hnu.ne' z0
    (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta
  change tsupport (fun p : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta p)) ⊆ C ∧
    tsupport (fun p : Complement K => D p) ⊆ C ∧
    ∀ p : Complement K, chi p ∉ tsupport phi → beta p = 0 ∧ D p = 0
  rcases cp140_support_geometry K z0 p0 R hR hguard phi hcompact hsupport nu c with
    ⟨hC, hCU, hnumC, hampC, hampCompact⟩
  have hClosedC : IsClosed C := hC.isClosed
  have hNumerator : tsupport (fun q : Complement K => phi (chi q)) ⊆ C := hnumC
  have hBetaZero (q : Complement K) (hq : q ∉ C) : beta q = 0 := by
    have hphi : phi (chi q) = 0 := by
      by_contra hz
      have hqs : q ∈ tsupport (fun r : Complement K => phi (chi r)) :=
        subset_closure hz
      exact hq (hNumerator hqs)
    rw [hbeta q]
    exact cp140_step23_rawDualTest_zero K z0 A hA hAr hflat b p0 c k phi v q hphi
  have hBetaSupport : tsupport (fun q : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta q)) ⊆ C := by
    apply closure_minimal ?_ hClosedC
    intro q hq
    by_contra hqC
    exact hq (hBetaZero q hqC)
  have hDivZero (q : Complement K) (hq : q ∉ C) : D q = 0 := by
    apply coneSmoothCoordinateDivergence_eq_zero_of_eventually_zero
      K hnu.ne' z0 A hA hAr beta
    have hqs : q ∉ tsupport (fun r : Complement K =>
      (show (EuclideanSpace ℝ (Fin 3) →L[ℝ] _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) from beta r)) :=
      fun h => hq (hBetaSupport h)
    exact notMem_tsupport_iff_eventuallyEq.mp hqs
  have hDivSupport : tsupport (fun q : Complement K => D q) ⊆ C := by
    apply closure_minimal ?_ hClosedC
    intro q hq
    by_contra hqC
    exact hq (hDivZero q hqC)
  have hPhiDomain (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ tsupport phi) :
      x ∈ _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 := by
    apply cp140_support_patch_subset_domain K z0 p0
    apply hguard
    apply Metric.mem_closedBall.mpr
    exact (le_of_lt (Metric.mem_ball.mp (hsupport hx))).trans (by linarith)
  have hCChi (q : Complement K) (hq : q ∈ C) : chi q ∈ tsupport phi := by
    rcases hq with ⟨x, hx, rfl⟩
    change _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) ∈ tsupport phi
    rw [cp140_contraction_chi_Psi K z0 p0 x (hPhiDomain x hx)]
    exact hx
  refine ⟨hBetaSupport, hDivSupport, ?_⟩
  intro p hp
  have hpC : p ∉ C := fun h => hp (hCChi p h)
  exact ⟨hBetaZero p hpC, hDivZero p hpC⟩

private theorem cp140_measure_map_density_cancel :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (M X : Type) [MeasurableSpace M] [MeasurableSpace X]
    (μ : Measure M) (ν : Measure X) (chi : M → X) (Psi : X → M)
    (Omega B : Set X) (J : X → ℝ≥0∞) (w : X → ℝ)
    (hchi : MeasurableEmbedding chi) (hleft : Function.LeftInverse Psi chi)
    (hOmega : MeasurableSet Omega) (hB : MeasurableSet B) (hBOmega : B ⊆ Omega)
    (hmap : Measure.map chi μ = (ν.withDensity J).restrict Omega)
    (hJ : AEMeasurable J (ν.restrict B))
    (hJtop : ∀ᵐ x ∂ν.restrict B, J x < (⊤ : ℝ≥0∞))
    (hJreal : ∀ x ∈ B, (J x).toReal = w x)
    (hw : ∀ x ∈ B, w x ≠ 0)
    (F : M → ℝ) (f : X → ℝ)
    (hout : ∀ x ∈ Omega, x ∉ B → F (Psi x) = 0)
    (hon : ∀ x ∈ B, F (Psi x) = (w x)⁻¹ * f x),
  (∫ p, F p ∂μ) = ∫ x in B, f x ∂ν := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  intro M X _ _ μ ν chi Psi Omega B J w hchi hleft hOmega hB hBOmega
    hmap hJ hJtop hJreal hw F f hout hon
  calc
    (∫ p, F p ∂μ) = ∫ x, F (Psi x) ∂Measure.map chi μ := by
      symm
      calc
        (∫ x, F (Psi x) ∂Measure.map chi μ) =
            ∫ p, F (Psi (chi p)) ∂μ := hchi.integral_map (fun x => F (Psi x))
        _ = ∫ p, F p ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun p => congrArg F (hleft p)
    _ = ∫ x in Omega, F (Psi x) ∂ν.withDensity J := by rw [hmap]
    _ = ∫ x in Omega, B.indicator (fun x => F (Psi x)) x ∂ν.withDensity J := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hOmega] with x hxOmega
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
      · rw [hout x hxOmega hxB, Set.indicator_of_notMem hxB]
    _ = ∫ x in B, F (Psi x) ∂ν.withDensity J := by
      rw [setIntegral_indicator hB, Set.inter_eq_right.mpr hBOmega]
    _ = ∫ x in B, (J x).toReal * F (Psi x) ∂ν := by
      simpa only [smul_eq_mul] using
        (setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          hJ hJtop (fun x => F (Psi x)) hB)
    _ = ∫ x in B, f x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB] with x hxB
      rw [hJreal x hxB, hon x hxB]
      field_simp [hw x hxB]


private theorem cp140_measure_cancel_actual_pairing :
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
    (hA : ∀ p w, A p w ∈ su2)
    (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b p0 : Complement K)
    (R : ℝ) (hR : 0 < R)
    (hguard : Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0)
    (c : ℝ≥0) (hc : 0 < (c : ℝ)) (k : Fin 3)
    (phi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hcompact : HasCompactSupport phi)
    (hsupport : tsupport phi ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))
    (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (Neta : NativeField K) (beta : ConeSmoothOneForm K _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2)
    (hbeta : ∀ q : Complement K,
      beta q = cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat
        b p0 c k phi v q)
    (hmap : Measure.map (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0)
        (patchedConeMeasure K nu) =
      ((volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3).withDensity
        (fun x => (c : ℝ≥0∞) * ENNReal.ofReal
          (nativeConeCoordinateDensity K nu z0 (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x)))).restrict
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0 : Set _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3))
    (hpair :
      (∫ p, inner ℝ (xi p)
        (coneSmoothCoordinateDivergence K hnu.ne' z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta p)
        ∂patchedConeMeasure K nu) =
      -(∫ p, coloredCometric K nu z0 p (Neta p).2 (beta p)
        ∂patchedConeMeasure K nu)),
  let Xi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      ((complementTransportedFrame K A hA hAr hflat b
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) : Matrix2)⁻¹)
      (xi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))
  (∫ x, inner ℝ (Xi x) v *
      fderiv ℝ phi x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
      ∂volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))) =
    -(∫ x, inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v * phi x
      ∂volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2))) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  intro K nu hnu z0 A hA hAr hreg hflat b p0 R hR hguard c hc k phi hphi
    hcompact hsupport v xi Neta beta hbeta hmap hpair
  let chi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p0
  let Psi := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0
  let Omega : Set _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0
  let B : Set _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2)
  let μ := patchedConeMeasure K nu
  let rho := nativeConeCoordinateDensity K nu z0
  let J : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ≥0∞ := fun x => (c : ℝ≥0∞) * ENNReal.ofReal (rho (Psi x))
  let w : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ := fun x => (c : ℝ) * rho (Psi x)
  let sigma := cp140_step23_sigma K z0 A hA hAr hflat b p0 v
  let divBeta := coneSmoothCoordinateDivergence K hnu.ne' z0
    (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hAr) beta
  let Xi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
      ((complementTransportedFrame K A hA hAr hflat b
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) (Psi x) : Matrix2)⁻¹) (xi (Psi x))
  let L : Complement K → ℝ := fun p => inner ℝ (xi p) (divBeta p)
  let Q : Complement K → ℝ := fun p => coloredCometric K nu z0 p (Neta p).2 (beta p)
  let l : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ := fun x => inner ℝ (Xi x) v *
    fderiv ℝ phi x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)
  let q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ := fun x =>
    inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v * phi x
  change (∫ x in B, l x ∂volume) = -(∫ x in B, q x ∂volume)
  have hOmega : MeasurableSet Omega := (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredDomain K z0 p0).isOpen.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBOmega : B ⊆ Omega := by
    intro x hx
    have hxR : x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R := by
      change dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ≤ R
      have hx' : dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) < R / 2 := hx
      linarith
    exact cp140_support_patch_subset_domain K z0 p0 (hguard hxR)
  have hPsiU (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ B) :
      Psi x ∈ (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) := by
    have hxR : x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R := by
      change dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) ≤ R
      have hx' : dist x (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) < R / 2 := hx
      linarith
    obtain ⟨p, hp, hpx⟩ := hguard hxR
    dsimp only [Psi]
    rw [← hpx, cp140_support_Psi_chi K z0 p0 p]
    exact hp
  have hchiPsi (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ Omega) : chi (Psi x) = x :=
    cp140_contraction_chi_Psi K z0 p0 x hx
  have hPsiCont : ContinuousOn Psi B := by
    intro x hx
    exact (cp140_contraction_Psi_contMDiffAt K z0 p0 x (hBOmega hx)).continuousAt.continuousWithinAt
  have hRhoCont : Continuous rho :=
    (nativeConeCoordinateDensity_contMDiff K hnu.ne' z0).continuous
  have hJ : AEMeasurable J ((volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3).restrict B) := by
    have hrho : AEMeasurable (fun x => rho (Psi x))
        ((volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3).restrict B) :=
      (hRhoCont.comp_continuousOn hPsiCont).aemeasurable hB
    exact aemeasurable_const.mul hrho.ennreal_ofReal
  have hJtop : ∀ᵐ x ∂((volume : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3).restrict B), J x < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun x => by
      change (c : ℝ≥0∞) * ENNReal.ofReal (rho (Psi x)) < (⊤ : ℝ≥0∞)
      exact ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := c))
        (ENNReal.ofReal_lt_top (r := rho (Psi x)))
  have hJreal
      (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
      (hx : x ∈ B) : (J x).toReal = w x := by
    have hrho : 0 ≤ rho (Psi x) :=
      (nativeConeCoordinateDensity_pos K hnu.ne' z0 (Psi x)).le
    change ((c : ℝ≥0∞) * ENNReal.ofReal (rho (Psi x))).toReal =
      (c : ℝ) * rho (Psi x)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hrho]
  have hw (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ B) : w x ≠ 0 :=
    (mul_pos hc (nativeConeCoordinateDensity_pos K hnu.ne' z0 (Psi x))).ne'
  have hzero := cp140_step23_packedDualTest_divergence_support
    K hnu z0 A hA hAr hflat b p0 R hR hguard c k phi v hcompact hsupport beta hbeta
  have hout (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hxOmega : x ∈ Omega) (hxB : x ∉ B) :
      L (Psi x) = 0 ∧ Q (Psi x) = 0 := by
    have hxSupport : chi (Psi x) ∉ tsupport phi := by
      intro hs
      apply hxB
      have hsB := hsupport hs
      rwa [hchiPsi x hxOmega] at hsB
    obtain ⟨hbetaZero, hdivZero⟩ := hzero.2.2 (Psi x) hxSupport
    constructor
    · change inner ℝ (xi (Psi x)) (divBeta (Psi x)) = 0
      rw [hdivZero, inner_zero_right]
    · change coloredCometric K nu z0 (Psi x) (Neta (Psi x)).2 (beta (Psi x)) = 0
      rw [hbetaZero, coloredCometric_frame K hnu.ne' z0 (Psi x)]
      simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Finset.sum_const_zero]
  have honL (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ B) : L (Psi x) = (w x)⁻¹ * l x := by
    have hdiv := cp140_step23_packedDualTest_divergence
      K z0 A hA hAr hflat b p0 hnu c hc k phi hphi v beta hbeta (Psi x) (hPsiU x hx)
    have hchiPsiFull :
        _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
          K z0 p0 (Psi x) = x := by
      simpa only [chi] using hchiPsi x (hBOmega hx)
    have hdiv' : divBeta (Psi x) =
        ((w x)⁻¹ * fderiv ℝ phi x
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k)) • sigma (Psi x) := by
      simpa only [divBeta, w, rho, sigma, hchiPsiFull] using hdiv
    let g : Matrix2 := (complementTransportedFrame K A hA hAr hflat b
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0) (Psi x) : Matrix2)
    have hg : Matrix.conjTranspose g * g = 1 ∧ g * Matrix.conjTranspose g = 1 := by
      simpa only [g, _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix] using
        (kphiNativeLocalGaugeMatrix_unitary K A hA hreg hflat b p0 (Psi x))
    have hinner : inner ℝ (xi (Psi x)) (sigma (Psi x)) = inner ℝ (Xi x) v := by
      change inner ℝ (xi (Psi x)) (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g v) =
        inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (g⁻¹) (xi (Psi x))) v
      rw [cp140_step4_inverseGauge_eq_symm g hg.1 hg.2]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).inner_map_map
          ((_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction g).symm (xi (Psi x))) v
    change inner ℝ (xi (Psi x)) (divBeta (Psi x)) = (w x)⁻¹ * l x
    rw [hdiv', inner_smul_right, hinner]
    dsimp only [l]
    ring
  have honQ (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (hx : x ∈ B) : Q (Psi x) = (w x)⁻¹ * q x := by
    have hcontraction := cp140_contraction_rawDualTest_at_Psi
      K hnu z0 A hA hAr hreg hflat b p0 R hR hguard c k phi v Neta x hx
    have hraw : Q (Psi x) = (phi x / w x) *
        inner ℝ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b p0 Neta k x) v := by
      change coloredCometric K nu z0 (Psi x) (Neta (Psi x)).2 (beta (Psi x)) = _
      rw [hbeta (Psi x), coloredCometric_frame K hnu.ne' z0 (Psi x)]
      change nativeConeOneFormInner K nu z0 (Psi x) (Neta (Psi x)).2
        (cp140_step23_rawDualTest K (nu := nu) z0 A hA hAr hflat b p0 c k phi v (Psi x)) = _
      exact hcontraction
    rw [hraw]
    dsimp only [q]
    rw [div_eq_mul_inv]
    ring
  have hchi : MeasurableEmbedding chi :=
    cp127_centeredCoordinates_measurableEmbedding K z0 p0
  have hleft : Function.LeftInverse Psi chi :=
    fun p => cp140_support_Psi_chi K z0 p0 p
  have hL : (∫ p, L p ∂μ) = ∫ x in B, l x ∂volume :=
    cp140_measure_map_density_cancel (Complement K) _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
      μ volume chi Psi Omega B J w hchi hleft hOmega hB hBOmega
      hmap hJ hJtop hJreal hw L l (fun x hx hxB => (hout x hx hxB).1) honL
  have hQ : (∫ p, Q p ∂μ) = ∫ x in B, q x ∂volume :=
    cp140_measure_map_density_cancel (Complement K) _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
      μ volume chi Psi Omega B J w hchi hleft hOmega hB hBOmega
      hmap hJ hJtop hJreal hw Q q (fun x hx hxB => (hout x hx hxB).2) honQ
  rw [← hL, ← hQ]
  exact hpair

theorem kphi_original_scalar_graph_local_weak_gradient :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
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
  ∀ (p0 : Complement K) (R : ℝ),
    0 < R →
    Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R ⊆
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p0 →
    let r := R / 2
    ∀ (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
      let Nxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p => (xi p, 0)
      ∀ (hNxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nxi)
        (Neta : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
        (hNeta : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Neta),
        (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nxi hNxi,
          -(_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Neta hNeta)) ∈ T.graph →
        let Xi : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 →
            _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2 := fun x =>
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
            ((complementTransportedFrame K A hA hAr hflat b
              (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)
              (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x) : Matrix2)⁻¹)
            (xi (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p0 x))
        Expected_cp133_ActualWeakPrimitive r
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
            K z0 A hA hreg hflat b p0 Neta) Xi := by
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
  intro p0 R hR hguard xi hNxi Neta hNeta hgraph
  have hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  have hlocalL2 := cp140_step4_actual_inverseGauge_scalar_L2
    K hnu z0 A hA hreg hflat b p0 R hR hguard xi hNxi
  refine ⟨?_, ?_, ?_⟩
  · simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix] using hlocalL2.1
  · simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeLocalGaugeMatrix] using hlocalL2.2
  · intro k phi v hphi hcompact hsupport
    obtain ⟨c, hc, hmap⟩ :=
      cp127_patchedMeasure_map_centered_nativeDensity K nu z0 p0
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
    have hpair := cp140_step1_scalar_graph_integral_pairing K hnu z0 A hA hAr
      xi hNxi Neta hNeta hgraph beta htestSupport
    have hflux (p : Complement K) (i : Fin 3) :=
      cp140_step23_rawDualTest_weighted_flux K z0 A hA hAr hflat b p0
        hnu c hcReal k phi v p i
    have hparallel (p : Complement K)
        (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0))
        (w : TangentSpace (𝓡 3) p) :=
      cp140_step23_sigma_parallel K z0 A hA hAr hflat b p0 v p hp w
    have hdiv (p : Complement K)
        (hp : p ∈ (complementSimplyConnectedOpenCover K).baseSet
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K p0)) :=
      cp140_step23_packedDualTest_divergence K z0 A hA hAr hflat b p0
        hnu c hcReal k phi hphi v beta hbeta p hp
    have hcontraction (x : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3)
        (hx : x ∈ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (R / 2)) :=
      cp140_contraction_rawDualTest_at_Psi K hnu z0 A hA hAr hreg hflat b p0
        R hR hguard c k phi v Neta x hx
    exact cp140_measure_cancel_actual_pairing K hnu z0 A hA hAr hreg hflat b p0
      R hR hguard c hcReal k phi hphi hcompact hsupport v xi Neta beta hbeta hmap hpair

end KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCohomologyComparison
