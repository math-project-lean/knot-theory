import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian
import KnotHolonomy.FullContracts20261013.IndexContracts
import Mathlib.Analysis.InnerProductSpace.LinearPMap

noncomputable section CP136CanonicalMatrixDictionaries
private abbrev kphi_scalarGraph_MatrixAddCommGroup : AddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  Matrix.normedAddCommGroup.toAddCommGroup
attribute [local instance] kphi_scalarGraph_MatrixAddCommGroup

private abbrev kphi_scalarGraph_MatrixModule : Module ℝ KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedSpace (R := ℝ)).toModule
attribute [local instance] kphi_scalarGraph_MatrixModule

private abbrev kphi_scalarGraph_MatrixTopology : TopologicalSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2).toUniformSpace.toTopologicalSpace
attribute [local instance] kphi_scalarGraph_MatrixTopology

private abbrev kphi_scalarGraph_MatrixChartedSpace : ChartedSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
attribute [local instance] kphi_scalarGraph_MatrixChartedSpace

private theorem kphi_scalarGraph_MatrixAddCommGroup_rfl :
    kphi_scalarGraph_MatrixAddCommGroup =
      (Matrix.normedAddCommGroup : NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2).toAddCommGroup := rfl

private theorem kphi_scalarGraph_MatrixModule_rfl :
    kphi_scalarGraph_MatrixModule =
      (Matrix.normedSpace (R := ℝ)).toModule := rfl

private theorem kphi_scalarGraph_MatrixTopology_rfl :
    kphi_scalarGraph_MatrixTopology =
      (Matrix.normedAddCommGroup : NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2).toUniformSpace.toTopologicalSpace := rfl

private theorem kphi_scalarGraph_MatrixChartedSpace_rfl :
    kphi_scalarGraph_MatrixChartedSpace = _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 := rfl
end CP136CanonicalMatrixDictionaries

attribute [local instance] kphi_scalarGraph_MatrixAddCommGroup
  kphi_scalarGraph_MatrixModule kphi_scalarGraph_MatrixTopology
  kphi_scalarGraph_MatrixChartedSpace

noncomputable section CP136ActualScalarGraph
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofContracts20261013
open KnotHolonomy.ProofContracts20261013.AnalyticTaskContracts
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph

def kphi_scalar_native_oneform (K : Representative)
    (a : ∀ p : Complement K, NativeOneForm K p) : NativeField K :=
  fun p => (0, a p)

/-- Actual degree-zero weak covariant derivative, tested on the original compact core. -/
def kphi_scalar_physical_weak_gradient
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p) : Prop :=
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  ∀ v : compactSmoothCore K nu z0,
    (∫ p, inner ℝ (f p)
        ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
        ∂patchedConeMeasure K nu) =
      -(∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu)

/-- Concrete representative relation in the existing H; no graph condition occurs here. -/
def kphi_actual_scalar_weak_gradient
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (xi eta : H K nu) : Prop :=
  ∃ (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)),
    toH K nu z0 (nativeZeroForm K f) hf = xi ∧
    toH K nu z0 (kphi_scalar_native_oneform K a) ha = eta ∧
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a

/-- Literal whole-function equations for the three concrete Data declarations. -/
theorem kphi_scalar_native_oneform_rfl :
    @kphi_scalar_native_oneform =
    (fun (K : Representative)
      (a : ∀ p : Complement K, NativeOneForm K p) =>
      (fun p : Complement K => ((0 : HilbertSU2), a p) : NativeField K)) := rfl

theorem kphi_scalar_physical_weak_gradient_rfl :
    @kphi_scalar_physical_weak_gradient =
    (fun (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z0 : Circle)
      (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (hA : ∀ p v, A p v ∈ su2)
      (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
      (f : Complement K → HilbertSU2)
      (a : ∀ p : Complement K, NativeOneForm K p) =>
      let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
      let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
      ∀ v : compactSmoothCore K nu z0,
        (∫ p, inner ℝ (f p)
            ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
            ∂patchedConeMeasure K nu) =
          -(∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
            ∂patchedConeMeasure K nu)) := rfl

theorem kphi_actual_scalar_weak_gradient_rfl :
    @kphi_actual_scalar_weak_gradient =
    (fun (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z0 : Circle)
      (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (hA : ∀ p v, A p v ∈ su2)
      (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
      (xi eta : H K nu) =>
      ∃ (f : Complement K → HilbertSU2)
        (a : ∀ p : Complement K, NativeOneForm K p)
        (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
        (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)),
        toH K nu z0 (nativeZeroForm K f) hf = xi ∧
        toH K nu z0 (kphi_scalar_native_oneform K a) ha = eta ∧
        kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a) := rfl

private theorem kphi_scalar_physical_weak_gradient_test
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    {f : Complement K → HilbertSU2}
    {a : ∀ p : Complement K, NativeOneForm K p}
    (h : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a)
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hb : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    (∫ p, inner ℝ (f p)
      ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov beta) p)
      ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p (a p) (beta p) ∂patchedConeMeasure K nu) := by
  exact h ⟨((0 : ConeSmoothSection K HilbertSU2), beta), hb⟩

private theorem kphi_scalar_core_integrand
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → HilbertSU2) (v : compactSmoothCore K nu z0)
    (p : Complement K) :
    extendedInner K nu z0 p (nativeZeroForm K f p)
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val) p) =
      inner ℝ (f p)
        ((coneSmoothCoordinateDivergence K hnu.ne' z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.2) p) := by
  change inner ℝ (f p)
      ((coneSmoothCoordinateDivergence K hnu.ne' z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.2) p) +
    coloredCometric K nu z0 p 0
      ((nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val).2 p) = _
  rw [coloredCometric_frame K hnu.ne' z0]
  simp

private theorem kphi_oneform_core_integrand
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (v : compactSmoothCore K nu z0) (p : Complement K) :
    extendedInner K nu z0 p (kphi_scalar_native_oneform K a p)
      (smoothNativeField K v.val p) = coloredCometric K nu z0 p (a p) (v.val.2 p) := by
  change inner ℝ (0 : HilbertSU2) (v.val.1 p) +
    coloredCometric K nu z0 p (a p) (v.val.2 p) = _
  simp

private theorem kphi_actual_scalar_compact_pairing
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (hweak : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a)
    (v : compactSmoothCore K nu z0) :
    inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)) =
    inner ℝ (-toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (compactCoreToH K z0 hnu v) := by
  let V := smoothNativeField K v.val
  let CV := smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val)
  have hv : NativeMemL2 K nu z0 V := smoothNativeField_memL2 K hnu z0 v.val v.property
  have hcv : NativeMemL2 K nu z0 CV :=
    compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property
  change inner ℝ (toH K nu z0 (nativeZeroForm K f) hf) (toH K nu z0 CV hcv) =
    inner ℝ (-toH K nu z0 (kphi_scalar_native_oneform K a) ha) (toH K nu z0 V hv)
  calc
    inner ℝ (toH K nu z0 (nativeZeroForm K f) hf) (toH K nu z0 CV hcv) =
        ∫ p, inner ℝ (f p)
          ((coneSmoothCoordinateDivergence K hnu.ne' z0
            (hilbertNativeAdjointConnection (𝓡 3) A hA)
            (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.2) p)
          ∂patchedConeMeasure K nu := by
      rw [toH_inner K hnu.ne' z0]
      apply integral_congr_ae
      filter_upwards [] with p
      exact kphi_scalar_core_integrand K hnu z0 A hA hreg f v p
    _ = -(∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu) := hweak v
    _ = inner ℝ (-toH K nu z0 (kphi_scalar_native_oneform K a) ha)
        (toH K nu z0 V hv) := by
      rw [inner_neg_left, toH_inner K hnu.ne' z0]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with p
      exact (kphi_oneform_core_integrand K nu z0 a v p).symm

private theorem kphi_actual_scalar_graph_generic
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hself : (minimalHessian K hnu z0 A hA hreg).adjoint =
      minimalHessian K hnu z0 A hA hreg)
    (xi eta : H K nu)
    (hweak : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta) :
    (xi, -eta) ∈ (minimalHessian K hnu z0 A hA hreg).graph := by
  rcases hweak with ⟨f, a, hf, ha, rfl, rfl, hw⟩
  let x := toH K nu z0 (nativeZeroForm K f) hf
  let y := toH K nu z0 (kphi_scalar_native_oneform K a) ha
  let T := minimalHessian K hnu z0 A hA hreg
  let Z : Set (H K nu × H K nu) :=
    {p | inner ℝ x p.2 = inner ℝ (-y) p.1}
  have hz : IsClosed Z := isClosed_eq
    (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  have hcore : compactHessianGraph K hnu z0 A hA hreg ⊆ Z := by
    rintro p ⟨v, hv, rfl⟩
    exact kphi_actual_scalar_compact_pairing K hnu z0 A hA hreg f a hf ha hw ⟨v, hv⟩
  have hclosure : closedCompactHessianGraph K hnu z0 A hA hreg ⊆ Z :=
    closure_minimal hcore hz
  have hp (v : T.domain) : inner ℝ (-y) (v : H K nu) = inner ℝ x (T v) := by
    have hg : ((v : H K nu), T v) ∈
        closedCompactHessianGraph K hnu z0 A hA hreg := by
      rw [← minimalHessian_graph K hnu z0 A hA hreg]
      exact T.mem_graph v
    exact (hclosure hg).symm
  change T.adjoint = T at hself
  have hd : Dense (T.domain : Set (H K nu)) :=
    (LinearPMap.isSelfAdjoint_def.mpr hself).dense_domain
  have hx : x ∈ T.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T) x ⟨-y, hp⟩
  have hvalue : T.adjoint ⟨x, hx⟩ = -y :=
    LinearPMap.adjoint_apply_eq hd ⟨x, hx⟩ hp
  have hg : (x, -y) ∈ T.adjoint.graph :=
    (LinearPMap.mem_graph_iff T.adjoint).2 ⟨⟨x, hx⟩, rfl, hvalue⟩
  change (x, -y) ∈ T.graph
  simpa only [hself] using hg

theorem kphi_original_scalar_graph_realization
    (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (hSpatial : SpatialClosureAt m hm nu hnu) (z0 : Circle) :
    (∀ xi eta : H (targetRepresentative m) (nu : ℝ),
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) xi eta →
      (xi, -eta) ∈ (minimalHessian (targetRepresentative m) hnu z0
        ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth)).graph) ∧
    ∀ lambda : birthTargetResidueInterval m,
      birthTargetLowerResidue m < lambda.val →
      (∀ xi eta : H (targetRepresentative m) (nu : ℝ),
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) xi eta →
      (xi, -eta) ∈ (minimalHessian (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda)).graph) ∧
      (∀ xi eta : H (targetRepresentative m) (nu : ℝ),
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) xi eta →
      (xi, -eta) ∈ (minimalHessian (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val)).graph) := by
  constructor
  · intro xi eta hw
    apply kphi_actual_scalar_graph_generic (targetRepresentative m) hnu z0
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2
      (targetBaseline m hm).smooth _ xi eta hw
    exact (hSpatial z0).2.2.1
  · intro lambda hstrict
    have hs := (hSpatial z0).2.2.2.2 lambda
    constructor
    · intro xi eta hw
      apply kphi_actual_scalar_graph_generic (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda) _ xi eta hw
      exact hs.2.2.1
    · intro xi eta hw
      apply kphi_actual_scalar_graph_generic (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val) _ xi eta hw
      exact hs.2.2.2

end KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
end CP136ActualScalarGraph
