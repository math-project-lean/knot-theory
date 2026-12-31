import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
import KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange
import KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection
import Batteries.Tactic.OpenPrivate

/-! Public aliases of the three EXISTING audited private forall-K proof constants.
No analytic proof is copied, no model is changed, and no actual source collar,
compactness or self-adjointness provider is asserted here. Import-only draft:
Root model gate / official registration / resource admission precede Native.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections FlatCorrespondence
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.SourcePrivateGenericAPI

-- The supported pinned Batteries command checks the actual imported module's
-- private declaration metadata and fails if this exact suffix is absent/ambiguous.
open private kphi_actual_scalar_graph_generic from
  KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
open private actual_gradient_range_closed_of_compact_value from
  KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange
open private kphi_harmonic_project_one from
  KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePrivateGenericAPI.LAST.txt" "PRIVATE_GENERIC_API_START_NOT_PASS")
  Lean.logInfo "PRIVATE_GENERIC_API_START_NOT_PASS"

/-- Exact original private scalar graph theorem, with the original fixed H and A. -/
theorem scalarWeakGradient_mem_minimalGraph :
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hself : (minimalHessian K hnu z0 A hA hreg).adjoint =
    minimalHessian K hnu z0 A hA hreg)
  (xi eta : H K nu)
  (hweak : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta),
  (xi, -eta) ∈ (minimalHessian K hnu z0 A hA hreg).graph :=
  @kphi_actual_scalar_graph_generic

run_cmd do
  liftM (IO.FS.writeFile "temp/SourcePrivateGenericAPI.LAST.txt" "PRIVATE_GENERIC_SCALAR_ALIAS_DECLARED_NOT_PASS")
  Lean.logInfo "PRIVATE_GENERIC_SCALAR_ALIAS_DECLARED_NOT_PASS"

/-- Exact original private closed-range theorem; its scalar graph premise can be
supplied from the preceding alias and the SAME source self-adjointness proof. -/
theorem scalarWeakGradient_range_isClosed :
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hcompact : IsCompactOperator
    (FixedConeBridge.nativeGraphValue K hnu z0 A hA hreg))
  (hscalar : ∀ xi eta : H K nu,
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta →
      (xi, -eta) ∈ (minimalHessian K hnu z0 A hA hreg).graph),
  IsClosed {eta : H K nu | ∃ xi : H K nu,
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta} :=
  @actual_gradient_range_closed_of_compact_value

run_cmd do
  liftM (IO.FS.writeFile "temp/SourcePrivateGenericAPI.LAST.txt" "PRIVATE_GENERIC_RANGE_ALIAS_DECLARED_NOT_PASS")
  Lean.logInfo "PRIVATE_GENERIC_RANGE_ALIAS_DECLARED_NOT_PASS"

/-- Exact original private harmonic projection theorem, constructed in the SAME
original source metric/measure; it never pulls a metric-dependent harmonic form. -/
theorem closedOneForm_harmonic_projection :
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)
  (hSA : (minimalHessian K hnu z0 A hA hreg).adjoint =
    minimalHessian K hnu z0 A hA hreg)
  (hclosedRange : IsClosed {eta : H K nu | ∃ xi : H K nu,
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta})
  (B : ConeSmoothOneForm K HilbertSU2)
  (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) B = 0)
  (hB : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => B p))),
  let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB
  ∃ xi h : H K nu,
    scalarProjectionH K nu h = 0 ∧
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi (alpha - h) ∧
    (h, (0 : H K nu)) ∈ (minimalHessian K hnu z0 A hA hreg).graph :=
  @kphi_harmonic_project_one

run_cmd do
  liftM (IO.FS.writeFile "temp/SourcePrivateGenericAPI.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261021.SourcePrivateGenericAPI
