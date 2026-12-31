import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The complete graph carrier of the unchanged native minimal Hessian

The closed graph itself carries the complete maximum graph norm.  Its first
projection is identified with the literal pre-existing partial-map domain;
the latter retains its inherited value norm and is not silently renormed.
No maximal/minimal equality or holonomy-domain comparison is asserted here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis.FixedCone SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The exact existing native minimal graph, with its proved closedness. -/
def nativeClosedGraph : ClosedSubmodule ℝ (H K nu × H K nu) :=
  ⟨(minimalHessian K hnu z₀ A hA hreg).graph,
    minimalHessian_isClosed K hnu z₀ A hA hreg⟩

/-- The actual native graph carrier.  Its norm is inherited from `H × H`. -/
abbrev NativeGraphDomain := nativeClosedGraph K hnu z₀ A hA hreg

theorem nativeGraphDomain_complete : CompleteSpace (NativeGraphDomain K hnu z₀ A hA hreg) :=
  inferInstance

theorem nativeClosedGraph_coe :
    (nativeClosedGraph K hnu z₀ A hA hreg : Set (H K nu × H K nu)) =
      ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) := rfl

/-- Continuous inclusion into the unchanged native L2 carrier. -/
def nativeGraphValue : NativeGraphDomain K hnu z₀ A hA hreg →L[ℝ] H K nu :=
  (ContinuousLinearMap.fst ℝ (H K nu) (H K nu)).comp
    (nativeClosedGraph K hnu z₀ A hA hreg).toSubmodule.subtypeL

/-- The existing native operator output, continuous in the graph norm. -/
def nativeGraphOutput : NativeGraphDomain K hnu z₀ A hA hreg →L[ℝ] H K nu :=
  (ContinuousLinearMap.snd ℝ (H K nu) (H K nu)).comp
    (nativeClosedGraph K hnu z₀ A hA hreg).toSubmodule.subtypeL

@[simp] theorem nativeGraphValue_apply (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    nativeGraphValue K hnu z₀ A hA hreg u = u.val.1 := rfl

@[simp] theorem nativeGraphOutput_apply (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    nativeGraphOutput K hnu z₀ A hA hreg u = u.val.2 := rfl

/-- Exact maximum graph norm on the actual native closed graph. -/
theorem norm_nativeGraphDomain (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    ‖u‖ = max ‖nativeGraphValue K hnu z₀ A hA hreg u‖
      ‖nativeGraphOutput K hnu z₀ A hA hreg u‖ := rfl

theorem norm_nativeGraphValue_apply_le (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    ‖nativeGraphValue K hnu z₀ A hA hreg u‖ ≤ ‖u‖ := le_max_left _ _

theorem norm_nativeGraphOutput_apply_le (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    ‖nativeGraphOutput K hnu z₀ A hA hreg u‖ ≤ ‖u‖ := le_max_right _ _

theorem norm_nativeGraphValue_le : ‖nativeGraphValue K hnu z₀ A hA hreg‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_nativeGraphValue_apply_le K hnu z₀ A hA hreg u

theorem norm_nativeGraphOutput_le : ‖nativeGraphOutput K hnu z₀ A hA hreg‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_nativeGraphOutput_apply_le K hnu z₀ A hA hreg u

/-- First projection is in the literal domain of the existing minimal Hessian. -/
theorem nativeGraphValue_mem_domain (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    nativeGraphValue K hnu z₀ A hA hreg u ∈ (minimalHessian K hnu z₀ A hA hreg).domain :=
  LinearPMap.mem_domain_of_mem_graph u.property

/-- The second projection is the old partial-map value, without any replacement realization. -/
theorem nativeGraphOutput_eq_minimal (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    nativeGraphOutput K hnu z₀ A hA hreg u =
      minimalHessian K hnu z₀ A hA hreg
        ⟨nativeGraphValue K hnu z₀ A hA hreg u, nativeGraphValue_mem_domain K hnu z₀ A hA hreg u⟩ :=
  (LinearPMap.image_iff (nativeGraphValue_mem_domain K hnu z₀ A hA hreg u)).mpr u.property

theorem nativeGraphValue_injective : Injective (nativeGraphValue K hnu z₀ A hA hreg) := by
  intro u v huv
  apply Subtype.ext
  exact Prod.ext huv
    ((minimalHessian K hnu z₀ A hA hreg).mem_graph_snd_inj' u.property v.property huv)

/-- Linear projection to the original partial-map domain, which retains its value norm. -/
def nativeGraphToDomain : NativeGraphDomain K hnu z₀ A hA hreg →ₗ[ℝ]
    (minimalHessian K hnu z₀ A hA hreg).domain where
  toFun u := ⟨nativeGraphValue K hnu z₀ A hA hreg u,
    nativeGraphValue_mem_domain K hnu z₀ A hA hreg u⟩
  map_add' u v := Subtype.ext (map_add _ u v)
  map_smul' c u := Subtype.ext (map_smul _ c u)

/-- Every element of the literal old domain determines its unique native graph pair. -/
def nativeDomainToGraph : (minimalHessian K hnu z₀ A hA hreg).domain →ₗ[ℝ]
    NativeGraphDomain K hnu z₀ A hA hreg where
  toFun u := ⟨((u : H K nu), minimalHessian K hnu z₀ A hA hreg u),
    (minimalHessian K hnu z₀ A hA hreg).mem_graph u⟩
  map_add' u v := by
    apply Subtype.ext
    exact Prod.ext rfl (map_add (minimalHessian K hnu z₀ A hA hreg).toFun u v)
  map_smul' c u := by
    apply Subtype.ext
    exact Prod.ext rfl (map_smul (minimalHessian K hnu z₀ A hA hreg).toFun c u)

/-- Literal linear bijection to the pre-existing minimal domain, with no analytic assumption. -/
def nativeGraphDomainEquiv : NativeGraphDomain K hnu z₀ A hA hreg ≃ₗ[ℝ]
    (minimalHessian K hnu z₀ A hA hreg).domain :=
  { nativeGraphToDomain K hnu z₀ A hA hreg with
    invFun := nativeDomainToGraph K hnu z₀ A hA hreg
    left_inv := by
      intro u
      apply Subtype.ext
      exact Prod.ext rfl (nativeGraphOutput_eq_minimal K hnu z₀ A hA hreg u).symm
    right_inv := by intro u; rfl }

@[simp] theorem nativeGraphDomainEquiv_value (u : NativeGraphDomain K hnu z₀ A hA hreg) :
    (nativeGraphDomainEquiv K hnu z₀ A hA hreg u : H K nu) =
      nativeGraphValue K hnu z₀ A hA hreg u := rfl

theorem nativeGraphValue_range :
    Set.range (nativeGraphValue K hnu z₀ A hA hreg) =
      ((minimalHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact nativeGraphValue_mem_domain K hnu z₀ A hA hreg u
  · intro hx
    exact ⟨nativeDomainToGraph K hnu z₀ A hA hreg ⟨x,hx⟩, rfl⟩

/-- The unchanged genuine compact core enters its actual minimal graph. -/
def nativeCompactCoreToGraph : compactSmoothCore K nu z₀ →ₗ[ℝ]
    NativeGraphDomain K hnu z₀ A hA hreg where
  toFun u := ⟨(compactCoreToH K z₀ hnu u,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)), by
    change _ ∈ (minimalHessian K hnu z₀ A hA hreg).graph
    rw [minimalHessian_graph_submodule]
    exact (compactHessianGraphSubmodule K z₀ hnu A hA hreg).le_topologicalClosure ⟨u,rfl⟩⟩
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext (map_add _ u v)
    change compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg (u+v)) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg v)
    simp only [map_add]
  map_smul' c u := by
    apply Subtype.ext
    apply Prod.ext (map_smul _ c u)
    change compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg (c • u)) =
      c • compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)
    simp only [map_smul]

@[simp] theorem nativeCompactCoreToGraph_value (u : compactSmoothCore K nu z₀) :
    nativeGraphValue K hnu z₀ A hA hreg (nativeCompactCoreToGraph K hnu z₀ A hA hreg u) =
      compactCoreToH K z₀ hnu u := rfl

@[simp] theorem nativeCompactCoreToGraph_output (u : compactSmoothCore K nu z₀) :
    nativeGraphOutput K hnu z₀ A hA hreg (nativeCompactCoreToGraph K hnu z₀ A hA hreg u) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) := rfl

/-- The graph realization agrees with the actual smooth native Hessian on every genuine compact test. -/
theorem nativeCompactCoreToGraph_output_native (u : compactSmoothCore K nu z₀) :
    nativeGraphOutput K hnu z₀ A hA hreg (nativeCompactCoreToGraph K hnu z₀ A hA hreg u) =
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u.val u.property) := rfl

/-- This is the old compact graph norm, stated in the original H and original native output. -/
theorem norm_nativeCompactCoreToGraph (u : compactSmoothCore K nu z₀) :
    ‖nativeCompactCoreToGraph K hnu z₀ A hA hreg u‖ =
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖ := rfl

end KnotHolonomy.Dots.Development.FixedConeBridge
