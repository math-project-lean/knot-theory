import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothGauge

/-!
# Genuine SU2 gauge intertwining of the native smooth differentials

The connection is the existing canonical tangent matrix form with actual su2
range, transformed by the original SU2 gauge. Identities concern the native
smooth-section carriers, not arbitrary totalized sections. The bundle scope is
the already specified trivial adjoint bundle, with no global triviality theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace FiberBundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Genuine SU2 gauge covariance is equality of the actual real-linear maps
on smooth native sections, whose differentiability is part of their carrier. -/
theorem nativeSmoothD0_manifoldGauge_covariance
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (g : M → SU2) (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    (nativeSmoothD0 (nativeAdjointConnection I (manifoldGaugeTransform I A g)
      (fun p u => manifoldGaugeTransform_mem_su2 I A g p u (hA p u) (hg.mdifferentiable (by simp) p)))
      (nativeAdjointConnection_manifoldGauge_contMDiff I A hA g hreg hg)).comp (nativeSmoothGauge0 I g hg) =
    (nativeSmoothGauge1 I g hg).comp
      (nativeSmoothD0 (nativeAdjointConnection I A hA) (nativeAdjointConnection_contMDiff I A hA hreg)) := by
  apply LinearMap.ext
  intro σ
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro u
  exact nativeAdjointConnection_manifoldGauge_covariance I A hA g (hg.mdifferentiable (by simp))
    σ p u ((mdifferentiableAt_trivial_section_iff I su2 σ p).mp σ.mdifferentiableAt)

variable [CompleteSpace E]

/-- The actual native exterior derivative intertwines with actual SU2
conjugation of smooth one-forms. No regularity of A beyond its genuine pointwise
form/range data is needed for this first-order identity on a supplied smooth form. -/
theorem nativeSmoothD1_manifoldGauge_covariance
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (p : M) (u w : TangentSpace I p) :
    nativeSmoothD1 (nativeAdjointConnection I (manifoldGaugeTransform I A g)
      (fun q v => manifoldGaugeTransform_mem_su2 I A g q v (hA q v) (hg.mdifferentiable (by simp) q)))
      (nativeSmoothGauge1 I g hg α) p u w =
    adjointLinear (g p) (nativeSmoothD1 (nativeAdjointConnection I A hA) α p u w) := by
  have hα := (nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp)
  have hu : MDifferentiableAt I 𝓘(ℝ, su2) (fun q => α q (extend E u q)) p :=
    (mdifferentiableAt_trivial_section_iff I su2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E u))
  have hw : MDifferentiableAt I 𝓘(ℝ, su2) (fun q => α q (extend E w q)) p :=
    (mdifferentiableAt_trivial_section_iff I su2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt α hα (mdifferentiableAt_extend I E w))
  simp only [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend,
    nativeSmoothGauge1_apply]
  rw [nativeAdjointConnection_manifoldGauge_covariance I A hA g (hg.mdifferentiable (by simp))
      (fun q => α q (extend E w q)) p u hw,
    nativeAdjointConnection_manifoldGauge_covariance I A hA g (hg.mdifferentiable (by simp))
      (fun q => α q (extend E u q)) p w hu]
  simp only [map_sub]

/-- Actual native closedness of a smooth one-form is gauge invariant. The
reverse direction uses the inverse original SU2 action, not faithfulness of Ad. -/
theorem nativeSmoothGauge1_closed_iff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2)) :
    nativeSmoothD1 (nativeAdjointConnection I (manifoldGaugeTransform I A g)
      (fun q v => manifoldGaugeTransform_mem_su2 I A g q v (hA q v) (hg.mdifferentiable (by simp) q)))
      (nativeSmoothGauge1 I g hg α) = 0 ↔
    nativeSmoothD1 (nativeAdjointConnection I A hA) α = 0 := by
  constructor
  · intro hz
    funext p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    have hc := nativeSmoothD1_manifoldGauge_covariance I A hA g hg α p u w
    have ha : adjointLinear (g p) (nativeSmoothD1 (nativeAdjointConnection I A hA) α p u w) = 0 := by
      simpa only [hz, Pi.zero_apply, zero_apply] using hc.symm
    have hi := congrArg (adjointLinear (g p)⁻¹) ha
    rw [map_zero] at hi
    change (adjointLinear (g p)⁻¹ * adjointLinear (g p))
      (nativeSmoothD1 (nativeAdjointConnection I A hA) α p u w) = 0 at hi
    rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one] at hi
    exact hi
  · intro hz
    funext p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    rw [nativeSmoothD1_manifoldGauge_covariance I A hA g hg α p u w]
    simp only [hz, Pi.zero_apply, zero_apply, map_zero]

/-- Actual exact native smooth one-forms are carried to exact forms for the
genuinely transformed native connection, by the proved D0 intertwining. -/
theorem nativeSmoothGauge1_preserves_exact
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (g : M → SU2) (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (hα : α ∈ LinearMap.range
      (nativeSmoothD0 (nativeAdjointConnection I A hA) (nativeAdjointConnection_contMDiff I A hA hreg))) :
    nativeSmoothGauge1 I g hg α ∈ LinearMap.range
      (nativeSmoothD0 (nativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun p u => manifoldGaugeTransform_mem_su2 I A g p u (hA p u) (hg.mdifferentiable (by simp) p)))
        (nativeAdjointConnection_manifoldGauge_contMDiff I A hA g hreg hg)) := by
  obtain ⟨σ, rfl⟩ := hα
  refine ⟨nativeSmoothGauge0 I g hg σ, ?_⟩
  exact congrArg (fun f => f σ) (nativeSmoothD0_manifoldGauge_covariance I A hA hreg g hg)

end KnotHolonomy.Dots.Development.GaugeGeometry
