import KnotHolonomy.Dots.Development.GaugeGeometry.NativeMetric
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge

/-!
# Genuine variable-SU2 gauge covariance in the trace-Hilbert realization

The coefficient action is precisely the analyst's existing gaugeIsometry,
transporting the shared actual adjointLinear action. Derivative covariance is
inherited through the proved actual CLE intertwining and real manifold product
calculus. No variable-gauge Sobolev boundedness is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Actual pointwise differentiability of the existing isometric adjoint
action with a variable actual SU2 gauge. -/
theorem hilbertGauge_mdifferentiableAt (g : M → SU2) (σ : M → HilbertSU2) {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p) :
    MDifferentiableAt I 𝓘(ℝ, HilbertSU2) (fun q => gaugeIsometry (g q) (σ q)) p := by
  have hs := toActual.differentiable.comp_mdifferentiableAt hσ
  have ha := adjointLinear_mdifferentiableAt I g (fun q => toActual (σ q)) hg hs
  exact toActual.symm.differentiable.comp_mdifferentiableAt ha

/-- Genuine smooth sections remain smooth under the actual variable SU2
isometric action; this is coefficient smoothness rather than a Sobolev claim. -/
theorem hilbertGauge_contMDiff (g : M → SU2) (σ : M → HilbertSU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2)))
    (hσ : ContMDiff I 𝓘(ℝ, HilbertSU2) ∞ σ) :
    ContMDiff I 𝓘(ℝ, HilbertSU2) ∞ (fun q => gaugeIsometry (g q) (σ q)) := by
  have hs := toActual.contDiff.comp_contMDiff hσ
  have ha := adjointLinear_contMDiff I g (fun q => toActual (σ q)) hg hs
  exact toActual.symm.contDiff.comp_contMDiff ha

variable [I.Boundaryless]

/-- Actual native gauge covariance through the exact existing Hilbert
isometry, retaining actual pointwise differentiability of the section. -/
theorem hilbertNativeAdjointConnection_gauge_covariance
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (σ : M → HilbertSU2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p) :
    hilbertNativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun q v => manifoldGaugeTransform_mem_su2 I A g q v (hA q v) (hg q))
        (fun q => gaugeIsometry (g q) (σ q)) p u =
      gaugeIsometry (g p) (hilbertNativeAdjointConnection I A hA σ p u) := by
  have hs : MDifferentiableAt I 𝓘(ℝ, su2) (fun q => toActual (σ q)) p :=
    toActual.differentiable.comp_mdifferentiableAt hσ
  apply toActual.injective
  rw [hilbertNativeAdjointConnection_toActual I _ _ _ p u
    (hilbertGauge_mdifferentiableAt I g σ (hg p) hσ)]
  simp only [gaugeIsometry_apply, gaugeLinear_apply, toActual.apply_symm_apply]
  rw [nativeAdjointConnection_manifoldGauge_covariance I A hA g hg _ p u hs,
    hilbertNativeAdjointConnection_toActual I A hA σ p u hσ]

/-- The actual covariant derivative norm is invariant under a genuine
variable SU2 gauge, pointwise for differentiable sections. -/
theorem hilbertNativeAdjointConnection_gauge_norm
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (σ : M → HilbertSU2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p) :
    ‖hilbertNativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun q v => manifoldGaugeTransform_mem_su2 I A g q v (hA q v) (hg q))
        (fun q => gaugeIsometry (g q) (σ q)) p u‖ =
      ‖hilbertNativeAdjointConnection I A hA σ p u‖ := by
  rw [hilbertNativeAdjointConnection_gauge_covariance I A hA g hg σ p u hσ]
  exact (gaugeIsometry (g p)).norm_map _

/-- Pairings of genuine covariant derivatives are pointwise gauge invariant
in the actual trace-Hilbert metric. -/
theorem hilbertNativeAdjointConnection_gauge_inner
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (g : M → SU2) (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (σ τ : M → HilbertSU2) (p : M) (u v : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p)
    (hτ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) τ p) :
    ⟪hilbertNativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun q w => manifoldGaugeTransform_mem_su2 I A g q w (hA q w) (hg q))
        (fun q => gaugeIsometry (g q) (σ q)) p u,
      hilbertNativeAdjointConnection I (manifoldGaugeTransform I A g)
        (fun q w => manifoldGaugeTransform_mem_su2 I A g q w (hA q w) (hg q))
        (fun q => gaugeIsometry (g q) (τ q)) p v⟫_ℝ =
      ⟪hilbertNativeAdjointConnection I A hA σ p u,
        hilbertNativeAdjointConnection I A hA τ p v⟫_ℝ := by
  rw [hilbertNativeAdjointConnection_gauge_covariance I A hA g hg σ p u hσ,
    hilbertNativeAdjointConnection_gauge_covariance I A hA g hg τ p v hτ]
  exact (gaugeIsometry (g p)).inner_map_map _ _

end KnotHolonomy.Dots.Development.GaugeGeometry
