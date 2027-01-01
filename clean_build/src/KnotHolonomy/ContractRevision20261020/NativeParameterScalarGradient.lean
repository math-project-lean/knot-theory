import KnotHolonomy.ContractRevision20261020.NativeEndTranslationMeasure
import KnotHolonomy.ContractRevision20261020.NativeCoordinateDerivativeBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorEvaluationBounds

/-!
Scalar gradients are estimated against the SAME original metric frame.
The parameter derivative is the genuine manifold chain rule. On the exact
cylindrical tails its metric coefficient is independent of the translation,
so compact base-coordinate estimates yield uniform slab estimates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeMetricCoordinates

section Covector
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Actual Cauchy-Schwarz for an original scalar covector, using only
the genuine metric basis, without inventing a tangent-space norm. -/
theorem nativeCovector_metric_cauchy (g : SmoothMetric (n := n) M) (q : M)
    (L : TangentSpace (𝓡 n) q →L[ℝ] ℝ) (v : TangentSpace (𝓡 n) q) :
    (L v)^2 ≤ g.tensor q v v * (∑ i : Fin n, (L (metricFrame g q i))^2) := by
  have hexp : L v = ∑ i : Fin n,
      (actualMetricBasis g q).repr v i * L (metricFrame g q i) := by
    have h := congrArg L ((actualMetricBasis g q).sum_repr v)
    simpa only [map_sum,map_smul,actualMetricBasis_apply,smul_eq_mul] using h.symm
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => (actualMetricBasis g q).repr v i)
    (fun i : Fin n => L (metricFrame g q i))
  rw [← hexp,actualMetricBasis_repr_sq_sum] at h
  exact h

end Covector

theorem nativeScalarLinearMap_norm_sq_le_basis_sum {n : ℕ}
    (L : Model n →L[ℝ] ℝ) :
    ‖L‖^2 ≤ (n : ℝ) * ∑ i : Fin n, (L (EuclideanSpace.basisFun (Fin n) ℝ i))^2 := by
  have hn := nativeScalarLinearMap_norm_le_basis_sum L
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i : Fin n => ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖)
  have hc' : (∑ i : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖)^2 ≤
      (n : ℝ) * ∑ i : Fin n, (L (EuclideanSpace.basisFun (Fin n) ℝ i))^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Real.norm_eq_abs,sq_abs] using hc
  exact hsq.trans hc'

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeRiemannianParameterGram NativeEndTranslationGeometry NativeEndTranslationMeasure
open NativeEndReferenceCalculus
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The literal scalar derivative through the SAME physical parametrization. -/
theorem nativeScalarParameterDerivative (f : Model 4 → ASDGeometry.Complement G)
    (z : Model 4) (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (φ : ASDGeometry.Complement G → ℝ)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ (f z)) (v : Model 4) :
    fderiv ℝ (φ ∘ f) z v =
      mvfderiv (𝓡 4) φ (f z) (actualParameterTangent G f z v) := by
  have h := mvfderiv_comp_apply z hφ hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  simpa only [mvfderiv_eq_fderiv,actualParameterTangent,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h

/-- The true coordinate derivative is controlled by the actual metric
gradient and the trace of the SAME pullback metric, with a fixed factor four. -/
theorem nativeScalarParameterDerivative_norm_sq_bound (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (φ : ASDGeometry.Complement G → ℝ)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ (f z)) :
    ‖fderiv ℝ (φ ∘ f) z‖^2 ≤
      4 * (∑ j : Fin 4, actualParameterGram G g f z j j) *
        (∑ i : Fin 4, (mvfderiv (𝓡 4) φ (f z) (metricFrame g (f z) i))^2) := by
  let E := ∑ i : Fin 4, (mvfderiv (𝓡 4) φ (f z) (metricFrame g (f z) i))^2
  have hcoord (j : Fin 4) :
      (fderiv ℝ (φ ∘ f) z (EuclideanSpace.basisFun (Fin 4) ℝ j))^2 ≤
        actualParameterGram G g f z j j * E := by
    rw [nativeScalarParameterDerivative G f z hf φ hφ]
    exact nativeCovector_metric_cauchy g (f z) (mvfderiv (𝓡 4) φ (f z))
      (actualParameterTangent G f z (EuclideanSpace.basisFun (Fin 4) ℝ j))
  calc
    _ ≤ 4 * ∑ j : Fin 4,
        (fderiv ℝ (φ ∘ f) z (EuclideanSpace.basisFun (Fin 4) ℝ j))^2 := by
      simpa only [Nat.cast_ofNat] using nativeScalarLinearMap_norm_sq_le_basis_sum
        (fderiv ℝ (φ ∘ f) z)
    _ ≤ 4 * ∑ j : Fin 4, actualParameterGram G g f z j j * E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hcoord j)) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [E]; ring

/-- All genuine outward-translated end charts use the SAME base-coordinate
metric coefficient in the scalar gradient bound. There is no slab-dependent
connection coefficient or frame-selector regularity assumption. -/
theorem nativeTranslatedEndChart_scalar_derivative_bound
    (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool)
    (c : ℝ) (hc : 0 ≤ c) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (z : Model 4) (hz : z ∈ e.source) (ht : 1 < (e z).val.2.val)
    (φ : ASDGeometry.Complement G → ℝ)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ
      (nativeTranslatedEndChart G side c hc anchor e z)) :
    ‖fderiv ℝ (φ ∘ nativeTranslatedEndChart G side c hc anchor e) z‖^2 ≤
      4 * (∑ j : Fin 4,
        actualParameterGram G D.metric (nativeTranslatedEndChart G side 0 (by rfl) anchor e) z j j) *
        (∑ i : Fin 4, (mvfderiv (𝓡 4) φ (nativeTranslatedEndChart G side c hc anchor e z)
          (metricFrame D.metric (nativeTranslatedEndChart G side c hc anchor e z) i))^2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := nativeTranslatedEndChart G side c hc anchor e
  have hz' : z ∈ f.source := by
    simpa only [f,nativeTranslatedEndChart_source] using hz
  have hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z :=
    (((nativeTranslatedEndChart_contMDiffOn G side c hc anchor e he) z hz').contMDiffAt
      (f.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  have h := nativeScalarParameterDerivative_norm_sq_bound G D.metric f z hf φ hφ
  dsimp only [f] at h
  rw [nativeTranslatedEndChart_gram_eq G nu D hD side c 0 hc (by rfl) anchor e he z hz ht] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
