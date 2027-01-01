import KnotHolonomy.ContractRevision20261020.NativeTensorKato
import KnotHolonomy.ContractRevision20261020.NativeParameterMetricBounds

/-!
Uniform scalar energy bounds on the SAME translated physical end charts.
The constants are chosen from the fixed compact parameter patch and cutoff
before the actual tensor, its rank, the positive regularization parameter,
or the outward translation. The first tensor on the right is the genuine
native covariant tensor of that same original tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeUniformTensorParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeParameterMetricBounds
open NativeRiemannianParameterGram NativeEndTranslationMeasure NativeEndReferenceCalculus

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- A constant of the fixed baseline parameter patch controls every actual
translated scalar derivative against its original metric gradient. -/
theorem nativeTranslatedEndChart_uniform_scalar_gradient
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source)
    (ht : ∀ z ∈ Q, 1 < (e z).val.2.val) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (z : Model 4), z ∈ Q →
      ∀ (φ : ASDGeometry.Complement G → ℝ),
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ
        (nativeTranslatedEndChart G side c hc anchor e z) →
      ‖fderiv ℝ (φ ∘ nativeTranslatedEndChart G side c hc anchor e) z‖^2 ≤
        B * ∑ i : Fin 4,
          (mvfderiv (𝓡 4) φ (nativeTranslatedEndChart G side c hc anchor e z)
            (metricFrame D.metric (nativeTranslatedEndChart G side c hc anchor e z) i))^2 := by
  obtain ⟨B,hB,hbound⟩ := nativeTranslatedEndChart_uniform_trace_bound
    G nu D hD side anchor e he Q hQ hQe ht
  refine ⟨4 * B,mul_pos (by norm_num) hB,?_⟩
  intro c hc z hz φ hφ
  have h := nativeTranslatedEndChart_scalar_derivative_bound G nu D hD side c hc
    anchor e he z (hQe hz) (ht z hz) φ hφ
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbound 0 (by rfl) z hz) (by norm_num))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- The scalar cutoff product is differentiated before its norm is
estimated. This estimate uses the actual Euclidean derivative of that
product and does not discard either Leibniz term. -/
theorem nativeScalarCutoff_gradient_sq
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : Model 4) (hz : z ∈ U) :
    ‖fderiv ℝ (fun y => ψ y * f y) z‖^2 ≤
      2 * (ψ z)^2 * ‖fderiv ℝ f z‖^2 +
        2 * ‖fderiv ℝ ψ z‖^2 * (f z)^2 := by
  rw [nativeLocalCutoff_fderiv U hU f hf ψ hψ z hz]
  have h := (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (ψ z • fderiv ℝ f z) (f z • fderiv ℝ ψ z))
  have hs := sq_nonneg (‖ψ z • fderiv ℝ f z‖ - ‖f z • fderiv ℝ ψ z‖)
  have hsum : ‖ψ z • fderiv ℝ f z + f z • fderiv ℝ ψ z‖^2 ≤
      2 * ‖ψ z • fderiv ℝ f z‖^2 + 2 * ‖f z • fderiv ℝ ψ z‖^2 := by
    nlinarith
  calc
    _ ≤ 2 * ‖ψ z • fderiv ℝ f z‖^2 + 2 * ‖f z • fderiv ℝ ψ z‖^2 := hsum
    _ = _ := by
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring

/-- The fixed compact cutoff has simultaneous finite zeroth and first
coefficient bounds, chosen independently of the scalar or tensor field. -/
theorem nativeScalarCutoff_compact_coefficient_bound
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ P : ℝ, 0 < P ∧ ∀ z ∈ Q, (ψ z)^2 ≤ P ∧ ‖fderiv ℝ ψ z‖^2 ≤ P := by
  have hcont : Continuous (fun z => (ψ z)^2 + ‖fderiv ℝ ψ z‖^2) :=
    (hψ.continuous.pow 2).add
      ((hψ.continuous_fderiv (by simp)).norm.pow 2)
  obtain ⟨P,hP⟩ := hQ.bddAbove_image hcont.continuousOn
  refine ⟨max 1 P,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  have h := (hP (mem_image_of_mem _ hz)).trans (le_max_right 1 P)
  constructor <;> nlinarith [sq_nonneg (ψ z),sq_nonneg ‖fderiv ℝ ψ z‖]

universe u
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Every actual translated regularized tensor norm has its full scalar
zeroth/first energy controlled by the SAME original tensor energies.
The positive constant precedes the tensor rank, tensor, epsilon and shift. -/
theorem nativeTranslatedEndChart_regularized_tensor_energy_uniform
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source)
    (ht : ∀ z ∈ Q, 1 < (e z).val.2.val) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (c : ℝ) (hc : 0 ≤ c) (z : Model 4), z ∈ Q →
      (nativeTensorRegularizedNorm E J D.metric basis epsilon T
        (nativeTranslatedEndChart G side c hc anchor e z))^2 +
      ‖fderiv ℝ (nativeTensorRegularizedNorm E J D.metric basis epsilon T ∘
        nativeTranslatedEndChart G side c hc anchor e) z‖^2 ≤
      B * (‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T
        (nativeTranslatedEndChart G side c hc anchor e z)‖^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT)
          (nativeTranslatedEndChart G side c hc anchor e z)‖^2) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨B,hB,hbound⟩ := nativeTranslatedEndChart_uniform_scalar_gradient
    G nu D hD side anchor e he Q hQ hQe ht
  refine ⟨1+B,by linarith,?_⟩
  intro p T hT epsilon hepsilon c hc z hz
  let x := nativeTranslatedEndChart G side c hc anchor e z
  let φ := nativeTensorRegularizedNorm E J D.metric basis epsilon T
  have hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ x :=
    ((nativeTensorRegularizedNorm_contMDiff E J D.metric basis epsilon hepsilon T hT) x).mdifferentiableAt (by simp)
  have hgrad := hbound c hc z hz φ hφ
  have hk := nativeTensorRegularizedNorm_metric_gradient_sq_bound E J D.metric basis
    Aref Dref epsilon hepsilon T hT x
  have hd := hgrad.trans (mul_le_mul_of_nonneg_left hk hB.le)
  obtain ⟨hnon,hval⟩ := nativeTensorRegularizedNorm_bounds E J D.metric basis
    epsilon hepsilon.le T x
  have hv := (sq_le_sq₀ hnon (norm_nonneg _)).mpr hval
  change (φ x)^2 ≤ ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T x‖^2 at hv
  change ‖fderiv ℝ (φ ∘ nativeTranslatedEndChart G side c hc anchor e) z‖^2 ≤
    B * ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) x‖^2 at hd
  change (φ x)^2 + ‖fderiv ℝ (φ ∘ nativeTranslatedEndChart G side c hc anchor e) z‖^2 ≤
    (1+B) * (‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T x‖^2 +
      ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) x‖^2)
  have hsum := add_le_add hv hd
  nlinarith only [hsum,hB,sq_nonneg ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis
    (fun _ => 1) T x‖, sq_nonneg ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) x‖]

/-- A fixed actual cutoff gives a uniform derivative bound by the SAME
original tensor and its SAME first jet on every translated end patch.
The cutoff support fixes the domain of the original physical energy. -/
theorem nativeTranslatedEndChart_cutoff_tensor_gradient_uniform
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ e.source) (ht : ∀ z ∈ tsupport ψ, 1 < (e z).val.2.val) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (c : ℝ) (hc : 0 ≤ c) (z : Model 4), z ∈ tsupport ψ →
      ‖fderiv ℝ (fun y => ψ y * nativeTensorRegularizedNorm E J D.metric basis epsilon T
        (nativeTranslatedEndChart G side c hc anchor e y)) z‖^2 ≤
      C * (‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T
        (nativeTranslatedEndChart G side c hc anchor e z)‖^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT)
          (nativeTranslatedEndChart G side c hc anchor e z)‖^2) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨B,hB,hbound⟩ := nativeTranslatedEndChart_regularized_tensor_energy_uniform
    G E J basis Aref Dref nu D hD side anchor e he (tsupport ψ) hsupp hsub ht
  obtain ⟨P,hP,hcoeff⟩ := nativeScalarCutoff_compact_coefficient_bound ψ hψ (tsupport ψ) hsupp
  refine ⟨2 * P * B,by positivity,?_⟩
  intro p T hT epsilon hepsilon c hc z hz
  let φ := nativeTensorRegularizedNorm E J D.metric basis epsilon T
  let f := nativeTranslatedEndChart G side c hc anchor e
  have hφ := nativeTensorRegularizedNorm_contMDiff E J D.metric basis epsilon hepsilon T hT
  have hf : ContDiffOn ℝ ∞ (φ ∘ f) e.source := by
    intro w hw
    have hw' : w ∈ f.source := by simpa only [f,nativeTranslatedEndChart_source] using hw
    exact (((hφ (f w)).comp w
      (((nativeTranslatedEndChart_contMDiffOn G side c hc anchor e he) w hw').contMDiffAt
        (f.open_source.mem_nhds hw'))).contDiffAt).contDiffWithinAt
  have hd := nativeScalarCutoff_gradient_sq e.source e.open_source (φ ∘ f) hf ψ hψ z (hsub hz)
  have hb := hbound p T hT epsilon hepsilon c hc z hz
  obtain ⟨hzero,hone⟩ := hcoeff z hz
  have hterm0 := mul_le_mul_of_nonneg_right hzero (sq_nonneg ‖fderiv ℝ (φ ∘ f) z‖)
  have hterm1 := mul_le_mul_of_nonneg_right hone (sq_nonneg (φ (f z)))
  change (φ (f z))^2 + ‖fderiv ℝ (φ ∘ f) z‖^2 ≤ B *
    (‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T (f z)‖^2 +
      ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) (f z)‖^2) at hb
  change ‖fderiv ℝ (fun y => ψ y * (φ ∘ f) y) z‖^2 ≤
    2 * (ψ z)^2 * ‖fderiv ℝ (φ ∘ f) z‖^2 + 2 * ‖fderiv ℝ ψ z‖^2 * (φ (f z))^2 at hd
  have hsmall : ‖fderiv ℝ (fun y => ψ y * (φ ∘ f) y) z‖^2 ≤
      2 * P * ((φ (f z))^2 + ‖fderiv ℝ (φ ∘ f) z‖^2) := by
    nlinarith only [hd,hterm0,hterm1]
  change ‖fderiv ℝ (fun y => ψ y * (φ ∘ f) y) z‖^2 ≤ _
  calc
    _ ≤ 2 * P * ((φ (f z))^2 + ‖fderiv ℝ (φ ∘ f) z‖^2) := hsmall
    _ ≤ 2 * P * (B *
        (‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T (f z)‖^2 +
          ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) (f z)‖^2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end KnotHolonomy.ContractRevision20261020.NativeUniformTensorParameter
