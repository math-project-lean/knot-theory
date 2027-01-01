import KnotHolonomy.ContractRevision20261020.NativeUniformTensorParameter
import KnotHolonomy.ContractRevision20261020.NativeScalarCutoffIntegral
import KnotHolonomy.ContractRevision20261020.NativeEndScalarIntegralBounds
import KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit

/-!
The actual physical L4 estimate on every translated ordinary end patch.
The fixed genuine chart, compact cutoff and original metric select one
finite constant before the tensor rank, tensor or translation. Its right
side is the actual restricted zeroth/first native tensor energy of the
SAME original tensor. Positive scalar regularizations are removed by
the verified concrete norm limit, without changing the tensor witness.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeEndTensorSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeUniformTensorParameter NativeScalarCutoffIntegral
open NativeEndScalarIntegralBounds NativeRegularizedNormLimit
open NativeEndReferenceCalculus NativeEndTranslationMeasure

theorem nativeENNReal_norm_sq_energy_bound
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (x : X) (y : Y) (z : Z) (C : ℝ) (hC : 0 ≤ C)
    (h : ‖x‖^2 ≤ C * (‖y‖^2 + ‖z‖^2)) :
    ‖x‖ₑ^2 ≤ ENNReal.ofReal C * (‖y‖ₑ^2 + ‖z‖ₑ^2) := by
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hC,
    ENNReal.ofReal_add (sq_nonneg ‖y‖) (sq_nonneg ‖z‖),
    ENNReal.ofReal_pow (norm_nonneg x),ENNReal.ofReal_pow (norm_nonneg y),
    ENNReal.ofReal_pow (norm_nonneg z),ofReal_norm,ofReal_norm,ofReal_norm] at he
  exact he

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
local instance nativeEndTensorSobolevMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeEndTensorSobolevBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Only the scalar norm is used for measurability; no regularity of
the preferred vector-valued frame selector is assumed. -/
theorem nativeActualTensorPairEnergy_measurable (g : ASDGeometry.Metric G) {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      Measurable (fun q =>
        ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT) q‖ₑ^2) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT
  have hn := actualAdjointTensorNorm_continuous E J g basis T hT
  have hDT := nativeCovariantTensor_smooth ASDAdjoint.AdjointModel basis g Dref.val
    Dref.property.1 T hT
  have hdn := actualAdjointTensorNorm_continuous E J g basis _ hDT
  have h := (hn.measurable.enorm.pow_const 2).add (hdn.measurable.enorm.pow_const 2)
  simpa only [enorm_norm,Pi.add_def] using h

/-- The finite geometric constant controls every small physical patch
where the fixed cutoff is one, on every outward translate. The energy
uses exactly the physical image of that cutoff's fixed support. -/
theorem nativeTranslatedEndChart_tensor_lintegral_four
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (hi : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞ e.symm e.target)
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ e.source) (ht : ∀ z ∈ tsupport ψ, 1 < (e z).val.2.val) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (hc : 0 ≤ c)
      (W : Set (Model 4)), MeasurableSet W → W ⊆ tsupport ψ →
      (∀ z ∈ W, ψ z = 1) →
      (∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' W,
        ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T q‖ₑ^4 ∂μ) ≤
      C * (∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' tsupport ψ,
        ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T q‖ₑ^2 +
        ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT) q‖ₑ^2 ∂μ)^2 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨L,hL,hgradient⟩ := nativeTranslatedEndChart_cutoff_tensor_gradient_uniform
    G E J basis Aref Dref nu D hD side anchor e he ψ hψ hsupp hsub ht
  obtain ⟨A,B,hA,hB,hcomparison⟩ := nativeTranslatedEndChart_compact_integral_comparison
    G nu D hD μ hμ side anchor e he hi (tsupport ψ) hsupp hsub
  let C : ℝ≥0∞ := B * ((nativeFourSobolevConstant : ℝ≥0∞)^4 * (ENNReal.ofReal L)^2) * A^2
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  refine ⟨C,hC,?_⟩
  intro p T hT c hc W hW hWsub hone
  let P := nativeTranslatedEndChart G side c hc anchor e
  let DT := nativeCovariantTensor ASDAdjoint.AdjointModel D.metric Dref.val T hT
  let H : ASDGeometry.Complement G → ℝ≥0∞ := fun q =>
    ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T q‖ₑ^2 +
    ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) DT q‖ₑ^2
  have hH : Measurable H := nativeActualTensorPairEnergy_measurable G E J basis Aref Dref
    D.metric T hT
  change (∫⁻ q in P '' W,
    ‖weightedTensor ASDAdjoint.AdjointModel D.metric basis (fun _ => 1) T q‖ₑ^4 ∂μ) ≤
      C * (∫⁻ q in P '' tsupport ψ, H q ∂μ)^2
  apply actualTensorRegularizedNorm_lintegral_pow_limit E J D.metric basis
    (μ.restrict (P '' W)) 4 (C * (∫⁻ q in P '' tsupport ψ, H q ∂μ)^2) T hT
  intro epsilon hepsilon
  let φ := nativeTensorRegularizedNorm E J D.metric basis epsilon T
  have hφ := nativeTensorRegularizedNorm_contMDiff E J D.metric basis epsilon hepsilon T hT
  have hφmeas : Measurable (fun q => ‖φ q‖ₑ^4) := hφ.continuous.measurable.enorm.pow_const 4
  have hpull : (∫⁻ z in tsupport ψ, H (P z)) ≤
      A * ∫⁻ q in P '' tsupport ψ, H q ∂μ :=
    (hcomparison c hc (tsupport ψ) (isClosed_tsupport ψ).measurableSet subset_rfl ht H hH).1
  have hpush : (∫⁻ q in P '' W, ‖φ q‖ₑ^4 ∂μ) ≤
      B * ∫⁻ z in W, ‖φ (P z)‖ₑ^4 :=
    (hcomparison c hc W hW hWsub (fun z hz => ht z (hWsub hz))
      (fun q => ‖φ q‖ₑ^4) hφmeas).2
  have hf : ContDiffOn ℝ ∞ (φ ∘ P) e.source := by
    intro z hz
    have hz' : z ∈ P.source := by simpa only [P,nativeTranslatedEndChart_source] using hz
    exact (((hφ (P z)).comp z
      (((nativeTranslatedEndChart_contMDiffOn G side c hc anchor e he) z hz').contMDiffAt
        (P.open_source.mem_nhds hz'))).contDiffAt).contDiffWithinAt
  have hgrad : ∀ z ∈ tsupport ψ,
      ‖fderiv ℝ (fun y => ψ y * (φ ∘ P) y) z‖ₑ^2 ≤ ENNReal.ofReal L * H (P z) := by
    intro z hz
    exact nativeENNReal_norm_sq_energy_bound _ _ _ L hL.le
      (hgradient p T hT epsilon hepsilon c hc z hz)
  have hcut := nativeLocalCutoff_lintegral_four_le_restricted_energy e.source e.open_source
    (φ ∘ P) hf ψ hψ hsupp hsub (H ∘ P) (ENNReal.ofReal L) ENNReal.ofReal_ne_top hgrad
  have hinner : (∫⁻ z in W, ‖φ (P z)‖ₑ^4) ≤ ∫⁻ z, ‖ψ z * (φ ∘ P) z‖ₑ^4 := by
    calc
      _ = ∫⁻ z in W, ‖ψ z * (φ ∘ P) z‖ₑ^4 := by
        apply setLIntegral_congr_fun hW
        intro z hz
        dsimp only [Function.comp_def]
        rw [hone z hz,one_mul]
      _ ≤ _ := setLIntegral_le_lintegral W _
  calc
    _ ≤ B * ∫⁻ z in W, ‖φ (P z)‖ₑ^4 := hpush
    _ ≤ B * ∫⁻ z, ‖ψ z * (φ ∘ P) z‖ₑ^4 := _root_.mul_le_mul_right hinner B
    _ ≤ B * (((nativeFourSobolevConstant : ℝ≥0∞)^4 * (ENNReal.ofReal L)^2) *
        (∫⁻ z in tsupport ψ, H (P z))^2) := _root_.mul_le_mul_right hcut B
    _ ≤ B * (((nativeFourSobolevConstant : ℝ≥0∞)^4 * (ENNReal.ofReal L)^2) *
        (A * ∫⁻ q in P '' tsupport ψ, H q ∂μ)^2) :=
      _root_.mul_le_mul_right (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left hpull) _) B
    _ = _ := by dsimp only [C]; ring

end KnotHolonomy.ContractRevision20261020.NativeEndTensorSobolev
