import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedReciprocalGivesTheWeightedChosenScalarCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedEstimateHoldsForThePhysicalTensorReadout

universe u

private theorem readout_bound
    {P V W : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure P}
    (φ : P → ℝ) (y : P → V) (F : P → W) (d C : ℝ)
    (hφ : Measurable φ)
    (hsq : ∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2)
    (hmem : MemLp F 2 μ)
    (hw : MemLp (fun q => (φ q)⁻¹ • y q) 2 μ)
    (hb : eLpNorm (fun q => (φ q)⁻¹ • y q) 2 μ ≤ ENNReal.ofReal C) :
    MemLp (fun q => (φ q)⁻¹ • F q) 2 μ ∧
    eLpNorm (fun q => (φ q)⁻¹ • F q) 2 μ ≤ ENNReal.ofReal (|d| * C) := by
  let w := fun q => (φ q)⁻¹ • y q
  let t := fun q => (φ q)⁻¹ • F q
  have ht : AEStronglyMeasurable t μ :=
    hφ.inv.aestronglyMeasurable.smul hmem.aestronglyMeasurable
  have hd : AEStronglyMeasurable (d • w) μ :=
    (hw.const_smul d).aestronglyMeasurable
  have heq : eLpNorm t 2 μ = eLpNorm (d • w) 2 μ := by
    apply eLpNorm_congr_norm_ae ht hd
    filter_upwards [hsq] with q hq
    have hnorm : ‖F q‖ = |d| * ‖y q‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, sq_abs, hq]
    change ‖(φ q)⁻¹ • F q‖ = ‖d • (φ q)⁻¹ • y q‖
    rw [norm_smul, norm_smul, norm_smul, hnorm, Real.norm_eq_abs d, mul_left_comm]
  have hb' : eLpNorm t 2 μ ≤ ENNReal.ofReal (|d| * C) := by
    rw [heq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs d,
      ENNReal.ofReal_mul (abs_nonneg d)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  exact ⟨memLp_iff.mpr (hb'.trans_lt ENNReal.ofReal_lt_top), hb'⟩

theorem the_same_weighted_estimate_holds_for_the_physical_tensor_readout :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ f, correct f ∈ Set.range δ) →
    ∀ (φ : P → ℝ) (χ : ℕ → M → ℝ) (c : ℝ) (f fbar : H₂),
      Measurable φ → (∀ q, 0 < φ q) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      0 ≤ c → 24576 * c ^ 2 ≤ c₀ / 4 →
      (∀ n (q : P), χ n q.val = (1 + ((n : ℝ) + 1) * φ q)⁻¹) →
      (∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q)) →
      0 < ν →
      let E := S.bundle;
      let J := S.adjoint;
      letI := J.fiberBundle;
      letI := J.vectorBundle;
      letI := J.smoothBundle;
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
      ∀ (j : ASDAdjoint.CovariantTensor E 0) (d : ℝ),
      (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
      (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = correct f q i • j q 0) →
      let w := fun q : P => (φ q)⁻¹ • correct f q;
      MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) ∧
      MemLp (fun q => (φ q)⁻¹ • F q) 2 μ ∧
      eLpNorm (fun q => (φ q)⁻¹ • F q) 2 μ ≤
        ENNReal.ofReal (|d| * (2 * ‖fbar‖ / Real.sqrt c₀)) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests δ c₀ correct hδ hc hbound hTests
    hrange φ χ c f fbar hφ hpos hf hc' hsmall hχ hregular
    hν E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro T hT Ft j d hj hTj w
  obtain ⟨hw, hb⟩ :=
    OriginalOneBoundedReciprocalGivesTheWeightedChosenScalarCorrection.one_bounded_reciprocal_gives_the_weighted_chosen_scalar_correction
      S hS hFrames δ c₀ correct hδ hc hbound hTests hrange φ χ c f fbar
      hφ hpos hf hc' hsmall hχ hregular
  obtain ⟨hsq, hmem, _⟩ :=
    OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem.the_same_chosen_axis_correction_enters_the_physical_twelve_row_system
      S hS hFrames hν T hT j (correct f) d hj hTj
  exact ⟨hw, hb, readout_bound φ (⇑(correct f)) Ft d
    (2 * ‖fbar‖ / Real.sqrt c₀) hφ hsq hmem hw hb⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ f, correct f ∈ Set.range δ) →
    ∀ (φ : P → ℝ) (χ : ℕ → M → ℝ) (c : ℝ) (f fbar : H₂),
      Measurable φ → (∀ q, 0 < φ q) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      0 ≤ c → 24576 * c ^ 2 ≤ c₀ / 4 →
      (∀ n (q : P), χ n q.val = (1 + ((n : ℝ) + 1) * φ q)⁻¹) →
      (∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q)) →
      0 < ν →
      let E := S.bundle;
      let J := S.adjoint;
      letI := J.fiberBundle;
      letI := J.vectorBundle;
      letI := J.smoothBundle;
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
      ∀ (j : ASDAdjoint.CovariantTensor E 0) (d : ℝ),
      (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
      (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = correct f q i • j q 0) →
      let w := fun q : P => (φ q)⁻¹ • correct f q;
      MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) ∧
      MemLp (fun q => (φ q)⁻¹ • F q) 2 μ ∧
      eLpNorm (fun q => (φ q)⁻¹ • F q) 2 μ ≤
        ENNReal.ofReal (|d| * (2 * ‖fbar‖ / Real.sqrt c₀)) := the_same_weighted_estimate_holds_for_the_physical_tensor_readout.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedEstimateHoldsForThePhysicalTensorReadout
