import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedEstimateHoldsForThePhysicalTensorReadout
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWeightIsAdmissibleInsideAnyPositiveGapOfTheSameCorrection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSmallPhysicalWeightAdmitsEveryBoundedHeightCorrection

universe u

private theorem inverse_weight_on_compact_support
    {P : Type*} {M : Type*} {V : Type*} [MeasurableSpace P] [TopologicalSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure P) (basePoint : P → M) (Φ : M → ℝ)
    (hΦ : Continuous Φ) (hpos : ∀ x, 0 < Φ x)
    (hm : Measurable (fun q => Φ (basePoint q))) (f : Lp V 2 μ)
    (K : Set M) (hK : IsCompact K)
    (hs : ∀ᵐ q ∂μ, basePoint q ∉ K → f q = 0) :
    ∃ fbar : Lp V 2 μ, (⇑f =ᵐ[μ] fun q => Φ (basePoint q) • fbar q) := by
  let u := fun q => (Φ (basePoint q))⁻¹ • f q
  have hcont : Continuous (fun x => (Φ x)⁻¹) :=
    hΦ.inv₀ (fun x => (hpos x).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas : AEStronglyMeasurable u μ :=
    (hm.inv.aestronglyMeasurable (μ := μ)).smul (Lp.memLp f).aestronglyMeasurable
  have hu : MemLp u 2 μ := by
    apply (Lp.memLp f).of_le_mul (c := B) hmeas
    filter_upwards [hs] with q hq
    change ‖(Φ (basePoint q))⁻¹ • f q‖ ≤ B * ‖f q‖
    by_cases h : basePoint q ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB (basePoint q) h) (norm_nonneg _)
    · simp only [hq h, smul_zero, norm_zero, mul_zero, le_refl]
  refine ⟨hu.toLp u, ?_⟩
  filter_upwards [hu.coeFn_toLp] with q hq
  rw [hq]
  exact (smul_inv_smul₀ (hpos (basePoint q)).ne' (f q)).symm

theorem the_same_small_physical_weight_admits_every_bounded_height_correction :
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
    0 < ν → ∀ ε : ℝ, 0 < ε →
    ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ l < ε ∧
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      ∀ f : H₂, (∃ K : Set M, IsCompact K ∧ ∀ᵐ q ∂μ, q.val ∉ K → f q = 0) →
      ∃ fbar : H₂, (⇑f =ᵐ[μ] fun q => φ q • fbar q) ∧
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
    hrange hν ε hε
  obtain ⟨t, C, _, ht, _, _, hall⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWeightIsAdmissibleInsideAnyPositiveGapOfTheSameCorrection.the_true_end_weight_is_admissible_inside_any_positive_gap_of_the_same_correction
      S hν hS
  obtain ⟨l, hl, hlt, hnn, hsmall, hdata, _⟩ := hall c₀ ε hc hε
  let Φ := fun x : M => Real.exp (-(l * t x))
  let φ := fun q : P => Φ q.val
  let χ := fun (n : ℕ) (x : M) => (1 + ((n : ℝ) + 1) * Φ x)⁻¹
  obtain ⟨hreg, hend, hinv, hmeas, hpos, _, hχ⟩ := hdata
  refine ⟨l, φ, hl, hlt, ?_⟩
  intro S'
  refine ⟨hreg, hend, hinv, hmeas, hpos, ?_⟩
  intro f hs
  obtain ⟨Q, hQ, hzero⟩ := hs
  have hΦ : Continuous Φ := Real.continuous_exp.comp ((continuous_const (y := l)).mul ht).neg
  obtain ⟨fbar, hf⟩ :=
    inverse_weight_on_compact_support μ (fun q : P => q.val) Φ hΦ
      (fun _ => Real.exp_pos _) hmeas f Q hQ hzero
  refine ⟨fbar, hf, ?_⟩
  exact KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedEstimateHoldsForThePhysicalTensorReadout.the_same_weighted_estimate_holds_for_the_physical_tensor_readout
    S hS hFrames δ c₀ correct hδ hc hbound hTests hrange φ χ (l * C) f fbar
    hmeas hpos hf hnn hsmall (fun _ _ => rfl) hχ hν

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
    0 < ν → ∀ ε : ℝ, 0 < ε →
    ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ l < ε ∧
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      ∀ f : H₂, (∃ K : Set M, IsCompact K ∧ ∀ᵐ q ∂μ, q.val ∉ K → f q = 0) →
      ∃ fbar : H₂, (⇑f =ᵐ[μ] fun q => φ q • fbar q) ∧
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
        ENNReal.ofReal (|d| * (2 * ‖fbar‖ / Real.sqrt c₀)) := the_same_small_physical_weight_admits_every_bounded_height_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSmallPhysicalWeightAdmitsEveryBoundedHeightCorrection
