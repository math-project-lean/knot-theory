import KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMultiplierTwiceRetainsTheActualNegativeTraceError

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTwiceCutPhysicalTestSuppliesTheTwoExactDualPairings

universe u

open private l2_scalar_multiplier from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential

section Pairings

variable {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure P}

private theorem trace_pairing
    (χ : P → ℝ) (y y' h a E : Lp V 2 μ)
    (hh : ⇑h =ᵐ[μ] fun q => χ q • y q)
    (hy : ⇑y' =ᵐ[μ] fun q => χ q • (a q + E q)) :
    ⟪y, y'⟫_ℝ = ⟪h, a + E⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh, hy, Lp.coeFn_add a E] with q hq hq' ha
  change (a + E) q = a q + E q at ha
  rw [hq, hq', ha, real_inner_smul_left, real_inner_smul_right]

private theorem weighted_pairing
    (χ : P → ℝ) (hχ : Measurable χ) (hχ₀ : ∀ q, 0 ≤ χ q)
    (N : ℝ) (φ : P → ℝ) (f fbar z z' : Lp V 2 μ)
    (hN : 0 < N) (hφ : Measurable φ) (hφ₀ : ∀ q, 0 < φ q)
    (hBound : ∀ q, N * φ q * χ q ≤ 1)
    (hf : ⇑f =ᵐ[μ] fun q => φ q • fbar q)
    (hz : ⇑z' =ᵐ[μ] fun q => χ q • z q) :
    ∃ g : Lp V 2 μ, N * ⟪f, z'⟫_ℝ = ⟪g, z⟫_ℝ ∧ ‖g‖ ≤ ‖fbar‖ := by
  let w := fun q => N * φ q * χ q
  have hw : Measurable w := (measurable_const.mul hφ).mul hχ
  have hw₀ (q : P) : 0 ≤ w q := mul_nonneg (mul_nonneg hN.le (hφ₀ q).le) (hχ₀ q)
  obtain ⟨T, hT⟩ := l2_scalar_multiplier (V := V) (μ := μ) hw hw₀ hBound
  refine ⟨T fbar, ?_, ?_⟩
  · rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hf, hz, hT fbar] with q hq hq' ht
    rw [hq, hq', ht, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
    unfold w
    ring
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT fbar] with q ht
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ q)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBound q)

end Pairings

theorem the_same_twice_cut_physical_test_supplies_the_two_exact_dual_pairings :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  ∀ δ : X →L[ℝ] H₁,
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
  ∀ (χ : M → ℝ) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
        (ASDGeometry.uniformizingSource G ν chart)) →
    0 ≤ c →
    (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q) →
    ∀ x : X,
    ∀ (N : ℝ) (φ : P → ℝ) (f fbar : H₂),
      0 < N → Measurable φ → (∀ q, 0 < φ q) →
      (∀ q, N * φ q * χP q ≤ 1) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      ∃ (u v : X) (h E : H₁) (g : H₂),
        (⇑h =ᵐ[μ] fun q => χP q • δ x q) ∧ δ u = h + E ∧
        ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖Z u‖ ^ 2 ∧
        ⟪δ x, δ v⟫_ℝ = ⟪h, δ u + E⟫_ℝ ∧
        N * ⟪f, Z v⟫_ℝ = ⟪g, Z u⟫_ℝ ∧ ‖g‖ ≤ ‖fbar‖ := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z
    hFrames δ hTrace χ c χP dχ hRange hSmooth hCover hc hBound x N φ f fbar hN hφ hφ₀ hScale hf
  obtain ⟨u, v, h, E, hh, hu, _, hz, hv, hE⟩ :=
    OriginalTheSameBoundedMultiplierTwiceRetainsTheActualNegativeTraceError.the_same_bounded_multiplier_twice_retains_the_actual_negative_trace_error
      S hFrames δ hTrace χ c hRange hSmooth hCover hc hBound x
  obtain ⟨g', hg', hNorm⟩ := weighted_pairing χP hSmooth.continuous.measurable
    (fun q => (hRange q).1) N φ f fbar (Z u) (Z v) hN hφ hφ₀ hScale hf hz
  exact ⟨u, v, h, E, g', hh, hu, hE,
    trace_pairing χP (δ x) (δ v) h (δ u) E hh hv, hg', hNorm⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  ∀ δ : X →L[ℝ] H₁,
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
  ∀ (χ : M → ℝ) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
        (ASDGeometry.uniformizingSource G ν chart)) →
    0 ≤ c →
    (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q) →
    ∀ x : X,
    ∀ (N : ℝ) (φ : P → ℝ) (f fbar : H₂),
      0 < N → Measurable φ → (∀ q, 0 < φ q) →
      (∀ q, N * φ q * χP q ≤ 1) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      ∃ (u v : X) (h E : H₁) (g : H₂),
        (⇑h =ᵐ[μ] fun q => χP q • δ x q) ∧ δ u = h + E ∧
        ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖Z u‖ ^ 2 ∧
        ⟪δ x, δ v⟫_ℝ = ⟪h, δ u + E⟫_ℝ ∧
        N * ⟪f, Z v⟫_ℝ = ⟪g, Z u⟫_ℝ ∧ ‖g‖ ≤ ‖fbar‖ := the_same_twice_cut_physical_test_supplies_the_two_exact_dual_pairings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTwiceCutPhysicalTestSuppliesTheTwoExactDualPairings
