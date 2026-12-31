import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds
import KnotHolonomy.ProofExecution20261113.OriginalActualSourceCodifferentialDeterminesTheEntireClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsControlTheSameInjectiveScalarGraph

universe u

private theorem test_inequality_on_core
    {H : Type*} [TopologicalSpace H] {T : Type*}
    (rep : T → H → Prop)
    (approx : ∀ a : H, ∃ (β : ℕ → T) (v : ℕ → H),
      (∀ j, rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a))
    (f g : H → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∀ (β : T) (a : H), rep β a → f a ≤ g a) ↔ ∀ a : H, f a ≤ g a := by
  constructor
  · intro h a
    obtain ⟨β, v, hv, ha⟩ := approx a
    exact le_of_tendsto_of_tendsto ((hf.tendsto a).comp ha) ((hg.tendsto a).comp ha)
      (Eventually.of_forall fun j => h (β j) (v j) (hv j))
  · exact fun h _ a _ => h a

private theorem convergence_from_two_reads
    {H Y K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (D : H →L[ℝ] Y) (R : H →L[ℝ] K) (C : ℝ)
    (bound : ∀ a b : H, ‖a - b‖ ≤ C * (‖D a - D b‖ + ‖R a - R b‖))
    (v : ℕ → H) (a : H) :
    Tendsto v atTop (𝓝 a) ↔
      Tendsto (fun j => D (v j)) atTop (𝓝 (D a)) ∧
      Tendsto (fun j => R (v j)) atTop (𝓝 (R a)) := by
  constructor
  · intro hv
    exact ⟨(D.continuous.tendsto a).comp hv, (R.continuous.tendsto a).comp hv⟩
  · rintro ⟨hd, hr⟩
    have hD := tendsto_iff_norm_sub_tendsto_zero.mp hd
    have hR := tendsto_iff_norm_sub_tendsto_zero.mp hr
    have h := (hD.add hR).const_mul C
    rw [add_zero, mul_zero] at h
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => bound (v j) a) h)

theorem the_actual_source_ends_control_the_same_injective_scalar_graph :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions),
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) → Z a = 0) →
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    Injective δ ∧ LinearMap.ker δ.toLinearMap = ⊥ ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i =
      -(∑ k : Fin 4, A a q (k,k,i))) → L = δ) ∧
    (∀ a : X, ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, (v j).val = graph (β j)) ∧ Tendsto v atTop (𝓝 a) ∧
      Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
      Tendsto (fun j => J (v j)) atTop (𝓝 (J a)) ∧
      ∀ i : Fin 3, ∃ b : ℕ → Core,
        (∀ j, (Cut i (v j)).val = graph (b j)) ∧
        (∀ j (q : P), (b j).val q = χP i q • (β j).val q) ∧
        Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) ∧
        Tendsto (fun j => Z (Cut i (v j))) atTop (𝓝 (Z (Cut i a))) ∧
        Tendsto (fun j => A (Cut i (v j))) atTop (𝓝 (A (Cut i a))) ∧
        Tendsto (fun j => δ (Cut i (v j))) atTop (𝓝 (δ (Cut i a)))) ∧
    (∀ (i : Fin 3) (gap : ℝ),
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) ↔
      (∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2)) ∧
    (∀ (i : Fin 3) (C₁ : ℝ),
      (∀ (β : Core) (a : X), a.val = graph β →
        ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) ↔
      (∀ a : X, ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2))) ∧
    ∀ gap C₁ : ℝ, 0 < gap →
      (∀ (i : Fin 3), i ≠ 0 → ∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) →
      (∀ (i : Fin 3), i ≠ 0 → ∀ (β : Core) (a : X), a.val = graph β →
        ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) →
      ∃ E₀ C : ℝ, 0 < E₀ ∧ 0 < C ∧
        (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (‖δ a‖ ^ 2 + ‖J a‖ ^ 2)) ∧
        (∀ a : X, ‖J a‖ ^ 2 ≤ C * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
        (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
        (∀ a b : X, ‖a - b‖ ≤ Real.sqrt (E₀ * (1 + C)) *
          (‖δ a - δ b‖ + ‖R a - R b‖)) ∧
        (∀ a b : X, ‖A a - A b‖ ^ 2 ≤
          E₀ * (‖δ a - δ b‖ ^ 2 + ‖Z a - Z b‖ ^ 2)) ∧
        (∀ a b : X, ‖Z a - Z b‖ ^ 2 ≤
          C * (‖δ a - δ b‖ ^ 2 + ‖R a - R b‖ ^ 2)) ∧
        ∀ (v : ℕ → X) (a : X),
          Tendsto v atTop (𝓝 a) ↔
            Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
            Tendsto (fun j => R (v j)) atTop (𝓝 (R a)) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne
    Core graph X Z A hFrames ht expand height Q E angle B μB
  obtain ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    _, _, _, _, _, _, _, _, _, _, hGlobal⟩ :=
    OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds.the_native_graph_combines_compact_body_energy_with_both_end_bounds
      S hS hFrames
  obtain ⟨_, _, _, _, _, D, _, _, _, _, hUnique, _, hInjective, _, hKer, _⟩ :=
    (OriginalActualSourceCodifferentialDeterminesTheEntireClosedGraph.actualSourceCodifferentialDeterminesTheEntireClosedGraph
      S hS hFrames).mp ht
  have hSame : δ = D := hUnique δ hTrace
  rw [← hSame] at hInjective hKer hUnique
  obtain ⟨_, _, _, hDense⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences
      S
  let rep (β : Core) (a : X) := a.val = graph β
  have hApprox (a : X) : ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a) := by
    obtain ⟨β, v, hv, ha, _⟩ := hDense a
    exact ⟨β, v, hv, ha⟩
  let unpack := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let firstJet : X →L[ℝ] H₃ :=
    (ContinuousLinearMap.snd ℝ H₂ H₃).comp (unpack.toContinuousLinearMap.comp X.subtypeL)
  have hA : Continuous A := firstJet.continuous
  have hZ : Continuous Z :=
    ((ContinuousLinearMap.fst ℝ H₂ H₃).comp
      (unpack.toContinuousLinearMap.comp X.subtypeL)).continuous
  have hGap (i : Fin 3) (gap : ℝ) :
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) ↔
      (∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) :=
    test_inequality_on_core rep hApprox
      (fun a => gap * ‖Z (Cut i a)‖ ^ 2)
      (fun a => ‖δ (Cut i a)‖ ^ 2)
      (continuous_const.mul (((hZ.comp (Cut i).continuous).norm).pow 2))
      (((δ.continuous.comp (Cut i).continuous).norm).pow 2)
  have hEnergy (i : Fin 3) (C₁ : ℝ) :
      (∀ (β : Core) (a : X), a.val = graph β →
        ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) ↔
      (∀ a : X, ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) :=
    test_inequality_on_core rep hApprox
      (fun a => ‖A (Cut i a)‖ ^ 2)
      (fun a => C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2))
      (((hA.comp (Cut i).continuous).norm).pow 2)
      (continuous_const.mul ((δ.continuous.norm.pow 2).add (hZ.norm.pow 2)))
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    hInjective, hKer, hUnique, ?_, hGap, hEnergy, ?_⟩
  · intro a
    obtain ⟨β, v, hv, ha⟩ := hApprox a
    refine ⟨β, v, hv, ha, (δ.continuous.tendsto a).comp ha,
      (J.continuous.tendsto a).comp ha, ?_⟩
    intro i
    choose b hb hbval using fun j => hCore i (β j) (v j) (hv j)
    have hCut : Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) :=
      ((Cut i).continuous.tendsto a).comp ha
    exact ⟨b, hbval, hb, hCut, (hZ.tendsto _).comp hCut,
      (hA.tendsto _).comp hCut, (δ.continuous.tendsto _).comp hCut⟩
  · intro gap C₁ hpos hg he
    obtain ⟨E₀, C, hE, hC, hGraph, hZero, hFull, hDiff, _⟩ :=
      hGlobal gap C₁ hpos
        (fun i a hi => (hGap i gap).mp (hg i hi) a)
        (fun i a hi => (hEnergy i C₁).mp (he i hi) a)
    refine ⟨E₀, C, hE, hC, hGraph, hZero, hFull, hDiff, ?_, ?_,
      convergence_from_two_reads δ R _ hDiff⟩
    · intro a b
      have h := hGraph (a - b)
      rw [hNorm, map_sub, map_sub, hJ a, hJ b] at h
      have hsub : A (a - b) = A a - A b := map_sub firstJet a b
      rw [← hsub]
      exact (le_add_of_nonneg_left (sq_nonneg ‖Z a - Z b‖)).trans h
    · intro a b
      have h := hZero (a - b)
      rw [map_sub, map_sub, map_sub, hJ a, hJ b] at h
      exact h

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions),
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) → Z a = 0) →
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    Injective δ ∧ LinearMap.ker δ.toLinearMap = ⊥ ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i =
      -(∑ k : Fin 4, A a q (k,k,i))) → L = δ) ∧
    (∀ a : X, ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, (v j).val = graph (β j)) ∧ Tendsto v atTop (𝓝 a) ∧
      Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
      Tendsto (fun j => J (v j)) atTop (𝓝 (J a)) ∧
      ∀ i : Fin 3, ∃ b : ℕ → Core,
        (∀ j, (Cut i (v j)).val = graph (b j)) ∧
        (∀ j (q : P), (b j).val q = χP i q • (β j).val q) ∧
        Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) ∧
        Tendsto (fun j => Z (Cut i (v j))) atTop (𝓝 (Z (Cut i a))) ∧
        Tendsto (fun j => A (Cut i (v j))) atTop (𝓝 (A (Cut i a))) ∧
        Tendsto (fun j => δ (Cut i (v j))) atTop (𝓝 (δ (Cut i a)))) ∧
    (∀ (i : Fin 3) (gap : ℝ),
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) ↔
      (∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2)) ∧
    (∀ (i : Fin 3) (C₁ : ℝ),
      (∀ (β : Core) (a : X), a.val = graph β →
        ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) ↔
      (∀ a : X, ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2))) ∧
    ∀ gap C₁ : ℝ, 0 < gap →
      (∀ (i : Fin 3), i ≠ 0 → ∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2) →
      (∀ (i : Fin 3), i ≠ 0 → ∀ (β : Core) (a : X), a.val = graph β →
        ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2)) →
      ∃ E₀ C : ℝ, 0 < E₀ ∧ 0 < C ∧
        (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (‖δ a‖ ^ 2 + ‖J a‖ ^ 2)) ∧
        (∀ a : X, ‖J a‖ ^ 2 ≤ C * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
        (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
        (∀ a b : X, ‖a - b‖ ≤ Real.sqrt (E₀ * (1 + C)) *
          (‖δ a - δ b‖ + ‖R a - R b‖)) ∧
        (∀ a b : X, ‖A a - A b‖ ^ 2 ≤
          E₀ * (‖δ a - δ b‖ ^ 2 + ‖Z a - Z b‖ ^ 2)) ∧
        (∀ a b : X, ‖Z a - Z b‖ ^ 2 ≤
          C * (‖δ a - δ b‖ ^ 2 + ‖R a - R b‖ ^ 2)) ∧
        ∀ (v : ℕ → X) (a : X),
          Tendsto v atTop (𝓝 a) ↔
            Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
            Tendsto (fun j => R (v j)) atTop (𝓝 (R a)) := the_actual_source_ends_control_the_same_injective_scalar_graph.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsControlTheSameInjectiveScalarGraph
