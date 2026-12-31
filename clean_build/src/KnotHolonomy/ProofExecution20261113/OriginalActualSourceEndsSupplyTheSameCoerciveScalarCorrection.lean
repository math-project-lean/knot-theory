import KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsControlTheSameInjectiveScalarGraph
import KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeInverseSuppliesItsSameCoexactCorrection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsSupplyTheSameCoerciveScalarCorrection

universe u

private theorem closed_range_from_coercivity
    {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : H →L[ℝ] Y) (κ : ℝ) (hκ : 0 < κ)
    (lower : ∀ a, κ * ‖a‖ ^ 2 ≤ ‖D a‖ ^ 2) :
    (∀ a b : H, ‖a - b‖ ≤ (Real.sqrt κ)⁻¹ * ‖D a - D b‖) ∧
    IsClosed (Set.range D) := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have bound (a : H) : ‖a‖ ≤ (Real.sqrt κ)⁻¹ * ‖D a‖ := by
    apply (le_inv_mul_iff₀ hs).mpr
    have h := Real.sqrt_le_sqrt (lower a)
    rw [Real.sqrt_mul hκ.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have anti : AntilipschitzWith (Real.sqrt κ)⁻¹.toNNReal D := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro a
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hs.le)]
    exact bound a
  refine ⟨?_, anti.isClosed_range D.uniformContinuous⟩
  intro a b
  rw [← map_sub]
  exact bound (a - b)

private theorem equality_on_smooth_tests
    {H T : Type*} [TopologicalSpace H] (rep : T → H → Prop)
    (approx : ∀ a : H, ∃ (β : ℕ → T) (v : ℕ → H),
      (∀ j, rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a))
    (f g : H → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∀ (β : T) (v : H), rep β v → f v = g v) ↔ ∀ v : H, f v = g v := by
  constructor
  · intro h a
    obtain ⟨β, v, hv, ha⟩ := approx a
    have hfg : f ∘ v = g ∘ v := funext fun j => h (β j) (v j) (hv j)
    have hlim := (hf.tendsto a).comp ha
    rw [hfg] at hlim
    exact tendsto_nhds_unique hlim ((hg.tendsto a).comp ha)
  · exact fun h _ a _ => h a

private theorem minimum_of_weak_pairing
    {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (D : H →L[ℝ] Y) (u y : Y) (hu : u ∈ Set.range D)
    (h : ∀ v, ⟪y, D v⟫_ℝ = ⟪u, D v⟫_ℝ) :
    ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖y - u‖ ^ 2 ∧
      ‖u‖ ≤ ‖y‖ ∧ (‖y‖ = ‖u‖ ↔ y = u) := by
  have horth : ⟪y - u, u⟫_ℝ = 0 := by
    obtain ⟨a, rfl⟩ := hu
    rw [inner_sub_left, h a, sub_self]
  have hpyth : ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖y - u‖ ^ 2 := by
    calc
      _ = ‖y - u + u‖ ^ 2 := by rw [sub_add_cancel]
      _ = ‖y - u‖ ^ 2 + ‖u‖ ^ 2 := by
        simpa only [horth, mul_zero, add_zero] using norm_add_sq_real (y - u) u
      _ = _ := add_comm _ _
  refine ⟨hpyth, ?_, ?_⟩
  · nlinarith [sq_nonneg ‖y - u‖, norm_nonneg y, norm_nonneg u]
  · constructor
    · intro he
      rw [he] at hpyth
      have hz : ‖y - u‖ = 0 := sq_eq_zero_iff.mp (by linarith only [hpyth])
      exact sub_eq_zero.mp (norm_eq_zero.mp hz)
    · rintro rfl
      rfl

theorem the_actual_source_ends_supply_the_same_coercive_scalar_correction :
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
        ∃ (κ : ℝ) (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
          0 < κ ∧
          (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
          (∀ a b : X, ‖a - b‖ ≤ (Real.sqrt κ)⁻¹ * ‖δ a - δ b‖) ∧
          IsClosed (Set.range δ) ∧
          (∀ y : H₁, y ∈ Set.range δ ↔ ∃! a : X, δ a = y) ∧
          ‖solve‖ ≤ ‖J‖ / κ ∧
          correct = -(δ.comp solve) ∧ ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
          (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
          (∀ f a, (∀ v, ⟪δ a, δ v⟫_ℝ = ⟪f, J v⟫_ℝ) ↔ a = solve f) ∧
          (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
          (∀ f y, y ∈ Set.range δ →
            ((∀ v, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ↔ y = correct f)) ∧
          (∀ f, correct f ∈ Set.range δ) ∧
          (∀ f (y : H₁), (∀ v, ⟪δ v, y⟫_ℝ = 0) → ⟪correct f, y⟫_ℝ = 0) ∧
          (∀ f (a : X), (∀ (β : Core) (v : X), v.val = graph β →
            ⟪δ a, δ v⟫_ℝ = ⟪f, Z v⟫_ℝ) ↔ a = solve f) ∧
          (∀ f (y : H₁), y ∈ Set.range δ →
            ((∀ (β : Core) (v : X), v.val = graph β →
              ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ y = correct f)) ∧
          ∀ f (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
              ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) →
            ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
            ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f) := by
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
    hInj, hKer, hUnique, hSmooth, hGap, hEnergy, hGlobal⟩ :=
    OriginalActualSourceEndsControlTheSameInjectiveScalarGraph.the_actual_source_ends_control_the_same_injective_scalar_graph
      S hS hFrames ht
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    hInj, hKer, hUnique, hSmooth, hGap, hEnergy, ?_⟩
  intro gap C₁ hpos hg he
  obtain ⟨E₀, C, hE, hC, hGraph, hZero, hFull, hDiff, _⟩ :=
    hGlobal gap C₁ hpos hg he
  let _ : CompleteSpace X :=
    (Submodule.span ℝ (range graph)).isClosed_topologicalClosure.completeSpace_coe
  have hδzero (a : X) (ha : δ a = 0) : a = 0 :=
    hInj (ha.trans (map_zero δ).symm)
  obtain ⟨k, hk, hLower, inverse, _, _, hInverse⟩ :=
    OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction.the_same_scalar_hodge_graph_has_its_coercive_weak_inverse
      X H₂ H₁ (Lp V₂ 2 μB) J δ R E₀ C hE hC hCompactR hδzero hGraph hZero
  let U := (LinearMap.range δ.toLinearMap)ᗮ
  have hOrth (a : X) (z : U) : ⟪δ a, U.subtypeL z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp z.property (δ a) ⟨a, rfl⟩
  obtain ⟨t, solve, correct, htpos, hSolveBound, hCorrect, hCorrectBound,
      hWeak, hCoulomb, hCharacter⟩ :=
    OriginalScalarASDHodgeInverseSuppliesItsSameCoexactCorrection.the_same_scalar_hodge_inverse_supplies_its_weak_coexact_correction
      X H₂ H₁ (Lp V₂ 2 μB) U J δ R U.subtypeL E₀ C
      hE hC hCompactR hδzero hGraph hZero hOrth
  let κ := min k t
  have hκ : 0 < κ := lt_min hk htpos
  have hCoercive (a : X) : κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left k t) (sq_nonneg _)).trans (hLower a)
  obtain ⟨hDistance, hClosed⟩ := closed_range_from_coercivity δ κ hκ hCoercive
  have hBound : ‖J‖ / t ≤ ‖J‖ / κ :=
    div_le_div_of_nonneg_left (norm_nonneg J) hκ (min_le_right k t)
  have hApply (f : H₂) : correct f = -δ (solve f) :=
    congrArg (fun L : H₂ →L[ℝ] H₁ => L f) hCorrect
  have hRange (f : H₂) : correct f ∈ Set.range δ :=
    ⟨-solve f, (map_neg δ (solve f)).trans (hApply f).symm⟩
  have hSolve (f : H₂) (v : X) : ⟪δ (solve f), δ v⟫_ℝ = ⟪f, J v⟫_ℝ := by
    have hw := hWeak f v
    rw [hApply, inner_neg_left] at hw
    exact neg_injective hw
  have hSame (f : H₂) : solve f = inverse f := (hInverse f _).mp (hSolve f)
  have hTest (f : H₂) (a : X) :
      (∀ v, ⟪δ a, δ v⟫_ℝ = ⟪f, J v⟫_ℝ) ↔ a = solve f := by
    rw [hSame f]
    exact hInverse f a
  let rep (β : Core) (a : X) := a.val = graph β
  have hApprox (a : X) : ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a) := by
    obtain ⟨β, v, hv, ha, _⟩ := hSmooth a
    exact ⟨β, v, hv, ha⟩
  have hJZ : (J : X → H₂) = Z := funext hJ
  have hNegative (f : H₂) (y : H₁) :
      (∀ (β : Core) (v : X), v.val = graph β → ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔
      (∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) := by
    rw [← hJZ]
    exact equality_on_smooth_tests rep hApprox
      (fun v => ⟪y, δ v⟫_ℝ) (fun v => -⟪f, J v⟫_ℝ)
      (continuous_const.inner δ.continuous) (continuous_const.inner J.continuous).neg
  refine ⟨E₀, C, hE, hC, hGraph, hZero, hFull, hDiff,
    κ, solve, correct, hκ, hCoercive, hDistance, hClosed, ?_,
    hSolveBound.trans hBound, hCorrect,
    hCorrectBound.trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg δ)),
    hSolve, hTest, hWeak, hCharacter, hRange, ?_, ?_, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl, fun _ hb => hInj hb⟩
    · rintro ⟨a, ha, _⟩
      exact ⟨a, ha⟩
  · intro f y hy
    have hmem : y ∈ U := by
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨v, rfl⟩
      exact hy v
    exact hCoulomb f ⟨y, hmem⟩
  · intro f a
    rw [← hJZ]
    exact (equality_on_smooth_tests rep hApprox
      (fun v => ⟪δ a, δ v⟫_ℝ) (fun v => ⟪f, J v⟫_ℝ)
      (continuous_const.inner δ.continuous) (continuous_const.inner J.continuous)).trans
        (hTest f a)
  · intro f y hy
    exact (hNegative f y).trans (hCharacter f y hy)
  · intro f y hy
    exact minimum_of_weak_pairing δ (correct f) y (hRange f)
      (fun v => ((hNegative f y).mp hy v).trans (hWeak f v).symm)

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
        ∃ (κ : ℝ) (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
          0 < κ ∧
          (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
          (∀ a b : X, ‖a - b‖ ≤ (Real.sqrt κ)⁻¹ * ‖δ a - δ b‖) ∧
          IsClosed (Set.range δ) ∧
          (∀ y : H₁, y ∈ Set.range δ ↔ ∃! a : X, δ a = y) ∧
          ‖solve‖ ≤ ‖J‖ / κ ∧
          correct = -(δ.comp solve) ∧ ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
          (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
          (∀ f a, (∀ v, ⟪δ a, δ v⟫_ℝ = ⟪f, J v⟫_ℝ) ↔ a = solve f) ∧
          (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
          (∀ f y, y ∈ Set.range δ →
            ((∀ v, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ↔ y = correct f)) ∧
          (∀ f, correct f ∈ Set.range δ) ∧
          (∀ f (y : H₁), (∀ v, ⟪δ v, y⟫_ℝ = 0) → ⟪correct f, y⟫_ℝ = 0) ∧
          (∀ f (a : X), (∀ (β : Core) (v : X), v.val = graph β →
            ⟪δ a, δ v⟫_ℝ = ⟪f, Z v⟫_ℝ) ↔ a = solve f) ∧
          (∀ f (y : H₁), y ∈ Set.range δ →
            ((∀ (β : Core) (v : X), v.val = graph β →
              ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ y = correct f)) ∧
          ∀ f (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
              ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) →
            ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
            ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f) := the_actual_source_ends_supply_the_same_coercive_scalar_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsSupplyTheSameCoerciveScalarCorrection
