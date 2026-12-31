import KnotHolonomy.ProofExecution20261113.OriginalActualSourceEndsSupplyTheSameCoerciveScalarCorrection
import KnotHolonomy.ProofExecution20261113.OriginalNativeEndCutoffsHaveGlobalTraceEnergy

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

open OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData
open OriginalASDRegularSourcePRO002PartitionBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoIndependentEndEstimatesSupplyTheSameScalarCorrection

universe u

private theorem sine_profile_bounds (t : ℝ) :
    0 ≤ Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) ∧
      Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) ≤ 1 := by
  have hp : 0 ≤ Real.pi / 2 := by positivity
  have ha : 0 ≤ (Real.pi / 2) * Real.smoothTransition (t - 2) :=
    mul_nonneg hp (Real.smoothTransition.nonneg _)
  have hb : (Real.pi / 2) * Real.smoothTransition (t - 2) ≤ Real.pi :=
    (mul_le_of_le_one_right hp (Real.smoothTransition.le_one _)).trans
      (by linarith [Real.pi_pos])
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ha hb, Real.sin_le_one _⟩

private theorem combine_end_constants
    {Y : Type*} (z t a : Fin 3 → Y → ℝ)
    (h : ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ y : Y, gap * z i y ^ 2 ≤ t i y ^ 2 ∧ a i y ^ 2 ≤ L * t i y ^ 2) :
    ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ y : Y,
        gap * z i y ^ 2 ≤ t i y ^ 2 ∧ a i y ^ 2 ≤ L * t i y ^ 2 := by
  obtain ⟨g₁, L₁, hg₁, hL₁, h₁⟩ := h 1 (by decide)
  obtain ⟨g₂, L₂, hg₂, _hL₂, h₂⟩ := h 2 (by decide)
  refine ⟨min g₁ g₂, max L₁ L₂, lt_min hg₁ hg₂,
    hL₁.trans_le (le_max_left _ _), ?_⟩
  intro i hi y
  have casesEnd : i = 1 ∨ i = 2 := by omega
  rcases casesEnd with rfl | rfl
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h₁ y).1,
      (h₁ y).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h₂ y).1,
      (h₂ y).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

private theorem end_profile_on_ambient
    {K : Representative} (disk : ImmersedDisk K)
    (body : Completion.Ambient disk → ℝ)
    (ends : Bool → Completion.Ambient disk → ℝ)
    (hs : ∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2)
    (hp : ∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (ASDGeometry.openEndMap (d := disk) side p) =
        Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2))) :
    let χ : Fin 3 → Completion.Ambient disk → ℝ := ![body, ends false, ends true];
    ∀ i : Fin 3, i ≠ 0 → ∀ q, 0 ≤ χ i q ∧ χ i q ≤ 1 := by
  intro χ
  have he (side : Bool) (q : Completion.Ambient disk) :
      0 ≤ ends side q ∧ ends side q ≤ 1 := by
    by_cases hq : ends side q = 0
    · rw [hq]
      exact ⟨le_rfl, zero_le_one⟩
    have hf : q ∈ actualFarAmbient disk side 2 :=
      hs side (subset_tsupport (ends side) hq)
    obtain ⟨p, _, hz⟩ :=
      (actualFarAmbient_iff_end_coordinates disk side 2 (by norm_num) q).mp hf
    rw [← hz, hp side p]
    exact sine_profile_bounds p.2.val
  intro i hi q
  have hcases : i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) i hi
  rcases hcases with rfl | rfl
  · exact he false q
  · exact he true q

private theorem combine_core_estimates
    {Y D : Type*} (rep : D → Y → Prop)
    (z t a : Fin 3 → Y → ℝ)
    (h : ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ b y, rep b y →
        gap * z i y ^ 2 ≤ t i y ^ 2 ∧ a i y ^ 2 ≤ L * t i y ^ 2) :
    ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ b y, rep b y →
        gap * z i y ^ 2 ≤ t i y ^ 2 ∧ a i y ^ 2 ≤ L * t i y ^ 2 := by
  let T := {y : Y // ∃ b, rep b y}
  have hs (i : Fin 3) (hi : i ≠ 0) :
      ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧ ∀ y : T,
        gap * z i y.val ^ 2 ≤ t i y.val ^ 2 ∧ a i y.val ^ 2 ≤ L * t i y.val ^ 2 := by
    obtain ⟨g, l, hg, hl, hw⟩ := h i hi
    refine ⟨g, l, hg, hl, ?_⟩
    intro y
    obtain ⟨b, hb⟩ := y.property
    exact hw b y.val hb
  obtain ⟨g, l, hg, hl, ht⟩ := combine_end_constants
    (fun i (y : T) => z i y.val) (fun i (y : T) => t i y.val)
    (fun i (y : T) => a i y.val) hs
  exact ⟨g, l, hg, hl, fun i hi b y hy => ht i hi ⟨y, b, hy⟩⟩

theorem two_independent_end_estimates_supply_the_same_scalar_correction :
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
    (∀ i : Fin 3, i ≠ 0 → ∀ a : X, ‖δ (Cut i a)‖ ^ 2 ≤
      2 * ‖δ a‖ ^ 2 + 8192 * c ^ 2 * ‖Z a‖ ^ 2) ∧
    (∀ i : Fin 3, i ≠ 0 → ∀ gap L : ℝ, 0 < gap →
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) →
      ∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2) ∧
    ((∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) →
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
            ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) := by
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
    OriginalActualSourceEndsSupplyTheSameCoerciveScalarCorrection.the_actual_source_ends_supply_the_same_coercive_scalar_correction
      S hS hFrames ht
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    hInj, hKer, hUnique, hSmooth, hGap, hEnergy,
    ?_⟩
  have hχ := end_profile_on_ambient disk body ends hEndSupport
    (fun side p => (hProfile side p).1)
  let χP (i : Fin 3) (q : P) := ![body, ends false, ends true] i q.val
  let dχ (i : Fin 3) (q : P) (j : Fin 4) := mvfderiv (𝓡 4) (χP i) q (e q j)
  have hCut := fun (i : Fin 3) (hi : i ≠ 0) =>
    (OriginalNativeEndCutoffsHaveGlobalTraceEnergy.the_native_end_cutoffs_have_global_trace_energy
      S δ (Cut i) (χP i) (dχ i) c hTrace (hOneRead i) (fun q => hχ i hi q.val) hc.le
      (fun q j => hDBound i j q)).2.2.2
  refine ⟨fun i hi => (hCut i hi).1, ?_, ?_⟩
  · intro i hi gap L hg htest a
    obtain ⟨β, v, hv, _, _, _, hSeq⟩ := hSmooth a
    obtain ⟨_, _, _, _, hz, ha, hd⟩ := hSeq i
    refine (hCut i hi).2.2 gap L hg ?_ htest a β v hv hz ha hd
    intro y
    rw [hNorm y, hJ y]
  · intro hIndependent
    obtain ⟨gap, L, hg, hL, hBoth⟩ := combine_core_estimates
      (fun (β : Core) (y : X) => y.val = graph β)
      (fun i (y : X) => ‖Z (Cut i y)‖)
      (fun i (y : X) => ‖δ (Cut i y)‖)
      (fun i (y : X) => ‖A (Cut i y)‖) hIndependent
    exact hGlobal gap (L * max 2 (8192 * c ^ 2)) hg
      (fun i hi b y hy => (hBoth i hi b y hy).1)
      (fun i hi b y hy => (hCut i hi).2.1 L hL.le y (hBoth i hi b y hy).2)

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
    (∀ i : Fin 3, i ≠ 0 → ∀ a : X, ‖δ (Cut i a)‖ ^ 2 ≤
      2 * ‖δ a‖ ^ 2 + 8192 * c ^ 2 * ‖Z a‖ ^ 2) ∧
    (∀ i : Fin 3, i ≠ 0 → ∀ gap L : ℝ, 0 < gap →
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) →
      ∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2) ∧
    ((∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) →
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
            ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) := two_independent_end_estimates_supply_the_same_scalar_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoIndependentEndEstimatesSupplyTheSameScalarCorrection
