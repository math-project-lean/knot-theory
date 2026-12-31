import KnotHolonomy.ProofExecution20261113.OriginalTwoIndependentEndEstimatesSupplyTheSameScalarCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualEndCutsSupplyTheScalarCoreGapAndJetBounds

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

namespace KnotHolonomy.ProofExecution20261113.OriginalBothNativeEndsGiveTheUnconditionalScalarCorrection

universe u

private theorem energy_bound_of_normal_equation
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : U →L[ℝ] V) (δ : U →L[ℝ] W) (solve : V →L[ℝ] U)
    (correct : V →L[ℝ] W) (κ : ℝ) (hk : 0 < κ)
    (hJ : ‖J‖ ≤ 1) (hδ : ∀ a, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2)
    (hc : correct = -(δ.comp solve))
    (hw : ∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) :
    (∀ f, ‖correct f‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ) ∧
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
    (∀ f g, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) := by
  have hneg (f : V) : correct f = -δ (solve f) := by
    exact congrArg (fun T : V →L[ℝ] W => T f) hc
  have heq (f : V) : ‖correct f‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ := by
    rw [hneg, norm_neg, ← hw f (solve f), real_inner_self_eq_norm_sq]
  have hb (f : V) : ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ := by
    have hj : ‖J (solve f)‖ ≤ ‖solve f‖ :=
      (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans
        (one_mul _).le)
    have hlow : κ * ‖solve f‖ ^ 2 ≤ ‖correct f‖ ^ 2 := by
      rw [hneg, norm_neg]
      exact hδ _
    have hu : ‖correct f‖ ^ 2 ≤ ‖f‖ * ‖solve f‖ :=
      (heq f).le.trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hj (norm_nonneg _)))
    rcases (sq_nonneg ‖correct f‖).eq_or_lt with hz | hp
    · rw [← hz]
      exact div_nonneg (sq_nonneg _) hk.le
    apply (le_div_iff₀ hk).mpr
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = (‖correct f‖ ^ 2) ^ 2 * κ := by ring
      _ ≤ (‖f‖ * ‖solve f‖) ^ 2 * κ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hu 2) hk.le
      _ = ‖f‖ ^ 2 * (κ * ‖solve f‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
  refine ⟨heq, hb, ?_⟩
  intro f g
  rw [← map_sub]
  exact hb _

private theorem pass_to_completed_test
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : V) (y : W) (d : ℕ → W) (z : ℕ → V) (a : W) (b : V)
    (hd : Tendsto d atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 b))
    (ht : ∀ j, ⟪y, d j⟫_ℝ = -⟪f, z j⟫_ℝ) :
    ⟪y, a⟫_ℝ = -⟪f, b⟫_ℝ := by
  have hl : Tendsto (fun j => ⟪y, d j⟫_ℝ) atTop (𝓝 ⟪y, a⟫_ℝ) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) hd
  have hr : Tendsto (fun j => -⟪f, z j⟫_ℝ) atTop (𝓝 (-⟪f, b⟫_ℝ)) :=
    (tendsto_const_nhds.inner (𝕜 := ℝ) hz).neg
  exact tendsto_nhds_unique hl (hr.congr (fun j => (ht j).symm))

theorem both_native_ends_give_the_unconditional_scalar_correction :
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
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) →
    Z a = 0) →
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
    (∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2) ∧
    (∀ (f : H₂) (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
      ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ ∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ∧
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
          (∀ a : X, κ * (‖Z a‖ ^ 2 + ‖A a‖ ^ 2) ≤ ‖δ a‖ ^ 2) ∧
          (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
          (∀ f : H₂, ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ) ∧
          (∀ f : H₂, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
          (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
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
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames ht expand height Q E angle B μB
  obtain ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    hInj, hKer, hUnique, hSmooth, hGap, hEnergy, hCut, hExtend, hGlobal⟩ :=
    OriginalTwoIndependentEndEstimatesSupplyTheSameScalarCorrection.two_independent_end_estimates_supply_the_same_scalar_correction
      S hS hFrames ht
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail,
    hInj, hKer, hUnique, hSmooth, hGap, hEnergy, hCut, hExtend, ?_⟩
  have hEnds :=
    OriginalTheTwoActualEndCutsSupplyTheScalarCoreGapAndJetBounds.the_two_actual_end_cuts_supply_the_scalar_core_gap_and_jet_bounds
      S hFrames hS δ hTrace body ends Cut hEndSupport
      (fun side p => (hProfile side p).1) hCore hVanish
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨gap, L, hg, hL, ht⟩ := hEnds i hi
    exact ⟨gap, L, hg, hL, hExtend i hi gap L hg ht⟩
  · intro f y
    constructor
    · intro ht a
      obtain ⟨β, v, hv, _, hd, hj, _⟩ := hSmooth a
      apply pass_to_completed_test f y _ _ _ _ hd hj
      intro j
      rw [hJ (v j)]
      exact ht (β j) (v j) (hv j)
    · intro ht _ v _
      exact (ht v).trans (congrArg (fun z : H₂ => -⟪f, z⟫_ℝ) (hJ v))
  obtain ⟨E₀, C, hE₀, hC, hGraph, hRestrict, hFull, hDiff,
    κ, solve, correct, hk, hCoercive, hInverse, hClosed, hRange, hSolve,
    hCorrect, hBound, hNormal, hRest⟩ := hGlobal hEnds
  obtain ⟨hEnergyEq, hPoint, hStable⟩ :=
    energy_bound_of_normal_equation J δ solve correct κ hk hJbound hCoercive hCorrect hNormal
  have hJet (a : X) : κ * (‖Z a‖ ^ 2 + ‖A a‖ ^ 2) ≤ ‖δ a‖ ^ 2 := by
    have hza : ‖a‖ ^ 2 = ‖Z a‖ ^ 2 + ‖A a‖ ^ 2 :=
      (hNorm a).trans (congrArg (fun z : H₂ => ‖z‖ ^ 2 + ‖A a‖ ^ 2) (hJ a))
    exact (congrArg (fun t : ℝ => κ * t) hza.symm).le.trans (hCoercive a)
  refine ⟨E₀, C, hE₀, hC, hGraph, hRestrict, hFull, hDiff,
    κ, solve, correct, hk, hCoercive, hInverse, hJet, ?_, ?_, hPoint, hStable,
    hClosed, hRange, hSolve, hCorrect, hBound, hNormal, hRest⟩
  · intro a
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg ‖Z a‖))
      hk.le).trans (hJet a)
  · intro f
    exact (hEnergyEq f).trans (congrArg (fun z : H₂ => ⟪f, z⟫_ℝ) (hJ (solve f)))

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
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) →
    Z a = 0) →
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
    (∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ a : X, gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2) ∧
    (∀ (f : H₂) (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
      ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ ∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ∧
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
          (∀ a : X, κ * (‖Z a‖ ^ 2 + ‖A a‖ ^ 2) ≤ ‖δ a‖ ^ 2) ∧
          (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
          (∀ f : H₂, ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ) ∧
          (∀ f : H₂, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
          (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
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
            ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f) := both_native_ends_give_the_unconditional_scalar_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothNativeEndsGiveTheUnconditionalScalarCorrection
