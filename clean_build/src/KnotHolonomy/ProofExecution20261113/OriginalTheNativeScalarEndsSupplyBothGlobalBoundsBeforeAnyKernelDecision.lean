import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.OriginalNativeEndCutoffsHaveGlobalTraceEnergy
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeScalarEndsSupplyBothGlobalBoundsBeforeAnyKernelDecision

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
  exact tendsto_nhds_unique hl (hr.congr fun j => (ht j).symm)

private theorem bounds_on_both_sides (P : Fin 3 → Prop)
    (h₁ : P 1) (h₂ : P 2) : ∀ i : Fin 3, i ≠ 0 → P i := by
  intro i hi
  have hc : i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl
  · exact h₁
  · exact h₂

private theorem close_core_estimates
    {X : Type*} {Core : Type*} {H₂ : Type*} {H₃ : Type*} {H₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (Rep : Core → X → Prop) (Weighted : Fin 3 → Core → Core → Prop)
    (A : X → H₃) (Z : X → H₂) (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁)
    (Cut : Fin 3 → X →L[ℝ] X) (c : ℝ)
    (hA : Continuous A) (hZ : Continuous Z)
    (hJ : ∀ a, J a = Z a)
    (hNorm : ∀ a : X, ‖a‖ ^ 2 = ‖J a‖ ^ 2 + ‖A a‖ ^ 2)
    (hDense : ∀ a : X, ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, Rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a))
    (hCore : ∀ i β a, Rep β a → ∃ b, Weighted i β b ∧ Rep b (Cut i a))
    (hIndependent : ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ (β : Core) (a : X), Rep β a →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2)
    (hCut : ∀ i : Fin 3, i ≠ 0 →
      (∀ x : X, ‖δ (Cut i x)‖ ^ 2 ≤
        2 * ‖δ x‖ ^ 2 + 8192 * c ^ 2 * ‖Z x‖ ^ 2) ∧
      (∀ (L : ℝ), 0 ≤ L → ∀ x : X,
        ‖A (Cut i x)‖ ^ 2 ≤ L * ‖δ (Cut i x)‖ ^ 2 →
        ‖A (Cut i x)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) ∧
      ∀ (gap L : ℝ), 0 < gap →
        (∀ x : X, ‖x‖ ^ 2 = ‖Z x‖ ^ 2 + ‖A x‖ ^ 2) →
        (∀ (β : Core) (a : X), Rep β a →
          gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
          ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) →
        ∀ a : X, ∀ (β : ℕ → Core) (v : ℕ → X), (∀ j, Rep (β j) (v j)) →
          Tendsto (fun j => Z (Cut i (v j))) atTop (𝓝 (Z (Cut i a))) →
          Tendsto (fun j => A (Cut i (v j))) atTop (𝓝 (A (Cut i a))) →
          Tendsto (fun j => δ (Cut i (v j))) atTop (𝓝 (δ (Cut i a))) →
          gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
          ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
          ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2) :
    (∀ (f : H₂) (y : H₁), (∀ (β : Core) (v : X), Rep β v →
      ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ ∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ∧
      (∀ a : X, ∃ (β : ℕ → Core) (v : ℕ → X),
        (∀ j, Rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a) ∧
        Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
        Tendsto (fun j => J (v j)) atTop (𝓝 (J a)) ∧
        ∀ i : Fin 3, ∃ b : ℕ → Core,
          (∀ j, Rep (b j) (Cut i (v j))) ∧
          (∀ j, Weighted i (β j) (b j)) ∧
          Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) ∧
          Tendsto (fun j => Z (Cut i (v j))) atTop (𝓝 (Z (Cut i a))) ∧
          Tendsto (fun j => A (Cut i (v j))) atTop (𝓝 (A (Cut i a))) ∧
          Tendsto (fun j => δ (Cut i (v j))) atTop (𝓝 (δ (Cut i a)))) ∧
    ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ a : X,
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖δ (Cut i a)‖ ^ 2 ≤ 2 * ‖δ a‖ ^ 2 + 8192 * c ^ 2 * ‖Z a‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2) := by
  classical
  have hSmooth (a : X) : ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, Rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a) ∧
      Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
      Tendsto (fun j => J (v j)) atTop (𝓝 (J a)) ∧
      ∀ i : Fin 3, ∃ b : ℕ → Core,
        (∀ j, Rep (b j) (Cut i (v j))) ∧
        (∀ j, Weighted i (β j) (b j)) ∧
        Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) ∧
        Tendsto (fun j => Z (Cut i (v j))) atTop (𝓝 (Z (Cut i a))) ∧
        Tendsto (fun j => A (Cut i (v j))) atTop (𝓝 (A (Cut i a))) ∧
        Tendsto (fun j => δ (Cut i (v j))) atTop (𝓝 (δ (Cut i a))) := by
    obtain ⟨β, v, hv, ha⟩ := hDense a
    refine ⟨β, v, hv, ha, (δ.continuous.tendsto a).comp ha,
      (J.continuous.tendsto a).comp ha, ?_⟩
    intro i
    choose b hb hbval using fun j => hCore i (β j) (v j) (hv j)
    have hCut : Tendsto (fun j => Cut i (v j)) atTop (𝓝 (Cut i a)) :=
      ((Cut i).continuous.tendsto a).comp ha
    exact ⟨b, hbval, hb, hCut, (hZ.tendsto _).comp hCut,
      (hA.tendsto _).comp hCut, (δ.continuous.tendsto _).comp hCut⟩
  have hZnorm (a : X) : ‖a‖ ^ 2 = ‖Z a‖ ^ 2 + ‖A a‖ ^ 2 := by
    rw [hNorm a, hJ a]
  have hExtend (i : Fin 3) (hi : i ≠ 0) (gap L : ℝ) (hg : 0 < gap)
      (htest : ∀ (β : Core) (a : X), Rep β a →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2) (a : X) :
      gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
      ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
      ‖Cut i a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut i a)‖ ^ 2 := by
    obtain ⟨β, v, hv, _, _, _, hSeq⟩ := hSmooth a
    obtain ⟨_, _, _, _, hz, ha, hd⟩ := hSeq i
    exact (hCut i hi).2.2 gap L hg hZnorm htest a β v hv hz ha hd
  have hEach (i : Fin 3) (hi : i ≠ 0) :
      ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧ ∀ a : X,
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 := by
    obtain ⟨gap, L, hg, hL, htest⟩ := hIndependent i hi
    refine ⟨gap, L, hg, hL, ?_⟩
    intro a
    obtain ⟨hz, ha, _⟩ := hExtend i hi gap L hg htest a
    exact ⟨hz, ha⟩
  obtain ⟨gap, L, hg, hL, hBoth⟩ := combine_end_constants
    (fun i (a : X) => ‖Z (Cut i a)‖)
    (fun i (a : X) => ‖δ (Cut i a)‖)
    (fun i (a : X) => ‖A (Cut i a)‖) hEach
  let C₁ := L * max 2 (8192 * c ^ 2)
  have hTransfer (i : Fin 3) (hi : i ≠ 0) (a : X) :
      ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2) :=
    (hCut i hi).2.1 L hL.le a (hBoth i hi a).2
  refine ⟨?_, hSmooth, gap, L, hg, hL, ?_⟩
  · intro f y
    constructor
    · intro hTest a
      obtain ⟨β, v, hv, _, hd, hj, _⟩ := hSmooth a
      apply pass_to_completed_test f y _ _ _ _ hd hj
      intro j
      rw [hJ (v j)]
      exact hTest (β j) (v j) (hv j)
    · intro hTest _ v _
      rw [← hJ v]
      exact hTest v
  · intro i hi a
    exact ⟨(hBoth i hi a).1, (hBoth i hi a).2, (hCut i hi).1 a,
      hTransfer i hi a⟩

theorem the_native_scalar_ends_supply_both_global_bounds_before_any_kernel_decision :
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
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (R : X →L[ℝ] Lp V₂ 2 μB) (E₀ C : ℝ),
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    0 < E₀ ∧ 0 < C ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (‖δ a‖ ^ 2 + ‖J a‖ ^ 2)) ∧
    (∀ a : X, ‖J a‖ ^ 2 ≤ C * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
    (∀ (f : H₂) (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
      ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ ∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
    (∀ a b : X, ‖a - b‖ ≤ Real.sqrt (E₀ * (1 + C)) *
      (‖δ a - δ b‖ + ‖R a - R b‖)) ∧
    (∀ a b : X, δ a = δ b → R a = R b → a = b) ∧
    (∀ (v : ℕ → X) (a : X),
      Tendsto v atTop (𝓝 a) ↔
        Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
        Tendsto (fun j => R (v j)) atTop (𝓝 (R a))) ∧
    ∃ (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
        (Cut : Fin 3 → X →L[ℝ] X) (gap L : ℝ),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (q : P) => χ i q.val;
      0 < c ∧ 0 < gap ∧ 0 < L ∧
      tsupport body ⊆ Q ∧
      (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
      (∀ side (p : UnitS3 × Completion.PositiveTime),
        ends side (ASDGeometry.openEndMap (d := disk) side p) =
          Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2))) ∧
      (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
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
      ∀ i : Fin 3, i ≠ 0 → ∀ a : X,
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖δ (Cut i a)‖ ^ 2 ≤ 2 * ‖δ a‖ ^ 2 + 8192 * c ^ 2 * ‖Z a‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames height Q B μB
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2)
  obtain ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hRbound, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    _, hDBound, _, hTrace, hZeroRead, hOneRead, hCore, hVanish, _,
    _, _, _, _, _, _, _, _, _, _, hGlobal⟩ :=
    OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds.the_native_graph_combines_compact_body_energy_with_both_end_bounds
      S hS hFrames
  let Rep := fun (β : Core) (v : X) => v.val = graph β
  have hIndependent : ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ (β : Core) (a : X), Rep β a →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 :=
    OriginalTheTwoActualEndCutsSupplyTheScalarCoreGapAndJetBounds.the_two_actual_end_cuts_supply_the_scalar_core_gap_and_jet_bounds
      S hFrames hS δ hTrace body ends Cut hEndSupport
      (fun side p => (hProfile side p).1) hCore hVanish
  obtain ⟨_, _, _, hDense⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences
      S
  let unpack := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let firstJet : X →L[ℝ] H₃ :=
    (ContinuousLinearMap.snd ℝ H₂ H₃).comp (unpack.toContinuousLinearMap.comp X.subtypeL)
  have hA : Continuous A := firstJet.continuous

  have hZ : Continuous Z :=
    ((ContinuousLinearMap.fst ℝ H₂ H₃).comp
      (unpack.toContinuousLinearMap.comp X.subtypeL)).continuous
  have hApprox (a : X) : ∃ (β : ℕ → Core) (v : ℕ → X),
      (∀ j, Rep (β j) (v j)) ∧ Tendsto v atTop (𝓝 a) := by
    obtain ⟨β, v, hv, ha, _⟩ := hDense a
    exact ⟨β, v, hv, ha⟩
  let χ : Fin 3 → M → ℝ := ![body, ends false, ends true]
  let χP := fun (i : Fin 3) (q : P) => χ i q.val
  let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j)
  have hEnds (side : Bool) (q : M) : 0 ≤ ends side q ∧ ends side q ≤ 1 := by
    by_cases hq : ends side q = 0
    · rw [hq]
      exact ⟨le_rfl, zero_le_one⟩
    have hFar : q ∈ actualFarAmbient disk side 2 :=
      hEndSupport side (subset_tsupport (ends side) hq)
    obtain ⟨p, _, hp⟩ :=
      (actualFarAmbient_iff_end_coordinates disk side 2 (by norm_num) q).mp hFar
    have heq : ends side q = Real.sin (angle p.2.val) :=
      (congrArg (ends side) hp.symm).trans (hProfile side p).1
    rw [heq]
    exact sine_profile_bounds p.2.val
  have hχ : ∀ i : Fin 3, i ≠ 0 → ∀ q : P, 0 ≤ χP i q ∧ χP i q ≤ 1 :=
    bounds_on_both_sides (fun i => ∀ q : P, 0 ≤ χP i q ∧ χP i q ≤ 1)
      (fun q => hEnds false q.val) (fun q => hEnds true q.val)
  let Weighted := fun (i : Fin 3) (β b : Core) => ∀ q : P, b.val q = χP i q • β.val q
  obtain ⟨hComplete, hSmooth, gap, L, hg, hL, hBoth⟩ :=
    close_core_estimates (X := X) (Core := Core) (H₂ := H₂) (H₃ := H₃) (H₁ := H₁)
      Rep Weighted A Z J δ Cut c hA hZ hJ hNorm hApprox hCore hIndependent
      (fun i hi =>
        (OriginalNativeEndCutoffsHaveGlobalTraceEnergy.the_native_end_cutoffs_have_global_trace_energy
          S δ (Cut i) (χP i) (dχ i) c hTrace (hOneRead i) (hχ i hi) hc.le
          (fun q j => hDBound i j q)).2.2.2)
  let C₁ := L * max 2 (8192 * c ^ 2)
  have hGap (i : Fin 3) (a : X) (hi : i ≠ 0) :
      gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 :=
    (hBoth i hi a).1
  have hTransfer (i : Fin 3) (a : X) (hi : i ≠ 0) :
      ‖A (Cut i a)‖ ^ 2 ≤ C₁ * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2) :=
    (hBoth i hi a).2.2.2
  obtain ⟨E₀, C, hE, hC, hGraph, hRestrict, hFull, hDiff, _, hSeparate⟩ :=
    hGlobal gap C₁ hg hGap hTransfer
  exact ⟨J, δ, R, E₀, C, hJ, hJbound, hTrace, hE, hC, hCompactR,
    hGraph, hRestrict, hComplete, hNorm, hCompact, hInside, hRbound, hRead, hMass,
    hFull, hDiff, hSeparate, convergence_from_two_reads δ R (Real.sqrt (E₀ * (1 + C))) hDiff,
    body, ends, c, Cut, gap, L, hc, hg, hL, hBodySupport, hEndSupport,
    fun side p => (hProfile side p).1, hZeroRead, hSmooth, hBoth⟩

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
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (R : X →L[ℝ] Lp V₂ 2 μB) (E₀ C : ℝ),
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    0 < E₀ ∧ 0 < C ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (‖δ a‖ ^ 2 + ‖J a‖ ^ 2)) ∧
    (∀ a : X, ‖J a‖ ^ 2 ≤ C * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
    (∀ (f : H₂) (y : H₁), (∀ (β : Core) (v : X), v.val = graph β →
      ⟪y, δ v⟫_ℝ = -⟪f, Z v⟫_ℝ) ↔ ∀ v : X, ⟪y, δ v⟫_ℝ = -⟪f, J v⟫_ℝ) ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    (∀ a : X, ‖a‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ a‖ ^ 2 + ‖R a‖ ^ 2)) ∧
    (∀ a b : X, ‖a - b‖ ≤ Real.sqrt (E₀ * (1 + C)) *
      (‖δ a - δ b‖ + ‖R a - R b‖)) ∧
    (∀ a b : X, δ a = δ b → R a = R b → a = b) ∧
    (∀ (v : ℕ → X) (a : X),
      Tendsto v atTop (𝓝 a) ↔
        Tendsto (fun j => δ (v j)) atTop (𝓝 (δ a)) ∧
        Tendsto (fun j => R (v j)) atTop (𝓝 (R a))) ∧
    ∃ (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
        (Cut : Fin 3 → X →L[ℝ] X) (gap L : ℝ),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (q : P) => χ i q.val;
      0 < c ∧ 0 < gap ∧ 0 < L ∧
      tsupport body ⊆ Q ∧
      (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
      (∀ side (p : UnitS3 × Completion.PositiveTime),
        ends side (ASDGeometry.openEndMap (d := disk) side p) =
          Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2))) ∧
      (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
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
      ∀ i : Fin 3, i ≠ 0 → ∀ a : X,
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 ∧
        ‖δ (Cut i a)‖ ^ 2 ≤ 2 * ‖δ a‖ ^ 2 + 8192 * c ^ 2 * ‖Z a‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ a‖ ^ 2 + ‖Z a‖ ^ 2) := the_native_scalar_ends_supply_both_global_bounds_before_any_kernel_decision.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeScalarEndsSupplyBothGlobalBoundsBeforeAnyKernelDecision
