import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

universe u

def ExpectedWholeB2323 : Prop :=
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
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  ∃ δ : X →L[ℝ] H₁,
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
    (∀ x : X,
      (∫ q : P, ‖Z x q‖ ^ 2 ∂μ) = ‖Z x‖ ^ 2 ∧
      (∫ q : P, ‖A x q‖ ^ 2 ∂μ) = ‖A x‖ ^ 2 ∧
      (∫ q : P, ‖δ x q‖ ^ 2 ∂μ) = ‖δ x‖ ^ 2) ∧
    ∀ (Q : Set M) (χ : P → ℝ) (dχ : P → Fin 4 → ℝ) (c : ℝ)
        (Cut : X →L[ℝ] X),
      IsCompact Q →
      (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
      0 ≤ c → (∀ q : P, ∀ j : Fin 4, |dχ q j| ≤ c) →
      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q • Z x q) →
      (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
        -(∑ j : Fin 4, A (Cut x) q (j,j,i)) =
          χ q * (-(∑ j : Fin 4, A x q (j,j,i))) -
            ∑ j : Fin 4, dχ q j * expand (Z x q) j i) →
      (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0 ∧ A (Cut x) q = 0) →
      ∀ x : X,
        ‖Z (Cut x)‖ ^ 2 ≤ ∫ q in {q : P | q.val ∈ Q}, ‖Z x q‖ ^ 2 ∂μ ∧
        ‖δ (Cut x)‖ ^ 2 ≤ 2 * (∫ q in {q : P | q.val ∈ Q}, ‖δ x q‖ ^ 2 ∂μ) +
          8192 * c ^ 2 * (∫ q in {q : P | q.val ∈ Q}, ‖Z x q‖ ^ 2 ∂μ)


open private finiteCodifferential from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential

private theorem integral_norm_sq_eq_lp_norm_sq
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} (f : Lp E 2 μ) :
    (∫ q : P, ‖f q‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    (∫ q : P, ‖f q‖ ^ 2 ∂μ) = ∫ q : P, inner ℝ (f q) (f q) ∂μ := by
      simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private theorem lp_norm_sq_integrable
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    {μ : Measure P} (f : Lp E 2 μ) :
    Integrable (fun q : P => ‖f q‖ ^ 2) μ :=
  (Lp.memLp f).integrable_norm_pow (by norm_num)

private theorem signed_pair_expansion_abs_le
    (v : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :
    |∑ k : Fin 6,
      ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
       (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k| ≤
      6 * ‖v‖ := by
  let s (k : Fin 6) : ℝ :=
    (if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then 1 else 0) -
    (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0)
  change |∑ k : Fin 6, s k * v k| ≤ _
  calc
    _ ≤ ∑ k : Fin 6, |s k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 6, ‖v‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hs : |s k| ≤ 1 := by
        dsimp only [s]
        split_ifs <;> norm_num
      have hv : |v k| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hs hv (abs_nonneg _) zero_le_one
    _ = _ := by simp

private theorem finite_trace_difference_sq_le
    (v w : EuclideanSpace ℝ (Fin 4)) (χ b : ℝ) (err : Fin 4 → ℝ)
    (hχ : 0 ≤ χ ∧ χ ≤ 1) (hb : 0 ≤ b) (hErr : ∀ i, |err i| ≤ b)
    (hRow : ∀ i, w i = χ * v i - err i) :
    ‖w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 8 * b ^ 2 := by
  have hsχ : χ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hχ.1 zero_le_one).mpr hχ.2
  have hEach (i : Fin 4) : (w i) ^ 2 ≤ 2 * (v i) ^ 2 + 2 * b ^ 2 := by
    have hv : (χ * v i) ^ 2 ≤ (v i) ^ 2 := by
      rw [mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsχ (sq_nonneg (v i))
    have he : (err i) ^ 2 ≤ b ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hb).mpr (hErr i)
    rw [hRow i]
    nlinarith only [hv, he, sq_nonneg (χ * v i + err i)]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  calc
    (∑ i : Fin 4, (w i) ^ 2) ≤ ∑ i : Fin 4, (2 * (v i) ^ 2 + 2 * b ^ 2) :=
      Finset.sum_le_sum fun i _ => hEach i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- The original closed native graph trace has the literal coordinate formula and
the localized physical cutoff energy bounds. -/
theorem the_same_original_scalar_native_graph_cutoff_energy_uses_its_actual_trace :
    ExpectedWholeB2323.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
  let W := WithLp 2 (H₂ × H₃)
  let Snd : W →L[ℝ] H₃ :=
    (ContinuousLinearMap.snd ℝ H₂ H₃).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap
  let C : V₃ →L[ℝ] V₁ := finiteCodifferential
  let δ : X →L[ℝ] H₁ := (C.compLpL 2 μ).comp (Snd.comp X.subtypeL)
  have hTrace (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4,
      δ x q i = -(∑ j : Fin 4, A x q (j,j,i)) := by
    have hDelta : (fun q : P => δ x q) =ᵐ[μ] fun q => C (A x q) :=
      C.coeFn_compLpL (A x)
    filter_upwards [hDelta] with q hq
    intro i
    exact congrArg (fun v : V₁ => v i) hq
  have hExpand (v : V₂) (i j : Fin 4) : |expand v i j| ≤ 6 * ‖v‖ :=
    signed_pair_expansion_abs_le v i j
  refine ⟨δ, hTrace, fun x => ⟨integral_norm_sq_eq_lp_norm_sq (Z x),
    integral_norm_sq_eq_lp_norm_sq (A x), integral_norm_sq_eq_lp_norm_sq (δ x)⟩, ?_⟩
  intro Q χ dχ c Cut hQ hχ hc hBound hValue hProduct hSupport x
  let region : Set P := {q | q.val ∈ Q}
  have hRegionClosed : IsClosed region := by
    change IsClosed ((fun q : P => q.val) ⁻¹' Q)
    exact hQ.isClosed.preimage continuous_subtype_val
  have hRegion : MeasurableSet region := hRegionClosed.measurableSet
  have hValueZero : ∀ᵐ q ∂μ, q ∉ region → ‖Z (Cut x) q‖ ^ 2 = 0 := by
    filter_upwards [hSupport x] with q hq hOutside
    rw [(hq hOutside).1, norm_zero, zero_pow (by norm_num)]
  have hDeltaZero : ∀ᵐ q ∂μ, q ∉ region → ‖δ (Cut x) q‖ ^ 2 = 0 := by
    filter_upwards [hSupport x, hTrace (Cut x)] with q hq htr hOutside
    have hZero : δ (Cut x) q = 0 := by
      apply PiLp.ext
      intro i
      rw [htr i, (hq hOutside).2]
      simp
    rw [hZero, norm_zero, zero_pow (by norm_num)]
  have hValueLe : ∀ᵐ q ∂μ, ‖Z (Cut x) q‖ ^ 2 ≤ ‖Z x q‖ ^ 2 := by
    filter_upwards [hValue x] with q hq
    rw [show Z (Cut x) q = χ q • Z x q from hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ q).1]
    apply (sq_le_sq₀ (mul_nonneg (hχ q).1 (norm_nonneg _)) (norm_nonneg _)).mpr
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ q).2
  have hDeltaLe : ∀ᵐ q ∂μ, ‖δ (Cut x) q‖ ^ 2 ≤
      2 * ‖δ x q‖ ^ 2 + 8192 * c ^ 2 * ‖Z x q‖ ^ 2 := by
    filter_upwards [hProduct x, hTrace x, hTrace (Cut x)] with q hprod htr hcut
    let err (i : Fin 4) := ∑ j : Fin 4, dχ q j * expand (Z x q) j i
    have hErr (i : Fin 4) : |err i| ≤ 24 * c * ‖Z x q‖ := by
      calc
        _ ≤ ∑ j : Fin 4, |dχ q j * expand (Z x q) j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 4, c * (6 * ‖Z x q‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hBound q j) (hExpand (Z x q) j i) (abs_nonneg _) hc
        _ = _ := by simp [nsmul_eq_mul]; ring
    have hRow (i : Fin 4) : δ (Cut x) q i = χ q * δ x q i - err i := by
      rw [hcut i, htr i]
      exact hprod i
    calc
      _ ≤ 2 * ‖δ x q‖ ^ 2 + 8 * (24 * c * ‖Z x q‖) ^ 2 :=
        finite_trace_difference_sq_le (δ x q) (δ (Cut x) q) _ _ err (hχ q) (by positivity) hErr hRow
      _ = 2 * ‖δ x q‖ ^ 2 + 4608 * c ^ 2 * ‖Z x q‖ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  have hZInt : Integrable (fun q : P => ‖Z x q‖ ^ 2) (μ.restrict region) :=
    (lp_norm_sq_integrable (Z x)).restrict
  have hδInt : Integrable (fun q : P => ‖δ x q‖ ^ 2) (μ.restrict region) :=
    (lp_norm_sq_integrable (δ x)).restrict
  constructor
  · calc
      ‖Z (Cut x)‖ ^ 2 = ∫ q : P, ‖Z (Cut x) q‖ ^ 2 ∂μ :=
        (integral_norm_sq_eq_lp_norm_sq (Z (Cut x))).symm
      _ = ∫ q in region, ‖Z (Cut x) q‖ ^ 2 ∂μ :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero hValueZero).symm
      _ ≤ _ := integral_mono_ae (lp_norm_sq_integrable (Z (Cut x))).restrict hZInt
        ((ae_restrict_iff' hRegion).2 (hValueLe.mono fun _ hq _ => hq))
  · have hδPart := hδInt.const_mul 2
    have hZPart := hZInt.const_mul (8192 * c ^ 2)
    calc
      ‖δ (Cut x)‖ ^ 2 = ∫ q : P, ‖δ (Cut x) q‖ ^ 2 ∂μ :=
        (integral_norm_sq_eq_lp_norm_sq (δ (Cut x))).symm
      _ = ∫ q in region, ‖δ (Cut x) q‖ ^ 2 ∂μ :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero hDeltaZero).symm
      _ ≤ ∫ q in region, (2 * ‖δ x q‖ ^ 2 + 8192 * c ^ 2 * ‖Z x q‖ ^ 2) ∂μ :=
        integral_mono_ae (lp_norm_sq_integrable (δ (Cut x))).restrict (hδPart.add hZPart)
          ((ae_restrict_iff' hRegion).2 (hDeltaLe.mono fun _ hq _ => hq))
      _ = _ := by rw [integral_add hδPart hZPart, integral_const_mul, integral_const_mul]

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace
