import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeEndCutoffsHaveGlobalTraceEnergy

universe u

open private finite_trace_difference_sq_le signed_pair_expansion_abs_le
    lp_norm_sq_integrable integral_norm_sq_eq_lp_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

private theorem trace_of_product
    (U W : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    (v w : EuclideanSpace ℝ (Fin 4))
    (χ : ℝ) (dχ : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
    (hv : ∀ i : Fin 4, v i = -(∑ j : Fin 4, U (j,j,i)))
    (hw : ∀ i : Fin 4, w i = -(∑ j : Fin 4, W (j,j,i)))
    (hProduct : ∀ a : Fin 4 × Fin 4 × Fin 4,
      W a = χ * U a + dχ a.1 * B a.2.1 a.2.2) :
    ∀ i : Fin 4, w i = χ * v i - ∑ j : Fin 4, dχ j * B j i := by
  intro i
  have hsum :
      (∑ j : Fin 4, W (j,j,i)) =
        ∑ j : Fin 4, (χ * U (j,j,i) + dχ j * B j i) :=
    Finset.sum_congr rfl fun j _ => hProduct (j,j,i)
  rw [hw i, hv i, hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem bound_trace_error
    (z : EuclideanSpace ℝ (Fin 6)) (dχ : Fin 4 → ℝ)
    (B : Fin 4 → Fin 4 → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hBound : ∀ j, |dχ j| ≤ c)
    (hExpand : ∀ i j, |B i j| ≤ 6 * ‖z‖) (i : Fin 4) :
    |∑ j : Fin 4, dχ j * B j i| ≤ 24 * c * ‖z‖ := by
  calc
    _ ≤ ∑ j : Fin 4, |dχ j * B j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, c * (6 * ‖z‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hBound j) (hExpand j i) (abs_nonneg _) hc
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem estimate_trace
    (z : EuclideanSpace ℝ (Fin 6))
    (v w : EuclideanSpace ℝ (Fin 4)) (χ c : ℝ)
    (err : Fin 4 → ℝ)
    (hχ : 0 ≤ χ ∧ χ ≤ 1) (hc : 0 ≤ c)
    (hErr : ∀ i, |err i| ≤ 24 * c * ‖z‖)
    (hRow : ∀ i, w i = χ * v i - err i) :
    ‖w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 8192 * c ^ 2 * ‖z‖ ^ 2 := by
  calc
    _ ≤ 2 * ‖v‖ ^ 2 + 8 * (24 * c * ‖z‖) ^ 2 :=
      finite_trace_difference_sq_le v w χ _ err hχ (by positivity) hErr hRow
    _ = 2 * ‖v‖ ^ 2 + 4608 * c ^ 2 * ‖z‖ ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      norm_num

private theorem integrate_trace
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (z : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (v w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (c : ℝ)
    (h : ∀ᵐ q ∂μ, ‖w q‖ ^ 2 ≤ 2 * ‖v q‖ ^ 2 + 8192 * c ^ 2 * ‖z q‖ ^ 2) :
    ‖w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 8192 * c ^ 2 * ‖z‖ ^ 2 := by
  have hδPart := (lp_norm_sq_integrable v).const_mul 2
  have hZPart := (lp_norm_sq_integrable z).const_mul (8192 * c ^ 2)
  calc
    ‖w‖ ^ 2 = ∫ q : P, ‖w q‖ ^ 2 ∂μ := (integral_norm_sq_eq_lp_norm_sq w).symm
    _ ≤ ∫ q : P, (2 * ‖v q‖ ^ 2 + 8192 * c ^ 2 * ‖z q‖ ^ 2) ∂μ :=
      integral_mono_ae (lp_norm_sq_integrable w) (hδPart.add hZPart) h
    _ = _ := by
      rw [integral_add hδPart hZPart, integral_const_mul, integral_const_mul,
        integral_norm_sq_eq_lp_norm_sq v, integral_norm_sq_eq_lp_norm_sq z]

private theorem transfer_energy
    (c L t u v w : ℝ) (hL : 0 ≤ L)
    (ht : t ^ 2 ≤ 2 * u ^ 2 + 8192 * c ^ 2 * v ^ 2)
    (hw : w ^ 2 ≤ L * t ^ 2) :
    w ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (u ^ 2 + v ^ 2) := by
  let K := max 2 (8192 * c ^ 2)
  have hu : 2 * u ^ 2 ≤ K * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hv : 8192 * c ^ 2 * v ^ 2 ≤ K * v ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  calc
    _ ≤ L * t ^ 2 := hw
    _ ≤ L * (K * u ^ 2 + K * v ^ 2) :=
      mul_le_mul_of_nonneg_left (ht.trans (add_le_add hu hv)) hL
    _ = _ := by rw [← mul_add, ← mul_assoc]

private theorem graph_norm_estimate
    (gap L z a d : ℝ) (hg : 0 < gap)
    (hz : gap * z ^ 2 ≤ d ^ 2) (ha : a ^ 2 ≤ L * d ^ 2) :
    z ^ 2 + a ^ 2 ≤ (gap⁻¹ + L) * d ^ 2 := by
  have h : z ^ 2 ≤ gap⁻¹ * d ^ 2 := by
    calc
      z ^ 2 = gap⁻¹ * (gap * z ^ 2) := (inv_mul_cancel_left₀ hg.ne' _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hg.le)
  rw [add_mul]
  exact add_le_add h ha

private theorem pass_cut_estimates_to_limit
    {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    (u : ℕ → U) (v : ℕ → V) (w : ℕ → W)
    (u₀ : U) (v₀ : V) (w₀ : W) (gap L : ℝ)
    (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀))
    (hw : Tendsto w atTop (𝓝 w₀))
    (h : ∀ j, gap * ‖u j‖ ^ 2 ≤ ‖w j‖ ^ 2 ∧
      ‖v j‖ ^ 2 ≤ L * ‖w j‖ ^ 2) :
    gap * ‖u₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 ∧ ‖v₀‖ ^ 2 ≤ L * ‖w₀‖ ^ 2 := by
  have hU : Tendsto (fun j => ‖u j‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := hu.norm.pow 2
  have hV : Tendsto (fun j => ‖v j‖ ^ 2) atTop (𝓝 (‖v₀‖ ^ 2)) := hv.norm.pow 2
  have hW : Tendsto (fun j => ‖w j‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) := hw.norm.pow 2
  have hGap : Tendsto (fun j => gap * ‖u j‖ ^ 2) atTop (𝓝 (gap * ‖u₀‖ ^ 2)) :=
    hU.const_mul gap
  have hEnergy : Tendsto (fun j => L * ‖w j‖ ^ 2) atTop (𝓝 (L * ‖w₀‖ ^ 2)) :=
    hW.const_mul L
  constructor
  · exact le_of_tendsto_of_tendsto hGap hW
      (Eventually.of_forall fun j => (h j).1)
  · exact le_of_tendsto_of_tendsto hV hEnergy
      (Eventually.of_forall fun j => (h j).2)

theorem the_native_end_cutoffs_have_global_trace_energy :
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
  ∀ (δ : X →L[ℝ] H₁) (Cut : X →L[ℝ] X)
      (χ : P → ℝ) (dχ : P → Fin 4 → ℝ) (c : ℝ),
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) →
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut x) q a = χ q * A x q a +
        dχ q a.1 * expand (Z x q) a.2.1 a.2.2) →
    (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
    0 ≤ c → (∀ q : P, ∀ j : Fin 4, |dχ q j| ≤ c) →
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
      δ (Cut x) q i = χ q * δ x q i -
        ∑ j : Fin 4, dχ q j * expand (Z x q) j i) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
      |χ q * δ x q i - δ (Cut x) q i| ≤ 24 * c * ‖Z x q‖) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ‖δ (Cut x) q‖ ^ 2 ≤
      2 * ‖δ x q‖ ^ 2 + 8192 * c ^ 2 * ‖Z x q‖ ^ 2) ∧
    (∀ x : X, ‖δ (Cut x)‖ ^ 2 ≤
      2 * ‖δ x‖ ^ 2 + 8192 * c ^ 2 * ‖Z x‖ ^ 2) ∧
    (∀ (L : ℝ), 0 ≤ L → ∀ x : X,
      ‖A (Cut x)‖ ^ 2 ≤ L * ‖δ (Cut x)‖ ^ 2 →
      ‖A (Cut x)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) ∧
    ∀ (gap L : ℝ), 0 < gap →
      (∀ x : X, ‖x‖ ^ 2 = ‖Z x‖ ^ 2 + ‖A x‖ ^ 2) →
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut a)‖ ^ 2 ≤ ‖δ (Cut a)‖ ^ 2 ∧
        ‖A (Cut a)‖ ^ 2 ≤ L * ‖δ (Cut a)‖ ^ 2) →
      ∀ a : X, ∀ (β : ℕ → Core) (v : ℕ → X), (∀ j, (v j).val = graph (β j)) →
        Tendsto (fun j => Z (Cut (v j))) atTop (𝓝 (Z (Cut a))) →
        Tendsto (fun j => A (Cut (v j))) atTop (𝓝 (A (Cut a))) →
        Tendsto (fun j => δ (Cut (v j))) atTop (𝓝 (δ (Cut a))) →
        gap * ‖Z (Cut a)‖ ^ 2 ≤ ‖δ (Cut a)‖ ^ 2 ∧
        ‖A (Cut a)‖ ^ 2 ≤ L * ‖δ (Cut a)‖ ^ 2 ∧
        ‖Cut a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut a)‖ ^ 2 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    δ Cut χ dχ c hTrace hProduct hχ hc hBound
  have hExpand (v : V₂) (i j : Fin 4) : |expand v i j| ≤ 6 * ‖v‖ :=
    signed_pair_expansion_abs_le v i j
  let err (x : X) (q : P) (i : Fin 4) :=
    ∑ j : Fin 4, dχ q j * expand (Z x q) j i
  have hErr (x : X) (q : P) (i : Fin 4) : |err x q i| ≤ 24 * c * ‖Z x q‖ :=
    bound_trace_error (Z x q) (dχ q) (expand (Z x q)) c hc (hBound q) (hExpand (Z x q)) i
  have hRows (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4,
      δ (Cut x) q i = χ q * δ x q i - err x q i := by
    filter_upwards [hTrace x, hTrace (Cut x), hProduct x] with q hv hw hprod
    exact trace_of_product (A x q) (A (Cut x) q) (δ x q) (δ (Cut x) q)
      (χ q) (dχ q) (expand (Z x q)) hv hw hprod
  have hComm (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4,
      χ q * δ x q i - δ (Cut x) q i = err x q i := by
    filter_upwards [hRows x] with q hr i
    rw [hr i, sub_sub_cancel]
  have hError (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4,
      |χ q * δ x q i - δ (Cut x) q i| ≤ 24 * c * ‖Z x q‖ := by
    filter_upwards [hComm x] with q he i
    rw [he i]
    exact hErr x q i
  have hPoint (x : X) : ∀ᵐ q ∂μ, ‖δ (Cut x) q‖ ^ 2 ≤
      2 * ‖δ x q‖ ^ 2 + 8192 * c ^ 2 * ‖Z x q‖ ^ 2 := by
    filter_upwards [hRows x] with q hr
    exact estimate_trace (Z x q) (δ x q) (δ (Cut x) q) (χ q) c
      (err x q) (hχ q) hc (hErr x q) hr
  have hGlobal (x : X) : ‖δ (Cut x)‖ ^ 2 ≤
      2 * ‖δ x‖ ^ 2 + 8192 * c ^ 2 * ‖Z x‖ ^ 2 :=
    integrate_trace (Z x) (δ x) (δ (Cut x)) c (hPoint x)
  refine ⟨hRows, hError, hPoint, hGlobal, ?_, ?_⟩
  · intro L hL x hA
    exact transfer_energy c L ‖δ (Cut x)‖ ‖δ x‖ ‖Z x‖ ‖A (Cut x)‖ hL (hGlobal x) hA
  · intro gap L hg hNorm hCore a β v hv hz ha hd
    obtain ⟨h₀, h₁⟩ := pass_cut_estimates_to_limit
      (fun j => Z (Cut (v j))) (fun j => A (Cut (v j))) (fun j => δ (Cut (v j)))
      (Z (Cut a)) (A (Cut a)) (δ (Cut a)) gap L hz ha hd
      (fun j => hCore (β j) (v j) (hv j))
    refine ⟨h₀, h₁, ?_⟩
    rw [hNorm]
    exact graph_norm_estimate gap L ‖Z (Cut a)‖ ‖A (Cut a)‖ ‖δ (Cut a)‖ hg h₀ h₁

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
  ∀ (δ : X →L[ℝ] H₁) (Cut : X →L[ℝ] X)
      (χ : P → ℝ) (dχ : P → Fin 4 → ℝ) (c : ℝ),
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) →
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut x) q a = χ q * A x q a +
        dχ q a.1 * expand (Z x q) a.2.1 a.2.2) →
    (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
    0 ≤ c → (∀ q : P, ∀ j : Fin 4, |dχ q j| ≤ c) →
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
      δ (Cut x) q i = χ q * δ x q i -
        ∑ j : Fin 4, dχ q j * expand (Z x q) j i) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
      |χ q * δ x q i - δ (Cut x) q i| ≤ 24 * c * ‖Z x q‖) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ‖δ (Cut x) q‖ ^ 2 ≤
      2 * ‖δ x q‖ ^ 2 + 8192 * c ^ 2 * ‖Z x q‖ ^ 2) ∧
    (∀ x : X, ‖δ (Cut x)‖ ^ 2 ≤
      2 * ‖δ x‖ ^ 2 + 8192 * c ^ 2 * ‖Z x‖ ^ 2) ∧
    (∀ (L : ℝ), 0 ≤ L → ∀ x : X,
      ‖A (Cut x)‖ ^ 2 ≤ L * ‖δ (Cut x)‖ ^ 2 →
      ‖A (Cut x)‖ ^ 2 ≤ L * max 2 (8192 * c ^ 2) * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) ∧
    ∀ (gap L : ℝ), 0 < gap →
      (∀ x : X, ‖x‖ ^ 2 = ‖Z x‖ ^ 2 + ‖A x‖ ^ 2) →
      (∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut a)‖ ^ 2 ≤ ‖δ (Cut a)‖ ^ 2 ∧
        ‖A (Cut a)‖ ^ 2 ≤ L * ‖δ (Cut a)‖ ^ 2) →
      ∀ a : X, ∀ (β : ℕ → Core) (v : ℕ → X), (∀ j, (v j).val = graph (β j)) →
        Tendsto (fun j => Z (Cut (v j))) atTop (𝓝 (Z (Cut a))) →
        Tendsto (fun j => A (Cut (v j))) atTop (𝓝 (A (Cut a))) →
        Tendsto (fun j => δ (Cut (v j))) atTop (𝓝 (δ (Cut a))) →
        gap * ‖Z (Cut a)‖ ^ 2 ≤ ‖δ (Cut a)‖ ^ 2 ∧
        ‖A (Cut a)‖ ^ 2 ≤ L * ‖δ (Cut a)‖ ^ 2 ∧
        ‖Cut a‖ ^ 2 ≤ (gap⁻¹ + L) * ‖δ (Cut a)‖ ^ 2 := the_native_end_cutoffs_have_global_trace_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeEndCutoffsHaveGlobalTraceEnergy
