import KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualHodgeHasItsActualClosedL2Carrier
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential

universe u

def ExpectedWholeB2291 : Prop :=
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
  let χ := fun (n : ℕ) (q : P) => 1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2));
  let dχ := fun (n : ℕ) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χ n) q (e q j);
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let δ := fun (x : X) (q : P) (i : Fin 4) =>
    -(∑ j : Fin 4, (WithLp.ofLp x.val).2 q (j,j,i));
  S.GeometryConditions →
  ∀ (n : ℕ) (c : ℝ),
    0 ≤ c →
    Measurable (χ n) →
    (∀ j : Fin 4, AEMeasurable (fun q => dχ n q j) μ) →
    (∀ᵐ q ∂μ, ∀ j : Fin 4, |dχ n q j| ≤ c) →
    ∃ Cut : X →L[ℝ] X,
      (∀ (x : X), (fun q : P => (WithLp.ofLp (Cut x).val).1 q) =ᵐ[μ]
        fun q => χ n q • (WithLp.ofLp x.val).1 q) ∧
      (∀ (x : X), ∀ᵐ q ∂μ, ∀ i : Fin 4 × Fin 4 × Fin 4,
        (WithLp.ofLp (Cut x).val).2 q i =
          χ n q * (WithLp.ofLp x.val).2 q i +
          dχ n q i.1 * expand ((WithLp.ofLp x.val).1 q) i.2.1 i.2.2) ∧
      (∀ (x : X), ∀ᵐ q ∂μ, ∀ i : Fin 4,
        δ (Cut x) q i = χ n q * δ x q i -
          ∑ j : Fin 4, dχ n q j * expand ((WithLp.ofLp x.val).1 q) j i) ∧
      ∀ β : Core, ∀ x : X, x.val = graph β →
        ∃ βcut : Core, (∀ q : P, βcut.val q = χ n q • β.val q) ∧
          (Cut x).val = graph βcut

set_option linter.style.haveILetI false

open ContinuousLinearMap

private theorem l2_pointwise_multiplier
    {P V W : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure P} (L : P → V →L[ℝ] W) (C : ℝ)
    (hMeas : ∀ x : Lp V 2 μ, AEStronglyMeasurable (fun q => L q (x q)) μ)
    (hBound : ∀ᵐ q ∂μ, ∀ v : V, ‖L q v‖ ≤ C * ‖v‖) :
    ∃ T : Lp V 2 μ →L[ℝ] Lp W 2 μ,
      ∀ x, (fun q => T x q) =ᵐ[μ] fun q => L q (x q) := by
  have hMem (x : Lp V 2 μ) : MemLp (fun q => L q (x q)) 2 μ :=
    (Lp.memLp x).of_le_mul (hMeas x) (hBound.mono fun q hq => hq (x q))
  let f (x : Lp V 2 μ) := (hMem x).toLp (fun q => L q (x q))
  have hf (x : Lp V 2 μ) : (fun q => f x q) =ᵐ[μ] fun q => L q (x q) :=
    (hMem x).coeFn_toLp
  let Llin : Lp V 2 μ →ₗ[ℝ] Lp W 2 μ := {
    toFun := f
    map_add' := fun x y => Lp.ext (by
      filter_upwards [hf (x + y), hf x, hf y, Lp.coeFn_add x y, Lp.coeFn_add (f x) (f y)]
        with q hxy hx hy hadd hin
      change f (x + y) q = (f x + f y) q
      change (x + y) q = x q + y q at hadd
      change (f x + f y) q = f x q + f y q at hin
      rw [hxy, hadd, hin, hx, hy, map_add])
    map_smul' := fun a x => Lp.ext (by
      filter_upwards [hf (a • x), hf x, Lp.coeFn_smul a x, Lp.coeFn_smul a (f x)]
        with q hax hx hsmul hin
      change f (a • x) q = (a • f x) q
      change (a • x) q = a • x q at hsmul
      change (a • f x) q = a • f x q at hin
      rw [hax, hsmul, hin, hx, map_smul]) }
  refine ⟨Llin.mkContinuous C (fun x => Lp.norm_le_mul_norm_of_ae_le_mul ?_), hf⟩
  filter_upwards [hf x, hBound] with q hx hq
  change ‖f x q‖ ≤ C * ‖x q‖
  rw [hx]
  exact hq (x q)

private theorem l2_scalar_multiplier
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure P} {f : P → ℝ} (hMeas : Measurable f) (h₀ : ∀ q, 0 ≤ f q)
    (h₁ : ∀ q, f q ≤ 1) :
    ∃ T : Lp V 2 μ →L[ℝ] Lp V 2 μ,
      ∀ x, (fun q => T x q) =ᵐ[μ] fun q => f q • x q := by
  let L (q : P) : V →L[ℝ] V := f q • ContinuousLinearMap.id ℝ V
  apply l2_pointwise_multiplier L 1
  · intro x
    exact hMeas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x)
  · exact Filter.Eventually.of_forall fun q v => by
      change ‖f q • v‖ ≤ 1 * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h₀ q)]
      exact mul_le_mul_of_nonneg_right (h₁ q) (norm_nonneg _)

private theorem euclidean_norm_le_count_mul {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (C : ℝ) (hC : ∀ i, ‖v i‖ ≤ C) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * C := by
  let e := EuclideanSpace.basisFun ι ℝ
  have he : v = ∑ i, v i • e i := by
    simpa only [e, EuclideanSpace.basisFun_repr] using (e.sum_repr v).symm
  calc
    ‖v‖ = ‖∑ i, v i • e i‖ := congrArg norm he
    _ ≤ ∑ i, ‖v i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, C := Finset.sum_le_sum (fun i _ => by
      simpa only [norm_smul, e.norm_eq_one, mul_one] using hC i)
    _ = (Fintype.card ι : ℝ) * C := by simp

private theorem ordered_pair_expands
    {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) (i j : Fin 4) :
    β ![e i,e j] = ∑ k : Fin 6,
      ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
       (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) *
        β ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] := by
  have hDiag (v : V) : β ![v,v] = 0 :=
    β.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) (by rfl) (by decide)
  have hSwap (v w : V) : β ![v,w] = -β ![w,v] := by
    have h : ![w,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,w] := by
      funext k
      fin_cases k <;> rfl
    have he := β.toAlternatingMap.map_swap ![w,v] (i := 0) (j := 1) (by decide)
    rw [h] at he
    exact he
  fin_cases i <;> fin_cases j <;>
    simp [ASDGeometry.pairFirst, ASDGeometry.pairSecond, Fin.sum_univ_succ, hDiag] <;>
    exact hSwap _ _

private theorem l2_ordered_pair_derivative_multiplier
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (d : P → Fin 4 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hMeas : ∀ j, AEMeasurable (fun q => d q j) μ)
    (hBound : ∀ᵐ q ∂μ, ∀ j, |d q j| ≤ c) :
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let coeff := fun (i j : Fin 4) (k : Fin 6) =>
      (if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)
    let expand := fun (v : V₂) i j => ∑ k, coeff i j k * v k
    ∃ T : Lp V₂ 2 μ →L[ℝ] Lp V₃ 2 μ,
      ∀ x, (fun q => T x q) =ᵐ[μ]
        fun q => (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
          d q i.1 * expand (x q) i.2.1 i.2.2) : V₃) := by
  classical
  intro V₂ V₃ coeff expand
  let field (q : P) : V₂ →ₗ[ℝ] V₃ := {
    toFun := fun v => WithLp.toLp 2 (fun i => d q i.1 * expand v i.2.1 i.2.2)
    map_add' := by
      intro v w
      apply PiLp.ext
      intro i
      change d q i.1 * (∑ k, coeff i.2.1 i.2.2 k * (v k + w k)) =
        d q i.1 * (∑ k, coeff i.2.1 i.2.2 k * v k) +
        d q i.1 * (∑ k, coeff i.2.1 i.2.2 k * w k)
      simp only [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a v
      apply PiLp.ext
      intro i
      change d q i.1 * (∑ k, coeff i.2.1 i.2.2 k * (a * v k)) =
        a * (d q i.1 * (∑ k, coeff i.2.1 i.2.2 k * v k))
      calc
        _ = d q i.1 * (∑ k, a * (coeff i.2.1 i.2.2 k * v k)) := by
          congr 1
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = _ := by rw [← Finset.mul_sum]; ring }
  let L (q : P) : V₂ →L[ℝ] V₃ := (field q).toContinuousLinearMap
  have hCoeff (i j : Fin 4) (k : Fin 6) : |coeff i j k| ≤ 1 := by
    unfold coeff
    split_ifs <;> norm_num
  have hExpand (v : V₂) (i j : Fin 4) : |expand v i j| ≤ 6 * ‖v‖ := by
    calc
      |expand v i j| ≤ ∑ k : Fin 6, |coeff i j k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 6, ‖v‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        have hk : |v k| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
        exact (mul_le_mul (hCoeff i j k) hk (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 6 * ‖v‖ := by simp
  apply l2_pointwise_multiplier L (64 * (c * 6))
  · intro x
    let coords (q : P) (i : Fin 4 × Fin 4 × Fin 4) :=
      d q i.1 * expand (x q) i.2.1 i.2.2
    have hm : AEMeasurable coords μ := by
      apply AEMeasurable.of_eval
      intro i
      refine (hMeas i.1).mul ?_
      unfold expand
      exact Finset.aemeasurable_fun_sum _ (fun k _ => aemeasurable_const.mul
        ((EuclideanSpace.proj k).continuous.measurable.comp_aemeasurable'
          (Lp.aestronglyMeasurable x).aemeasurable))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 × Fin 4 × Fin 4 => ℝ)).measurable.comp_aemeasurable' hm |>.aestronglyMeasurable
  · filter_upwards [hBound] with q hq
    intro v
    calc
      ‖L q v‖ ≤ (Fintype.card (Fin 4 × Fin 4 × Fin 4) : ℝ) * (c * (6 * ‖v‖)) :=
        euclidean_norm_le_count_mul (L q v) _ fun i => by
          change ‖d q i.1 * expand v i.2.1 i.2.2‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hq i.1) (hExpand v i.2.1 i.2.2) (abs_nonneg _) hc
      _ = (64 * (c * 6)) * ‖v‖ := by
        norm_num [Fintype.card_prod]
        ring

/-- Multiplication by the original body cutoff preserves the same closed scalar
first-jet graph and has the stated codifferential on its actual rows. -/
theorem the_same_original_scalar_native_graph_body_cutoffs_have_their_actual_codifferential :
    ExpectedWholeB2291.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ F e Dref tensor hodge readZero readOne Core graph X χ dχ expand δ
    hGeom n c hc hChi hD hDBound
  have hChi₀ (q : P) : 0 ≤ χ n q := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hChi₁ (q : P) : χ n q ≤ 1 :=
    sub_le_self _ (Real.smoothTransition.nonneg _)
  obtain ⟨m₂, hm₂⟩ := l2_scalar_multiplier (V := V₂) hChi hChi₀ hChi₁
  obtain ⟨m₃, hm₃⟩ := l2_scalar_multiplier (V := V₃) hChi hChi₀ hChi₁
  obtain ⟨md, hmd⟩ := l2_ordered_pair_derivative_multiplier (dχ n) c hc hD hDBound
  let Y := WithLp 2 (H₂ × H₃)
  let unpack : Y ≃L[ℝ] H₂ × H₃ := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let first : Y →L[ℝ] H₂ := (ContinuousLinearMap.fst ℝ H₂ H₃).comp unpack.toContinuousLinearMap
  let second : Y →L[ℝ] H₃ := (ContinuousLinearMap.snd ℝ H₂ H₃).comp unpack.toContinuousLinearMap
  let rawCut : Y →L[ℝ] Y := unpack.symm.toContinuousLinearMap.comp
    ((m₂.comp first).prod (m₃.comp second + md.comp first))
  have hRawZero (y : Y) : (fun q => (WithLp.ofLp (rawCut y)).1 q) =ᵐ[μ]
      fun q => χ n q • (WithLp.ofLp y).1 q := hm₂ (first y)
  have hRawOne (y : Y) : ∀ᵐ q ∂μ, ∀ i : Fin 4 × Fin 4 × Fin 4,
      (WithLp.ofLp (rawCut y)).2 q i = χ n q * (WithLp.ofLp y).2 q i +
        dχ n q i.1 * expand ((WithLp.ofLp y).1 q) i.2.1 i.2.2 := by
    filter_upwards [hm₃ (second y), hmd (first y), Lp.coeFn_add (m₃ (second y)) (md (first y))]
      with q hscalar hcross hadd
    intro i
    change (m₃ (second y) + md (first y)) q i = _
    change (m₃ (second y) + md (first y)) q = m₃ (second y) q + md (first y) q at hadd
    rw [hadd, hscalar, hcross]
    rfl
  have hExpand (β : F) (q : P) (i j : Fin 4) :
      expand (readZero β q) i j = β q ![e q i,e q j] :=
    (ordered_pair_expands (β q) (e q) i j).symm
  have hGraph (β : Core) : ∃ βcut : Core,
      (∀ q : P, βcut.val q = χ n q • β.val q) ∧ rawCut (graph β) = graph βcut := by
    let βraw : F := fun q => χ n q • β.val q
    obtain ⟨hCompact, hSupport, hSelf, hSmooth, hOrb, hLeibniz, _⟩ :=
      OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets.the_same_original_scalar_body_cutoffs_preserve_their_actual_self_dual_jets S hGeom n β.val β.property.1 β.property.2.1 β.property.2.2.2.1
    have hZeroRead : (fun q => (WithLp.ofLp (rawCut (graph β))).1 q) =ᵐ[μ] readZero βraw := by
      filter_upwards [hRawZero (graph β), β.property.2.2.2.2.1.coeFn_toLp] with q hq hOld
      change (WithLp.ofLp (graph β)).1 q = readZero β.val q at hOld
      rw [hq, hOld]
      apply PiLp.ext
      intro i
      rfl
    have hOneRead : (fun q => (WithLp.ofLp (rawCut (graph β))).2 q) =ᵐ[μ] readOne βraw := by
      filter_upwards
        [hRawOne (graph β), β.property.2.2.2.2.1.coeFn_toLp, β.property.2.2.2.2.2.coeFn_toLp]
        with q hq hOldZero hOldOne
      change (WithLp.ofLp (graph β)).1 q = readZero β.val q at hOldZero
      change (WithLp.ofLp (graph β)).2 q = readOne β.val q at hOldOne
      apply PiLp.ext
      intro i
      obtain ⟨a, b, d⟩ := i
      rw [hq, hOldZero, hOldOne, hExpand]
      exact (hLeibniz q a b d).symm
    have hMemZero : MemLp (readZero βraw) 2 μ :=
      MemLp.ae_eq hZeroRead (Lp.memLp (WithLp.ofLp (rawCut (graph β))).1)
    have hMemOne : MemLp (readOne βraw) 2 μ :=
      MemLp.ae_eq hOneRead (Lp.memLp (WithLp.ofLp (rawCut (graph β))).2)
    let βcut : Core := ⟨βraw, hSelf, hSmooth, ⟨_, hCompact, hSupport⟩, hOrb, hMemZero, hMemOne⟩
    refine ⟨βcut, fun _ => rfl, WithLp.ofLp_injective 2 ?_⟩
    exact Prod.ext (Lp.ext (hZeroRead.trans hMemZero.coeFn_toLp.symm))
      (Lp.ext (hOneRead.trans hMemOne.coeFn_toLp.symm))
  have hPreserve (x : X) : rawCut x.val ∈ X := by
    have hSpan : Submodule.span ℝ (range graph) ≤ X.comap rawCut.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨β, rfl⟩
      obtain ⟨βcut, _, heq⟩ := hGraph β
      change rawCut (graph β) ∈ X
      rw [heq]
      exact subset_closure (Submodule.subset_span ⟨βcut, rfl⟩)
    have hClosed : IsClosed {y : Y | rawCut y ∈ X} :=
      (Submodule.isClosed_topologicalClosure _).preimage rawCut.continuous
    exact closure_minimal hSpan hClosed x.property
  let Cut : X →L[ℝ] X := (rawCut.comp X.subtypeL).codRestrict X hPreserve
  refine ⟨Cut, fun x => hRawZero x.val, fun x => hRawOne x.val, ?_, ?_⟩
  · intro x
    filter_upwards [hRawOne x.val] with q hq
    intro i
    unfold δ
    change -(∑ j : Fin 4, (WithLp.ofLp (rawCut x.val)).2 q (j,j,i)) = _
    have hsum : (∑ j : Fin 4, (WithLp.ofLp (rawCut x.val)).2 q (j,j,i)) =
        ∑ j : Fin 4, (χ n q * (WithLp.ofLp x.val).2 q (j,j,i) +
          dχ n q j * expand ((WithLp.ofLp x.val).1 q) j i) :=
      Finset.sum_congr rfl fun j _ => hq (j,j,i)
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · intro β x hx
    obtain ⟨βcut, hPoint, hEq⟩ := hGraph β
    refine ⟨βcut, hPoint, ?_⟩
    change rawCut x.val = graph βcut
    rw [hx, hEq]

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential
