import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 1200000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  letI := Classical.propDecidable;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let weight := fun (k : ℕ) (A : Tensor k) => CovariantWeakSobolev.weightedTensor X g b (fun _ => 1) A;
  let Compare := fun (Ω : Set M) (phys : Measure Z) (chartPoint : Z → M)
      (read : ∀ k : ℕ, Tensor k → (Fin k → Fin 4) → Z → X) =>
    IsOpen Ω ∧ AEMeasurable chartPoint phys ∧ Measure.map chartPoint phys = μ.restrict Ω ∧
    ∃ L : ℝ, 0 < L ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ S.order → ∀ A : Tensor k,
        MemLp (weight k A) 2 μ → (∀ w, MemLp (read k A w) 2 phys) →
        eLpNorm (weight k A) 2 (μ.restrict Ω) ≤
          ENNReal.ofReal L * ∑ w : Fin k → Fin 4, eLpNorm (read k A w) 2 phys;
  0 < ν → S.GeometryConditions →
  (∀ (a : M) (r : ℝ), 0 < r →
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Z => c a + z;
    let B := Metric.ball (0 : Z) r;
    let Q := Metric.closedBall (0 : Z) r;
    Q ⊆ coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a →
    let q := fun z : Z => c.symm (coord z);
    let Ω := q '' B;
    let ρ := fun z : Z => PhysicalChartL2Comparison.chartDensity G g a (coord z);
    let phys := ((volume : Measure Z).restrict B).withDensity (fun z => ENNReal.ofReal (ρ z));
    let read := fun (k : ℕ) (A : Tensor k) (w : Fin k → Fin 4) (z : Z) =>
      (trivializationAt X Y a).continuousLinearMapAt ℝ (q z)
        (A (q z) (fun j => KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a (coord z) (w j)));
    Compare Ω phys q read) ∧
  ∀ (s : Completion.Surface disk) (q₀ : M) (r : ℝ),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    0 < r → Metric.closedBall c r ⊆ U →
    ∀ (W : Set (Completion.Ambient disk)), IsOpen W →
      W = Φ '' Metric.ball c r → (∀ z ∈ U, Φ z ∈ W ↔ z ∈ Metric.ball c r) →
    let Ω := (Subtype.val : M → Completion.Ambient disk) ⁻¹' W;
    let B := Metric.ball (0 : Z) r;
    let ρ := fun z : Z =>
      OriginalASDDataToCoulombQuotient.originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) (c + z);
    let phys := ((volume : Measure Z).restrict B).withDensity (fun z => ENNReal.ofReal (ρ z));
    let q := fun z : Z =>
      if h : c + z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨c+z,h⟩ else q₀;
    let read := fun (k : ℕ) (A : Tensor k) (w : Fin k → Fin 4) (z : Z) =>
      if h : c + z ∈ U₀ then
        let x : U₀ := ⟨c+z,h⟩;
        let qx := ASDAdjoint.coverPoint ν C.chart x;
        let F := C.unitaryFrame x;
        let t := A qx (fun j => ASDAdjoint.coverTangent ν C.chart x (d (w j)));
        ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber qx) t).comp
            F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      else 0;
    Compare Ω phys q read

open OriginalASDDataToCoulombQuotient
open PhysicalTangentMetric

private def frameEnd {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model) :
    ASDAdjoint.FrobeniusEnd W →ₗ[ℝ] ASDWeightedGauge.EndModel :=
  ((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv SU2Model).symm.restrictScalars ℝ).comp
    ((e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv W).restrictScalars ℝ).toLinearMap)

private theorem frameEnd_value {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (A : ASDAdjoint.FrobeniusEnd W) : frameEnd e A =
      (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd W A).comp
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem frameEnd_norm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (A : ASDAdjoint.FrobeniusEnd W) : ‖frameEnd e A‖ = ‖A‖ := by
  let F := ASDAdjoint.FrobeniusEnd.toEnd W A
  let P := e.conjStarAlgEquiv F
  have he : ASDAdjoint.FrobeniusEnd.toEnd SU2Model (frameEnd e A) = P := rfl
  have hstar : P.adjoint = e.conjStarAlgEquiv F.adjoint := by
    simpa only [P, ContinuousLinearMap.star_eq_adjoint] using
      (map_star e.conjStarAlgEquiv F).symm
  have hcomp : P.adjoint.comp P = e.conjStarAlgEquiv (F.adjoint.comp F) := by
    rw [hstar]
    simpa only [P, ContinuousLinearMap.mul_def] using
      (map_mul e.conjStarAlgEquiv F.adjoint F).symm
  have htrace : LinearMap.trace ℂ SU2Model ((P.adjoint.comp P).toLinearMap) =
      LinearMap.trace ℂ W ((F.adjoint.comp F).toLinearMap) := by
    rw [hcomp]
    have hc : (e.conjStarAlgEquiv (F.adjoint.comp F)).toLinearMap =
        e.toLinearEquiv.conj ((F.adjoint.comp F).toLinearMap) := by
      ext v
      rfl
    rw [hc, LinearMap.trace_conj']
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace, he, htrace]

set_option linter.style.haveILetI false in
private theorem end_trivialization_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet →
    ∀ T : ASDWeightedGauge.EndFiber E q,
      ‖(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ q T‖ = ‖T‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hq T
  let tr := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  have hclm : tr.continuousLinearMapAt ℝ q T = tr.continuousLinearEquivAt ℝ q hq T :=
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq tr hq) T).symm
  have hconj := H.frame_conjugation a q hq T
  have heq : tr.continuousLinearEquivAt ℝ q hq T = frameEnd (H.unitaryFrame a q hq) T := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    rw [frameEnd_value, ContinuousLinearEquiv.apply_symm_apply]
    exact hconj
  rw [hclm, heq, frameEnd_norm]

private theorem expand_tensor_slots {k : ℕ} {D A : Type*}
    [AddCommMonoid D] [Module ℝ D] [TopologicalSpace D]
    [AddCommMonoid A] [Module ℝ A] [TopologicalSpace A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => D) A)
    (c : Fin k → Fin 4 → ℝ) (B : Fin 4 → D) :
    T (fun j => ∑ i : Fin 4, c j i • B i) =
      ∑ w : Fin k → Fin 4, (∏ j, c j (w j)) • T (fun j => B (w j)) := by
  change T.toMultilinearMap (fun j => ∑ i : Fin 4, c j i • B i) =
    ∑ w : Fin k → Fin 4, (∏ j, c j (w j)) • T.toMultilinearMap (fun j => B (w j))
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]

private theorem compact_quad_unit_bound
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (B : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hCont : ∀ i j, ContinuousOn (fun y => B y i j) Q)
    (hPos : ∀ y ∈ Q, ∀ u : Model 4, u ≠ 0 →
      0 < ∑ i : Fin 4, ∑ j : Fin 4, B y i j * u i * u j) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Q, ∀ u : Model 4,
      (∑ i : Fin 4, ∑ j : Fin 4, B y i j * u i * u j) ≤ 1 → ‖u‖ ≤ C := by
  by_cases hne : Q.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    let S : Set (Model 4) := Metric.sphere (0 : Model 4) 1
    let e₀ : Model 4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have he₀ : e₀ ∈ S := by
      simp [S, e₀]
    have hK : IsCompact (Q ×ˢ S) := hQ.prod (isCompact_sphere 0 1)
    have hKne : (Q ×ˢ S).Nonempty := ⟨(y₀, e₀), hy₀, he₀⟩
    let f : Model 4 × Model 4 → ℝ :=
      fun p => ∑ i : Fin 4, ∑ j : Fin 4, B p.1 i j * p.2 i * p.2 j
    have hfCont : ContinuousOn f (Q ×ˢ S) := by
      apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      have hB : ContinuousOn (fun p : Model 4 × Model 4 => B p.1 i j) (Q ×ˢ S) :=
        (hCont i j).comp continuousOn_fst (fun p hp => hp.1)
      have hi : ContinuousOn (fun p : Model 4 × Model 4 => p.2 i) (Q ×ˢ S) :=
        ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
      have hj : ContinuousOn (fun p : Model 4 × Model 4 => p.2 j) (Q ×ˢ S) :=
        ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
      exact (hB.mul hi).mul hj
    obtain ⟨⟨y₁, u₁⟩, h₁, hmin⟩ := hK.exists_isMinOn hKne hfCont
    have hu₁ne : u₁ ≠ 0 := by
      intro h0
      have hs : ‖u₁‖ = 1 := by simpa [S] using h₁.2
      rw [h0, norm_zero] at hs
      norm_num at hs
    have hm : 0 < f (y₁, u₁) := hPos y₁ h₁.1 u₁ hu₁ne
    let C : ℝ := (Real.sqrt (f (y₁, u₁)))⁻¹
    have hCpos : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr hm)
    refine ⟨C, hCpos, ?_⟩
    intro y hy u hu
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]
      exact hCpos.le
    · have hnormPos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let t : ℝ := ‖u‖⁻¹
      have htPos : 0 < t := inv_pos.mpr hnormPos
      let v : Model 4 := t • u
      have hvS : v ∈ S := by
        change dist v 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htPos.le,
          inv_mul_cancel₀ hnormPos.ne']
      have hle : f (y₁, u₁) ≤ f (y, v) := hmin ⟨hy, hvS⟩
      have hscale : f (y, v) = t ^ 2 * f (y, u) := by
        dsimp only [f, v]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      have hmul : f (y₁, u₁) * ‖u‖ ^ 2 ≤ f (y, u) := by
        have h1 : f (y₁, u₁) ≤ t ^ 2 * f (y, u) := hscale ▸ hle
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
        have ht2 : t ^ 2 * ‖u‖ ^ 2 = 1 := by
          dsimp only [t]
          field_simp [hnormPos.ne']
        calc
          f (y₁, u₁) * ‖u‖ ^ 2 ≤ (t ^ 2 * f (y, u)) * ‖u‖ ^ 2 := h2
          _ = (t ^ 2 * ‖u‖ ^ 2) * f (y, u) := by ring
          _ = f (y, u) := by rw [ht2, one_mul]
      have hCsq : f (y₁, u₁) * C ^ 2 = 1 := by
        dsimp only [C]
        rw [inv_pow, Real.sq_sqrt hm.le, mul_inv_cancel₀ hm.ne']
      have hsqLe : ‖u‖ ^ 2 ≤ C ^ 2 := by
        nlinarith [hmul, hu, hCsq, hm]
      nlinarith [hnormPos, hCpos]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy
    exact (hne ⟨y, hy⟩).elim

private theorem pointwise_weightedTensor_le_sum_slots
    {r k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : M → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℝ (Y x)]
    [TopologicalSpace (TotalSpace F Y)] [FiberBundle F Y] [VectorBundle ℝ F Y]
    [ContMDiffVectorBundle ∞ F Y (𝓡 4)]
    (g : SmoothMetric (n := 4) M) (q : M) (b : Module.Basis (Fin r) ℝ F)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 4) q) (Y q))
    (frame : Fin 4 → TangentSpace (𝓡 4) q)
    (readVal : (Fin k → Fin 4) → F)
    (hNorm : ∀ w : Fin k → Fin 4, ‖readVal w‖ = ‖A (fun j => frame (w j))‖)
    (C : ℝ) (hC : 0 ≤ C)
    (hFrame : ∀ i : Fin 4, ∃ coeff : Fin 4 → ℝ, (∀ j, |coeff j| ≤ C) ∧
      (CFCMetricReadout.originalMetricONB g q i).val = ∑ j : Fin 4, coeff j • frame j) :
    ‖CFCMetricReadout.originalTensorReadout F g q b A‖ ≤
      ((4 : ℝ) * C) ^ k * ∑ w : Fin k → Fin 4, ‖readVal w‖ := by
  classical
  choose coeff hCoeffBnd hCoeffEq using hFrame
  let bE := CFCMetricReadout.originalMetricONB g q
  let S : ℝ := C ^ k * ∑ w : Fin k → Fin 4, ‖readVal w‖
  have hSnn : 0 ≤ S := mul_nonneg (pow_nonneg hC k) (Finset.sum_nonneg fun w _ => norm_nonneg _)
  have hTerm (α : Fin k → Fin 4) :
      ‖PhysicalTangent.physicalTensor g q A (fun j => bE (α j))‖ ≤ S := by
    rw [PhysicalTangent.physicalTensor_apply]
    have hv : (fun j : Fin k => (bE (α j)).val) =
        fun j : Fin k => ∑ i : Fin 4, coeff (α j) i • frame i :=
      funext fun j => hCoeffEq (α j)
    rw [hv, expand_tensor_slots]
    calc
      ‖∑ w : Fin k → Fin 4, (∏ j : Fin k, coeff (α j) (w j)) • A (fun j => frame (w j))‖
        ≤ ∑ w : Fin k → Fin 4, ‖(∏ j : Fin k, coeff (α j) (w j)) • A (fun j => frame (w j))‖ :=
          norm_sum_le _ _
      _ = ∑ w : Fin k → Fin 4, (∏ j : Fin k, |coeff (α j) (w j)|) * ‖readVal w‖ := by
          apply Finset.sum_congr rfl
          intro w _
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, hNorm w]
      _ ≤ ∑ w : Fin k → Fin 4, C ^ k * ‖readVal w‖ := by
          apply Finset.sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc
            (∏ j : Fin k, |coeff (α j) (w j)|) ≤ ∏ _j : Fin k, C :=
              Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hCoeffBnd (α j) (w j))
            _ = C ^ k := by simp
      _ = S := by rw [← Finset.mul_sum]
  have hOneLe : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  have hSq : ‖CFCMetricReadout.originalTensorReadout F g q b A‖ ^ 2 ≤
      (((4 : ℝ) * C) ^ k * ∑ w : Fin k → Fin 4, ‖readVal w‖) ^ 2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq F g q b bE A]
    calc
      (∑ α : Fin k → Fin 4, ‖PhysicalTangent.physicalTensor g q A (fun j => bE (α j))‖ ^ 2)
        ≤ ∑ _α : Fin k → Fin 4, S ^ 2 := by
          apply Finset.sum_le_sum
          intro α _
          exact pow_le_pow_left₀ (norm_nonneg _) (hTerm α) 2
      _ = (4 : ℝ) ^ k * S ^ 2 := by simp
      _ ≤ ((4 : ℝ) ^ k) ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg S)
      _ = (((4 : ℝ) * C) ^ k * ∑ w : Fin k → Fin 4, ‖readVal w‖) ^ 2 := by
          dsimp only [S]
          rw [mul_pow]
          ring
  have hRnn : 0 ≤ ((4 : ℝ) * C) ^ k * ∑ w : Fin k → Fin 4, ‖readVal w‖ :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hC) k)
      (Finset.sum_nonneg fun w _ => norm_nonneg _)
  nlinarith [norm_nonneg (CFCMetricReadout.originalTensorReadout F g q b A), hSq, hRnn]

private theorem eLpNorm_compare_of_map_and_pointwise
    {M Z E₁ E₂ ι : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [Fintype ι]
    (Ω : Set M) (phys : Measure Z) (μ : Measure M) (chartPoint : Z → M)
    (hMeas : AEMeasurable chartPoint phys)
    (hMap : Measure.map chartPoint phys = μ.restrict Ω)
    (L : ℝ) (hL : 0 < L)
    (f : M → E₁) (r : ι → Z → E₂)
    (hf : MemLp f 2 μ) (hr : ∀ w, MemLp (r w) 2 phys)
    (hPt : ∀ᵐ z ∂phys, ‖f (chartPoint z)‖ ≤ L * ∑ w : ι, ‖r w z‖) :
    eLpNorm f 2 (μ.restrict Ω) ≤
      ENNReal.ofReal L * ∑ w : ι, eLpNorm (r w) 2 phys := by
  let gsum : Z → ℝ := ∑ w : ι, fun z => ‖r w z‖
  have hfMap : AEStronglyMeasurable f (Measure.map chartPoint phys) := by
    rw [hMap]
    exact hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  calc
    eLpNorm f 2 (μ.restrict Ω)
      = eLpNorm f 2 (Measure.map chartPoint phys) := by rw [hMap]
    _ = eLpNorm (f ∘ chartPoint) 2 phys := eLpNorm_map_measure hfMap hMeas
    _ ≤ eLpNorm (L • gsum) 2 phys := by
        apply eLpNorm_mono_ae (hfMap.comp_aemeasurable hMeas)
        filter_upwards [hPt] with z hz
        have hnn : 0 ≤ gsum z := by
          simpa only [gsum, Finset.sum_apply] using
            Finset.sum_nonneg (fun w _ => norm_nonneg (r w z))
        have hgn : ‖(L • gsum) z‖ = L * ∑ w : ι, ‖r w z‖ := by
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le hnn)]
          simp only [gsum, Finset.sum_apply]
        rw [hgn]
        exact hz
    _ = ‖L‖ₑ * eLpNorm gsum 2 phys := eLpNorm_const_smul L gsum 2 phys
    _ = ENNReal.ofReal L * eLpNorm gsum 2 phys := by
        rw [← ofReal_norm, Real.norm_of_nonneg hL.le]
    _ ≤ ENNReal.ofReal L * ∑ w : ι, eLpNorm (fun z => ‖r w z‖) 2 phys := by
        gcongr
        exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ = ENNReal.ofReal L * ∑ w : ι, eLpNorm (r w) 2 phys := by
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        exact eLpNorm_norm (r w) (hr w).aestronglyMeasurable

private theorem le_of_fintype_norm_sum
    {ι₁ ι₂ : Type*} {inst₁ inst₁' : Fintype ι₁} {inst₂ inst₂' : Fintype ι₂}
    (x : EuclideanSpace ℝ ι₁) (L : ℝ) (f : ι₂ → ℝ)
    (h : @Norm.norm (EuclideanSpace ℝ ι₁) (letI := inst₁; inferInstance) x ≤
      L * @Finset.sum ι₂ ℝ _ (@Finset.univ ι₂ inst₂) f) :
    @Norm.norm (EuclideanSpace ℝ ι₁)
      (letI := inst₁'; (inferInstance : NormedAddCommGroup (EuclideanSpace ℝ ι₁)).toNorm) x ≤
      L * @Finset.sum ι₂ ℝ _ (@Finset.univ ι₂ inst₂') f := by
  obtain rfl := Subsingleton.elim inst₁ inst₁'
  obtain rfl := Subsingleton.elim inst₂ inst₂'
  exact h

private theorem measurableSet_inter_preimage_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U)
    {T : Set Y} (hT : MeasurableSet T) :
    MeasurableSet (U ∩ f ⁻¹' T) := by
  have hpre : MeasurableSet {x : U | f x.val ∈ T} := hT.preimage hf.domRestrict.measurable
  have hset : U ∩ f ⁻¹' T = Subtype.val '' {x : U | f x.val ∈ T} := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
  rw [hset]
  exact hU.measurableSet.subtype_image hpre

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2400000 in
theorem the_same_regular_and_axis_jet_slots_control_the_original_physical_norm :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI := Classical.propDecidable
  intro Z g μ b Tensor d op ofOp weight Compare hν hGeom
  constructor
  · intro a r hr c coord B Q hQ q Ω ρ phys read
    have hDist (z : Z) : dist (coord z) (c a) = dist z 0 := by
      simp [coord, dist_eq_norm]
    have hMemB (z : Z) : coord z ∈ Metric.ball (c a) r ↔ z ∈ B := by
      simp only [Metric.mem_ball, B, hDist]
    have hMemQ (z : Z) : coord z ∈ Metric.closedBall (c a) r ↔ z ∈ Q := by
      simp only [Metric.mem_closedBall, Q, hDist]
    have hQtarget : Metric.closedBall (c a) r ⊆ CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a := by
      intro y hy
      have hz : y - c a ∈ Q := by
        rw [← hMemQ]
        simpa only [coord, add_sub_cancel] using hy
      have hdom := hQ hz
      simpa only [Set.mem_preimage, coord, add_sub_cancel] using hdom
    have hQct : Metric.closedBall (c a) r ⊆ c.target :=
      hQtarget.trans inter_subset_left
    have hBct : Metric.ball (c a) r ⊆ c.target :=
      Metric.ball_subset_closedBall.trans hQct
    have hΩeq : Ω = c.source ∩ c ⁻¹' Metric.ball (c a) r := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hyt : coord z ∈ c.target := hBct ((hMemB z).mpr hz)
        refine ⟨c.map_target hyt, ?_⟩
        change c (c.symm (coord z)) ∈ Metric.ball (c a) r
        rw [c.right_inv hyt, hMemB]
        exact hz
      · rintro ⟨hx, hcx⟩
        refine ⟨c x - c a, ?_, ?_⟩
        · rw [← hMemB]
          simpa only [coord, add_sub_cancel] using Set.mem_preimage.mp hcx
        · simpa only [q, coord, add_sub_cancel] using c.left_inv hx
    have hΩopen : IsOpen Ω := by
      rw [hΩeq]
      exact (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
    have hContQ : ContinuousOn q B :=
      (continuousOn_extChartAt_symm a).comp (continuous_const.add continuous_id).continuousOn
        (fun z hz => hBct ((hMemB z).mpr hz))
    have hMeasQ : AEMeasurable q phys :=
      (hContQ.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
    have hMap : Measure.map q phys = μ.restrict Ω := by
      ext T hT
      rw [Measure.map_apply_of_aemeasurable hMeasQ hT, Measure.restrict_apply hT]
      let A : Set Z := B ∩ q ⁻¹' T
      have hA : MeasurableSet A :=
        measurableSet_inter_preimage_of_continuousOn Metric.isOpen_ball hContQ hT
      have hAE : q ⁻¹' T =ᵐ[phys] A := by
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_mem Metric.isOpen_ball.measurableSet)] with z hz
        exact propext ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
      let Simg : Set Z := c '' (T ∩ Ω)
      have hPreS : coord ⁻¹' Simg = A := by
        ext z
        constructor
        · rintro ⟨x, ⟨hxT, hxΩ⟩, hcx⟩
          have hxΩ' := hΩeq ▸ hxΩ
          have hzB : z ∈ B := (hMemB z).mp (hcx ▸ hxΩ'.2)
          have hqz : q z = x := by
            change c.symm (coord z) = x
            rw [← hcx, c.left_inv hxΩ'.1]
          exact ⟨hzB, by simpa only [Set.mem_preimage, hqz] using hxT⟩
        · rintro ⟨hzB, hzT⟩
          have hyt : coord z ∈ c.target := hBct ((hMemB z).mpr hzB)
          refine ⟨q z, ⟨hzT, ⟨z, hzB, rfl⟩⟩, ?_⟩
          exact c.right_inv hyt
      have hTsub : T ∩ Ω ⊆ c.source := inter_subset_right.trans (hΩeq ▸ inter_subset_left)
      have hMP := measurePreserving_add_left (volume : Measure Z) (c a)
      have hEmb : MeasurableEmbedding coord := (MeasurableEquiv.addLeft (c a)).measurableEmbedding
      calc
        phys (q ⁻¹' T) = phys A := measure_congr hAE
        _ = ∫⁻ z in A, ENNReal.ofReal (ρ z) ∂(volume.restrict B) := withDensity_apply _ hA
        _ = ∫⁻ z in A, ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a (coord z)) := by
            rw [Measure.restrict_restrict_of_subset (inter_subset_left : A ⊆ B)]
        _ = ∫⁻ z in coord ⁻¹' Simg, ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a (coord z)) := by
            rw [hPreS]
        _ = ∫⁻ y in Simg, ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y) :=
            hMP.setLIntegral_comp_preimage_emb hEmb
              (fun y => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y)) Simg
        _ = μ (T ∩ Ω) := by
            exact (original_metric_volume_preferred_chart_image G g μ hGeom.volume a (T ∩ Ω)
              (hT.inter hΩopen.measurableSet) hTsub).symm
    obtain ⟨C, hCpos, hCbnd⟩ := compact_quad_unit_bound (Metric.closedBall (c a) r)
      (isCompact_closedBall (c a) r) (CovariantSobolev.chartMetric g a)
      (fun i j => (ChartMetricCoefficients.chartMetric_smooth g a i j).continuousOn.mono hQct)
      (fun y hy u hu => by
        have hu' : (fun i => u i) ≠ 0 := fun h0 => hu (PiLp.ext fun i => congrFun h0 i)
        exact ChartMetricCoefficients.chartMetric_positive g a y (hQct hy) (fun i => u i) hu')
    let L : ℝ := (max ((4 : ℝ) * C) 1) ^ S.order
    have hBasePos : 0 < max ((4 : ℝ) * C) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hLpos : 0 < L := pow_pos hBasePos S.order
    refine ⟨hΩopen, hMeasQ, hMap, L, hLpos, ?_⟩
    intro k hk1 hkOrd A hA hRead
    apply eLpNorm_compare_of_map_and_pointwise (M := M) Ω phys μ q hMeasQ hMap L hLpos
      (weight k A) (read k A) hA hRead
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem Metric.isOpen_ball.measurableSet)] with z hzB
    have hzQ : coord z ∈ Metric.closedBall (c a) r := Metric.ball_subset_closedBall ((hMemB z).mpr hzB)
    have hyt : coord z ∈ c.target := hQct hzQ
    have hqBase : q z ∈ (trivializationAt X Y a).baseSet := (hQtarget hzQ).2
    have hWeightEq : weight k A (q z) = CFCMetricReadout.originalTensorReadout X g (q z) b (A (q z)) := by
      ext i
      simp only [weight, CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rw [hWeightEq]
    have hFrame (i : Fin 4) : ∃ coeff : Fin 4 → ℝ, (∀ j, |coeff j| ≤ C) ∧
        (CFCMetricReadout.originalMetricONB g (q z) i).val =
          ∑ j : Fin 4, coeff j • chartFrame a (coord z) j := by
      let Bz := ChartMetricCoefficients.actualChartBasis a (coord z) hyt
      let u : Z := WithLp.toLp 2 (fun j => Bz.repr (CFCMetricReadout.originalMetricONB g (q z) i).val j)
      have hRep : (CFCMetricReadout.originalMetricONB g (q z) i).val =
          ∑ j : Fin 4, u j • chartFrame a (coord z) j := by
        have hrp := (Bz.sum_repr (CFCMetricReadout.originalMetricONB g (q z) i).val).symm
        simpa only [u, PiLp.toLp_apply, Bz, ChartMetricCoefficients.actualChartBasis_apply] using hrp
      have hQuad : (∑ j : Fin 4, ∑ l : Fin 4,
          CovariantSobolev.chartMetric g a (coord z) j l * u j * u l) ≤ 1 := by
        rw [ChartMetricCoefficients.chartMetric_bilinear g a (coord z) (fun j => u j) (fun l => u l)]
        change g.tensor (q z) (∑ j : Fin 4, u j • chartFrame a (coord z) j)
          (∑ l : Fin 4, u l • chartFrame a (coord z) l) ≤ 1
        rw [← hRep, ← PhysicalTangent.norm_sq_eq_g]
        simp only [(CFCMetricReadout.originalMetricONB g (q z)).norm_eq_one, one_pow, le_refl]
      have huBnd : ‖u‖ ≤ C := hCbnd (coord z) hzQ u hQuad
      refine ⟨fun j => u j, fun j => ?_, hRep⟩
      exact (Real.norm_eq_abs (u j) ▸ PiLp.norm_apply_le u j).trans huBnd
    have hNorm (w : Fin k → Fin 4) :
        ‖read k A w z‖ = ‖A (q z) (fun j => chartFrame a (coord z) (w j))‖ :=
      end_trivialization_norm E H a (q z) hqBase _
    have hPt := pointwise_weightedTensor_le_sum_slots X g (q z) b (A (q z))
      (fun j => chartFrame a (coord z) j) (fun w => read k A w z) hNorm C hCpos.le hFrame
    have hPowLe : ((4 : ℝ) * C) ^ k ≤ L := by
      calc
        ((4 : ℝ) * C) ^ k ≤ (max ((4 : ℝ) * C) 1) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) hCpos.le) (le_max_left _ _) k
        _ ≤ (max ((4 : ℝ) * C) 1) ^ S.order :=
          pow_le_pow_right₀ (le_max_right _ _) hkOrd
    have hFin := hPt.trans (mul_le_mul_of_nonneg_right hPowLe (Finset.sum_nonneg fun w _ => norm_nonneg _))
    exact le_of_fintype_norm_sum _ L (fun w => ‖read k A w z‖) hFin
  · intro s q₀ r C U U₀ c Φ hr hBall W hWopen hWimg hWsat Ω B ρ phys q read
    have hPin : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
    let ΩM : Set M := Ω
    have hΩopen : IsOpen ΩM := hWopen.preimage continuous_subtype_val
    have hΩmeas : MeasurableSet ΩM := hΩopen.measurableSet
    let coord : Z → Z := fun z => c + z
    have hDist (z : Z) : dist (coord z) c = dist z 0 := by
      simp [coord]
    have hMemB (z : Z) : coord z ∈ Metric.ball c r ↔ z ∈ B := by
      simp only [Metric.mem_ball, B, hDist]
    have hPreB : coord ⁻¹' Metric.ball c r = B := by
      ext z
      exact hMemB z
    have hU₀open : IsOpen U₀ := original_off_axis_source_isOpen G ν C.chart
    let Soff : Set Z := B ∩ coord ⁻¹' U₀
    have hSoffOpen : IsOpen Soff :=
      Metric.isOpen_ball.inter (hU₀open.preimage (continuous_const.add continuous_id))
    have hMP := measurePreserving_add_left (volume : Measure Z) c
    have hEmb : MeasurableEmbedding coord := (MeasurableEquiv.addLeft c).measurableEmbedding
    have hAxisClosed : IsClosed {y : Z | ASDGeometry.normalProjection y = 0} :=
      isClosed_eq ASDGeometry.normalProjection.continuous continuous_const
    have hAxisShiftZero : volume (coord ⁻¹' {y : Z | ASDGeometry.normalProjection y = 0}) = 0 := by
      rw [hMP.measure_preimage hAxisClosed.measurableSet.nullMeasurableSet]
      exact original_normal_axis_volume_zero
    have hAxisAE : ∀ᵐ z : Z ∂volume, ASDGeometry.normalProjection (coord z) ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp hAxisShiftZero
    have hSoffAE : Soff =ᵐ[volume] B := by
      filter_upwards [hAxisAE] with z hz
      apply propext
      constructor
      · exact fun h => h.1
      · intro hzB
        refine ⟨hzB, ?_⟩
        change coord z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        rw [original_off_axis_source_eq ν C.chart]
        exact ⟨hBall (Metric.ball_subset_closedBall ((hMemB z).mpr hzB)), hz⟩
    have hRestrEq : (volume : Measure Z).restrict Soff = (volume : Measure Z).restrict B :=
      Measure.restrict_congr_set hSoffAE
    have hContQ : ContinuousOn q Soff := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      apply continuous_induced_rng.mpr
      change Continuous (fun z : Soff => (q z.val).val)
      have hVal : (fun z : Soff => (q z.val).val) =
          fun z : Soff => C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν (coord z.val)) := by
        funext z
        have hzU₀ : c + z.val ∈ U₀ := z.property.2
        change (if h : c + z.val ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨c + z.val, h⟩ else q₀).val = _
        rw [dite_eq_left hzU₀]
        rfl
      rw [hVal]
      have hIn : Continuous (fun z : Soff => ASDGeometry.normalUniformizingCoordinates ν (coord z.val)) :=
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).comp
          ((continuous_const.add continuous_id).comp continuous_subtype_val)
      exact C.chart.chart.continuousOn.comp_continuous hIn (fun z => z.property.2.1)
    have hMeasQ : AEMeasurable q phys := by
      have h1 : AEMeasurable q ((volume : Measure Z).restrict Soff) :=
        hContQ.aemeasurable hSoffOpen.measurableSet
      rw [hRestrEq] at h1
      exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
    let e := originalComplementAdaptedChart G C.chart q₀
    have hΩsub : ΩM ⊆ e.target := by
      intro p hp
      have hpW : p.val ∈ W := hp
      rw [hWimg] at hpW
      obtain ⟨y, hyB, hyΦ⟩ := hpW
      have hyU : y ∈ U := hBall (Metric.ball_subset_closedBall hyB)
      have hyU₀ : y ∈ U₀ := ⟨hyU, by
        change Φ y ∉ range (Completion.surfaceMap disk)
        rw [hyΦ]
        exact p.property⟩
      have hNsrc : ASDGeometry.normalUniformizingCoordinates ν y ∈ e.source :=
        (Set.ext_iff.mp (original_adapted_chart_normal_cover_preimage G ν C.chart q₀) y).mpr hyU₀
      have hEqp : e (ASDGeometry.normalUniformizingCoordinates ν y) = p :=
        Subtype.ext ((original_complement_adapted_chart_value G C.chart q₀ _ hNsrc).trans hyΦ)
      exact hEqp ▸ e.map_source hNsrc
    have hMap : Measure.map q phys = μ.restrict ΩM := by
      ext T hT
      rw [Measure.map_apply_of_aemeasurable hMeasQ hT, Measure.restrict_apply hT]
      let A : Set Z := Soff ∩ q ⁻¹' T
      have hA : MeasurableSet A :=
        measurableSet_inter_preimage_of_continuousOn hSoffOpen hContQ hT
      have hSoffMemB : ∀ᵐ z ∂((volume : Measure Z).restrict B), z ∈ Soff := by
        rw [← hRestrEq]
        exact ae_restrict_mem hSoffOpen.measurableSet
      have hAE : q ⁻¹' T =ᵐ[phys] A := by
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hSoffMemB] with z hz
        exact propext ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
      let ρ₀ := OriginalASDDataToCoulombQuotient.originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
      let TΩ : Set M := T ∩ ΩM
      have hTΩ : MeasurableSet TΩ := hT.inter hΩmeas
      let F : M → ℝ≥0∞ := TΩ.indicator (fun _ => 1)
      have hF : AEMeasurable F μ := (measurable_const.indicator hTΩ).aemeasurable
      let f : Z → ℝ≥0∞ := fun y =>
        if hy : y ∈ U₀ then F (ASDAdjoint.coverPoint ν C.chart ⟨y, hy⟩) else 0
      have hfCover (y : U₀) : f y.val = F (ASDAdjoint.coverPoint ν C.chart y) := dite_eq_left y.property
      have hAind (z : Z) (hz : z ∈ Soff) :
          A.indicator (fun z => ENNReal.ofReal (ρ₀ (coord z))) z =
            ENNReal.ofReal (ρ₀ (coord z)) * f (coord z) := by
        have hzU₀ : coord z ∈ U₀ := hz.2
        have hzBall : coord z ∈ Metric.ball c r := (hMemB z).mpr hz.1
        have hqz : q z = ASDAdjoint.coverPoint ν C.chart ⟨coord z, hzU₀⟩ := dite_eq_left hzU₀
        have hqzΩ : q z ∈ ΩM := by
          rw [hqz]
          change Φ (coord z) ∈ W
          exact (hWsat (coord z) (hBall (Metric.ball_subset_closedBall hzBall))).mpr hzBall
        by_cases hzT : q z ∈ T
        · have hzA : z ∈ A := ⟨hz, hzT⟩
          have hf1 : f (coord z) = 1 := by
            dsimp only [f, F]
            rw [dite_eq_left hzU₀, ← hqz]
            exact Set.indicator_of_mem (s := TΩ) ⟨hzT, hqzΩ⟩ _
          rw [Set.indicator_of_mem hzA, hf1, mul_one]
        · have hzA : z ∉ A := fun h => hzT h.2
          have hf0 : f (coord z) = 0 := by
            dsimp only [f, F]
            rw [dite_eq_left hzU₀, ← hqz]
            exact Set.indicator_of_notMem (s := TΩ) (fun h => hzT h.1) _
          rw [Set.indicator_of_notMem hzA, hf0, mul_zero]
      have hBallEqU (y : Z) :
          (Metric.ball c r).indicator (fun y => ENNReal.ofReal (ρ₀ y) * f y) y =
            U.indicator (fun y => ENNReal.ofReal (ρ₀ y) * f y) y := by
        by_cases hyB : y ∈ Metric.ball c r
        · have hyU : y ∈ U := hBall (Metric.ball_subset_closedBall hyB)
          rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyU]
        · rw [Set.indicator_of_notMem hyB]
          by_cases hyU : y ∈ U
          · rw [Set.indicator_of_mem hyU]
            by_cases hyU₀ : y ∈ U₀
            · have hnotW : Φ y ∉ W := fun hW => hyB ((hWsat y hyU).mp hW)
              have hf0 : f y = 0 := by
                dsimp only [f, F]
                rw [dite_eq_left hyU₀]
                exact Set.indicator_of_notMem (s := TΩ) (fun h => hnotW h.2) _
              rw [hf0, mul_zero]
            · have hf0 : f y = 0 := dite_eq_right hyU₀
              rw [hf0, mul_zero]
          · rw [Set.indicator_of_notMem hyU]
      have hNative := original_cover_same_native_weighted_lintegral G ν hν S.metricData
        hGeom.metric.2.1 μ hGeom.volume s q₀ F hF
      rw [← hPin] at hNative
      calc
        phys (q ⁻¹' T) = phys A := measure_congr hAE
        _ = ∫⁻ z in A, ENNReal.ofReal (ρ z) ∂(volume.restrict B) := withDensity_apply _ hA
        _ = ∫⁻ z in A, ENNReal.ofReal (ρ₀ (coord z)) := by
            rw [Measure.restrict_restrict_of_subset (inter_subset_left.trans inter_subset_left)]
        _ = ∫⁻ z in Soff, A.indicator (fun z => ENNReal.ofReal (ρ₀ (coord z))) z := by
            rw [lintegral_indicator hA, Measure.restrict_restrict_of_subset (inter_subset_left : A ⊆ Soff)]
        _ = ∫⁻ z in Soff, ENNReal.ofReal (ρ₀ (coord z)) * f (coord z) :=
            setLIntegral_congr_fun hSoffOpen.measurableSet hAind
        _ = ∫⁻ z in B, ENNReal.ofReal (ρ₀ (coord z)) * f (coord z) := by
            rw [hRestrEq]
        _ = ∫⁻ z in coord ⁻¹' Metric.ball c r, ENNReal.ofReal (ρ₀ (coord z)) * f (coord z) := by
            rw [hPreB]
        _ = ∫⁻ y in Metric.ball c r, ENNReal.ofReal (ρ₀ y) * f y :=
            hMP.setLIntegral_comp_preimage_emb hEmb (fun y => ENNReal.ofReal (ρ₀ y) * f y) (Metric.ball c r)
        _ = ∫⁻ y in U, ENNReal.ofReal (ρ₀ y) * f y := by
            rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
              ← lintegral_indicator (ASDGeometry.uniformizingSource_isOpen G ν C.chart).measurableSet]
            exact lintegral_congr hBallEqU
        _ = ∫⁻ p in e.target, F p ∂μ := hNative f hfCover
        _ = μ TΩ := by
            dsimp only [F]
            rw [lintegral_indicator hTΩ, setLIntegral_one,
              Measure.restrict_apply hTΩ,
              Set.inter_eq_left.mpr (inter_subset_right.trans hΩsub)]
    obtain ⟨gc, hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
    obtain ⟨Kcov, hKpos, hKbnd⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact
      gc (Metric.closedBall c r) (isCompact_closedBall c r)
    have ht := same_original_normal_cover_tangent_equiv G ν S.metricData hGeom.metric s
    rw [← hPin] at ht
    let L : ℝ := (max ((4 : ℝ) * Kcov) 1) ^ S.order
    have hBasePos : 0 < max ((4 : ℝ) * Kcov) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hLpos : 0 < L := pow_pos hBasePos S.order
    refine ⟨hΩopen, hMeasQ, hMap, L, hLpos, ?_⟩
    intro k hk1 hkOrd A hA hRead
    apply eLpNorm_compare_of_map_and_pointwise (M := M) ΩM phys μ q hMeasQ hMap L hLpos
      (weight k A) (read k A) hA hRead
    have hSoffMemB : ∀ᵐ z ∂((volume : Measure Z).restrict B), z ∈ Soff := by
      rw [← hRestrEq]
      exact ae_restrict_mem hSoffOpen.measurableSet
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hSoffMemB] with z hzSoff
    have hzU₀ : c + z ∈ U₀ := hzSoff.2
    have hzQ : c + z ∈ Metric.closedBall c r := Metric.ball_subset_closedBall ((hMemB z).mpr hzSoff.1)
    let x : U₀ := ⟨c + z, hzU₀⟩
    let qx : M := ASDAdjoint.coverPoint ν C.chart x
    have hqz : q z = qx := dite_eq_left hzU₀
    rw [hqz]
    have hWeightEq : weight k A qx = CFCMetricReadout.originalTensorReadout X g qx b (A qx) := by
      ext i
      simp only [weight, CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    rw [hWeightEq]
    obtain ⟨et, het⟩ := ht x
    have hFrame (i : Fin 4) : ∃ coeff : Fin 4 → ℝ, (∀ j, |coeff j| ≤ Kcov) ∧
        (CFCMetricReadout.originalMetricONB g qx i).val =
          ∑ j : Fin 4, coeff j • ASDAdjoint.coverTangent ν C.chart x (d j) := by
      let u : Z := et.symm (CFCMetricReadout.originalMetricONB g qx i).val
      have huval : ASDAdjoint.coverTangent ν C.chart x u =
          (CFCMetricReadout.originalMetricONB g qx i).val := by
        rw [← het]
        exact et.apply_symm_apply _
      have huBnd : ‖u‖ ≤ Kcov := by
        apply hKbnd x.val hzQ u
        rw [← hgc x u u, huval]
        rw [← PhysicalTangent.norm_sq_eq_g]
        simp only [(CFCMetricReadout.originalMetricONB g qx).norm_eq_one, one_pow, le_refl]
      have huSum : u = ∑ j : Fin 4, u j • d j := by
        have hrp := ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u).symm
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, d] using hrp
      have hRep : (CFCMetricReadout.originalMetricONB g qx i).val =
          ∑ j : Fin 4, u j • ASDAdjoint.coverTangent ν C.chart x (d j) := by
        calc
          (CFCMetricReadout.originalMetricONB g qx i).val
            = ASDAdjoint.coverTangent ν C.chart x u := huval.symm
          _ = ASDAdjoint.coverTangent ν C.chart x (∑ j : Fin 4, u j • d j) := congrArg _ huSum
          _ = ∑ j : Fin 4, u j • ASDAdjoint.coverTangent ν C.chart x (d j) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [map_smul]
      refine ⟨fun j => u j, fun j => ?_, hRep⟩
      exact (Real.norm_eq_abs (u j) ▸ PiLp.norm_apply_le u j).trans huBnd
    have hNorm (w : Fin k → Fin 4) :
        ‖read k A w z‖ = ‖A qx (fun j => ASDAdjoint.coverTangent ν C.chart x (d (w j)))‖ := by
      have hr : read k A w z = frameEnd (C.unitaryFrame x)
          (A qx (fun j => ASDAdjoint.coverTangent ν C.chart x (d (w j)))) := by
        rw [frameEnd_value]
        simp only [read, dite_eq_left hzU₀]
        rfl
      rw [hr, frameEnd_norm]
    have hPt := pointwise_weightedTensor_le_sum_slots X g qx b (A qx)
      (fun j => ASDAdjoint.coverTangent ν C.chart x (d j)) (fun w => read k A w z) hNorm Kcov hKpos.le hFrame
    have hPowLe : ((4 : ℝ) * Kcov) ^ k ≤ L := by
      calc
        ((4 : ℝ) * Kcov) ^ k ≤ (max ((4 : ℝ) * Kcov) 1) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) hKpos.le) (le_max_left _ _) k
        _ ≤ (max ((4 : ℝ) * Kcov) 1) ^ S.order :=
          pow_le_pow_right₀ (le_max_right _ _) hkOrd
    have hFin := hPt.trans (mul_le_mul_of_nonneg_right hPowLe (Finset.sum_nonneg fun w _ => norm_nonneg _))
    exact le_of_fintype_norm_sum _ L (fun w => ‖read k A w z‖) hFin

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm
