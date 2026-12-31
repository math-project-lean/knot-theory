import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsHaveTheirActualCompactOpenLimits
universe u

open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest

open private originalEndMultiplication from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

def firstEquation (u : ArrowCore S) (a b : ConnCore S) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  let U : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val)
  let δ : T 1 := EndHigherCovariantJets.endFirstTensor E H S.metricData.metric
    S.nativeEnd.val U u.property.2.1
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let Gc : T 1 := fun q => (incl q).compContinuousMultilinearMap (a.val.val q)
  let Bc : T 1 := fun q => (incl q).compContinuousMultilinearMap (b.val.val q)
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  δ = (fun q => blockProduct (Mul q) (U q) (Gc q)) -
      (fun q => blockProduct (Mul q) (Bc q) (U q))

/-- Retain the original right and left multiplications.  There is no change of
frame and no complex adjoint interchanged with the inverse in this identity. -/
theorem coreArrow_firstEquation (u : ArrowCore S) (a b : ConnCore S)
    (he : coreArrow S u a b) : firstEquation S u a b := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  let U : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val)
  let δ : T 1 := EndHigherCovariantJets.endFirstTensor E H S.metricData.metric
    S.nativeEnd.val U u.property.2.1
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let Gc : T 1 := fun q => (incl q).compContinuousMultilinearMap (a.val.val q)
  let Bc : T 1 := fun q => (incl q).compContinuousMultilinearMap (b.val.val q)
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  change δ = (fun q => blockProduct (Mul q) (U q) (Gc q)) -
      (fun q => blockProduct (Mul q) (Bc q) (U q))
  funext q
  apply ContinuousMultilinearMap.ext
  intro z
  let z₀ : Fin 0 → TangentSpace (𝓡 4) q := Fin.elim0
  have h01 : Fin.append z₀ z = z := by
    funext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rfl
  have h10 : Fin.append z z₀ = z := by
    funext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rfl
  have h01' := blockProduct_append (Mul q) (U q) (Gc q) z₀ z
  have h10' := blockProduct_append (Mul q) (Bc q) (U q) z z₀
  rw [h01] at h01'
  rw [h10] at h10'
  change δ q z = blockProduct (Mul q) (U q) (Gc q) z -
    blockProduct (Mul q) (Bc q) (U q) z
  rw [h01', h10']
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply ContinuousLinearMap.ext
  intro s
  have h := he q (z 0) s
  have hz : (fun _ : Fin 1 => z 0) = z := by
    funext i
    exact congrArg z (Subsingleton.elim _ _)
  dsimp only at h
  rw [hz] at h
  exact eq_sub_of_add_eq h

open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalASDNativeGaugeActionEndJetLimits
open private measured_limit actual_end_measured_l4 ordered_product_reads split_product
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private endModelProduct CFCBlock ScalarRegionalEstimate
  actual_native_end_tensor_squared_kato actual_end_tensor_subtracts_smoothly
  same_original_scalar_regional_windows_glue original_scalar_compact_chart_estimate
  compact_finite_continuous_uniform_bound
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private compactOpen_of_joint_limit originalTotal_norm_continuous
  trivialization_local_norm_bound originalGauge_fiber_diff_bounds
  from KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
open private norm_in_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
open scoped ENNReal NNReal

private instance fourGe : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section Numeric

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {p : ℝ≥0∞}

private def Cost (μ : Measure P) (p : ℝ≥0∞) (f : ℕ → P → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, eLpNorm (f n) p μ ≤ C

private theorem Cost.finite {f : ℕ → P → ℝ} (hf : Cost μ p f) (n : ℕ) :
    MemLp (f n) p μ := by
  obtain ⟨c,hc,h⟩ := hf
  exact (h n).trans_lt (lt_top_iff_ne_top.mpr hc)

private theorem Cost.plus {f g : ℕ → P → ℝ} (hf : Cost μ p f) (hg : Cost μ p g)
    (hp : 1 ≤ p) : Cost μ p (fun n q => f n q + g n q) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,k⟩ := hg
  exact ⟨c+d,ENNReal.add_ne_top.mpr ⟨hc,hd⟩,fun n =>
    (eLpNorm_add_le (f := f n) (g := g n) hp).trans (add_le_add (h n) (k n))⟩

private theorem Cost.scale {f : ℕ → P → ℝ} (hf : Cost μ p f) (d : ℝ) :
    Cost μ p (fun n q => d * f n q) := by
  obtain ⟨c,hc,h⟩ := hf
  refine ⟨‖d‖ₑ*c,ENNReal.mul_ne_top (by finiteness) hc,?_⟩
  intro n
  change eLpNorm (d • f n) p μ ≤ _
  exact (eLpNorm_const_smul_le (c := d) (f := f n) (p := p) (μ := μ)).trans
    (mul_le_mul_right (h n) _)

private theorem Cost.dominated {f g : ℕ → P → ℝ} (hg : Cost μ p g)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hle : ∀ n q, ‖f n q‖ ≤ g n q) :
    Cost μ p f := by
  obtain ⟨c,hc,h⟩ := hg
  refine ⟨c,hc,fun n => le_trans ?_ (h n)⟩
  exact eLpNorm_mono_ae (hm n) (Eventually.of_forall (fun q =>
    (hle n q).trans (le_abs_self _)))

private theorem Cost.sq2 {f : ℕ → P → ℝ} (hf : Cost μ 4 f) :
    Cost μ 2 (fun n q => (f n q)^2) := by
  have hm := fun n => (hf.finite n).aestronglyMeasurable
  obtain ⟨c,hc,h⟩ := hf
  refine ⟨c^(2 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc,?_⟩
  intro n
  have he : (fun q => (f n q)^2) = (fun q => ‖f n q‖ ^ (2 : ℝ)) :=
    funext fun q => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  change eLpNorm (fun q => (f n q)^2) 2 μ ≤ _
  rw [he,eLpNorm_norm_rpow _ (hm n) zero_lt_two]
  have hh := ENNReal.rpow_le_rpow (h n) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at hh ⊢
  exact hh

private theorem Cost.twelfth {f : ℕ → P → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hn : ∀ n q, 0 ≤ f n q)
    (hx : Cost μ 4 (fun n q => (f n q)^2))
    (hy : Cost μ 4 (fun n q => ((f n q)^2)^2)) : Cost μ 12 f := by
  have hc : Cost μ 4 (fun n q => ‖f n q‖ ^ (3 : ℝ)) := by
    apply (hx.plus hy (by norm_num : (1:ℝ≥0∞) ≤ 4)).dominated
    · intro n
      have he : (fun q => ‖f n q‖ ^ (3 : ℝ)) = (fun q => ‖f n q‖ ^ (3 : ℕ)) :=
        funext fun q => by simpa using Real.rpow_natCast ‖f n q‖ 3
      rw [he]
      exact ((continuous_id.pow 3 : Continuous (fun x : ℝ => x^3))).comp_aestronglyMeasurable (hm n).norm
    intro n q
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n q)]
    rw [abs_of_nonneg (Real.rpow_nonneg (hn n q) _)]
    rw [show (3:ℝ) = ((3:ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg ((f n q)^2 - f n q),sq_nonneg (f n q),sq_nonneg ((f n q)^2)]
  obtain ⟨c,hct,h⟩ := hc
  refine ⟨c^(1/3:ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hct,?_⟩
  intro n
  have h₁ := h n
  rw [eLpNorm_norm_rpow _ (hm n) (by norm_num : (0:ℝ) < 3)] at h₁
  have h₂ := ENNReal.rpow_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← ENNReal.rpow_mul] at h₂
  norm_num at h₂
  exact h₂

private theorem Cost.ofLimit {X : Type*} [NormedAddCommGroup X]
    (f : ℕ → P → X) (h : measured_limit μ 4 f) : Cost μ 4 (fun n q => ‖f n q‖) := by
  obtain ⟨v,V,hv,hf⟩ := h
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
  refine ⟨ENNReal.ofReal R,ENNReal.ofReal_ne_top,?_⟩
  intro n
  have hN : ‖v n‖ ≤ R := hR (v n) (mem_range_self n)
  rw [eLpNorm_norm _ ((Lp.aestronglyMeasurable (v n)).congr (hf n)),
    ← eLpNorm_congr_ae (hf n)]
  rw [Lp.norm_def] at hN
  exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (v n))).symm.le.trans
    (ENNReal.ofReal_le_ofReal hN)

end Numeric


/-- Use the original *scalar* inequality twice. In particular no coefficient
bound or Lᵖ control above the original four measured slots is assumed. -/
private theorem boostTwice (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    ∀ A B C : ℕ → P → ℝ, Cost μ 4 A → Cost μ 4 B → Cost μ 4 C →
    (∀ n q, 0 ≤ A n q) →
    (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => (A n x)^2) ∧
      ∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => (A n x)^2) q v‖ ≤
        2 * A n q * (B n q * Real.sqrt (g.tensor q v v))) →
    (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => (B n x)^2) ∧
      ∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => (B n x)^2) q v‖ ≤
        2 * B n q * (C n q * Real.sqrt (g.tensor q v v))) →
    Cost μ 12 A := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel _
  intro g μ A B C ha hb hc ha0 hAB hBC
  have step (f h : ℕ → P → ℝ) (hf : Cost μ 2 f) (hh : Cost μ 2 h)
      (hs : ∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f n))
      (hd : ∀ n q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (f n) q v‖ ≤ h n q * Real.sqrt (g.tensor q v v)) :
      Cost μ 4 f := by
    obtain ⟨R,hR,hSob⟩ := same_original_scalar_regional_windows_glue S hGeom
      (original_scalar_compact_chart_estimate S hGeom)
    obtain ⟨M,hM,hf'⟩ := hf
    obtain ⟨N,hN,hh'⟩ := hh
    refine ⟨R*(M+N), ENNReal.mul_ne_top hR (ENNReal.add_ne_top.mpr ⟨hM,hN⟩),?_⟩
    intro n
    specialize hSob (f n) (h n)
    rw [Measure.restrict_univ] at hSob
    exact (hSob (hs n).contMDiffOn ((hf' n).trans_lt (lt_top_iff_ne_top.mpr hM))
      ((hh' n).trans_lt (lt_top_iff_ne_top.mpr hN)) (fun q _ => hd n q)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hf' n) (hh' n)) zero_le)
  let X (n : ℕ) (q : P) := (A n q)^2
  let Y (n : ℕ) (q : P) := (B n q)^2
  have key (a b d : ℝ) (hd : 0 ≤ d) : 2*a*(b*d) ≤ (a^2+b^2)*d := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a-b)]) hd
  have X₄ : Cost μ 4 X :=
    step X _ ha.sq2 (ha.sq2.plus hb.sq2 (by norm_num)) (fun n => (hAB n).1)
      (fun n q v => ((hAB n).2 q v).trans (key _ _ _ (Real.sqrt_nonneg _)))
  have Y₄ : Cost μ 4 Y :=
    step Y _ hb.sq2 (hb.sq2.plus hc.sq2 (by norm_num)) (fun n => (hBC n).1)
      (fun n q v => ((hBC n).2 q v).trans (key _ _ _ (Real.sqrt_nonneg _)))
  refine Cost.twelfth (fun n => (ha.finite n).aestronglyMeasurable) ha0 X₄ ?_
  refine step _ _ X₄.sq2 ((X₄.sq2.scale 3).plus Y₄.sq2 (by norm_num)) ?_ ?_
  · intro n
    change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (X n q)^2)
    simp only [sq]
    exact ((hAB n).1.mul (hAB n).1)
  intro n q v
  have hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (X n) q :=
    ((hAB n).1 q).mdifferentiableAt (by simp)
  let d := Real.sqrt (g.tensor q v v)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hX : 0 ≤ X n q := sq_nonneg _
  have hY : 0 ≤ Y n q := sq_nonneg _
  change ‖mvfderiv (𝓡 4) (fun x => (X n x)^2) q v‖ ≤
    (3 * (X n q)^2 + (Y n q)^2)*d
  have hdX : ‖mvfderiv (𝓡 4) (X n) q v‖ ≤ (X n q + Y n q)*d :=
    ((hAB n).2 q v).trans (key _ _ _ hd)
  simp only [sq (X n _),mvfderiv_fun_mul hs hs,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_of_nonneg hX]
  calc
    _ ≤ X n q * ((X n q + Y n q)*d) + X n q * ((X n q + Y n q)*d) :=
      add_le_add (mul_le_mul_of_nonneg_left hdX hX) (mul_le_mul_of_nonneg_left hdX hX)
    _ = (2*X n q*(X n q + Y n q))*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X n q-Y n q)]) hd


open private splitNil
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private theorem conn12 (hGeom : S.GeometryConditions) (hM : Measured S)
    (an : ℕ → ConnCore S) (a : S.Configuration)
    (ha : Tendsto (connRead S ∘ an) atTop (𝓝 a.val)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
    let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
    let Gc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((an n).val.val q)
    let read (n : ℕ) := CovariantSobolev.weightedJet ASDWeightedGauge.EndModel
      S.metricData.metric S.nativeEnd.val ASDWeightedGauge.endCoefficientBasis
      (fun _ => 1) (Gc n) 0
    (∀ n, CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (Gc n)) ∧
      Cost S.measure 12 (fun n q => ‖read n q‖) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let m := S.order
  let D := S.nativeEnd
  let T := CovariantSobolev.Tensor (n := 4) (V := V)
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let read {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) a
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let Gc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((an n).val.val q)
  have hGc (n : ℕ) : CovariantSobolev.SmoothTensor F (Gc n) :=
    (OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets
      S 1 (an n).val.val (an n).val.property.1).1
  have hm : 4 ≤ m := hGeom.order_admissible
  have hG2 (j : ℕ) (hj : j < m) : measured_limit μ 2 (fun n => read (Gc n) j) := by
    apply (same_adjoint_end_measured_slots S (fun q => (hM.1 q).2.2.2) hM.2 (fun q => (hM.1 q).1) 1
      (fun n => (an n).val.val) (fun n => (an n).val.property.1) j).mpr
    let i : Fin ((m-1)+1) := ⟨j,by omega⟩
    let graph := ASDDomains.jetMap E J S.atlas g μ A Dref 1 (m-1)
    have lim : Tendsto (fun n => (graph (an n)).ofLp i) atTop (𝓝 (a.val.ofLp i)) :=
      ((PiLp.continuous_apply 2 _ i).tendsto a.val).comp ha
    exact ⟨fun n => (graph (an n)).ofLp i,a.val.ofLp i,lim,
      fun n => ((an n).val.property.2 i).coeFn_toLp⟩
  have hG4 (j : ℕ) (hj : j+1 < m) : measured_limit μ 4 (fun n => read (Gc n) j) :=
    actual_end_measured_l4 S hGeom 1 Gc hGc j (hG2 j (by omega)) (hG2 (j+1) hj)
  refine ⟨hGc, ?_⟩
  let slot (j : ℕ) (n : ℕ) (q : P) := ‖read (Gc n) j q‖
  have hslot (j : ℕ) (hj : j+1 < m) : Cost μ 4 (slot j) := Cost.ofLimit _ (hG4 j hj)
  let val {p : ℕ} (U : T p) (q : P) := CFCMetricReadout.originalTensorReadout F g q b (U q)
  let Jat (n l : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A S.nativeEnd (Gc n) (hGc n) l
  have hJ (n l : ℕ) : CovariantSobolev.SmoothTensor F (Jat n l) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A S.nativeEnd (Gc n) (hGc n) l
  have hRead (n l : ℕ) : val (Jat n l) = read (Gc n) l := by
    funext q
    apply PiLp.ext
    intro i
    have e := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A S.nativeEnd
      (Gc n) (hGc n) l q) (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F b q
        ((Jat n l) q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g S.nativeEnd.val (Gc n) l q
          (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [e,one_mul]
  have slopes (j n : ℕ) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (slot j n q)^2) ∧
      ∀ q (v : TangentSpace (𝓡 4) q), ‖mvfderiv (𝓡 4) (fun x => (slot j n x)^2) q v‖ ≤
        2 * slot j n q * (slot (j+1) n q * Real.sqrt (g.tensor q v v)) := by
    let next := EndHigherCovariantJets.endFirstTensor E H g D.val (Jat n j) (hJ n j)
    have hn : next = Jat n (j+1) :=
      (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D (Gc n) (hGc n) j).symm
    have hk := actual_native_end_tensor_squared_kato S _ (Jat n j) (hJ n j)
    change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖val (Jat n j) q‖^2) ∧
      ∀ q (v : TangentSpace (𝓡 4) q), ‖mvfderiv (𝓡 4) (fun x => ‖val (Jat n j) x‖^2) q v‖ ≤
        2 * ‖val (Jat n j) q‖ * (‖val next q‖ * Real.sqrt (g.tensor q v v)) at hk
    have hNextRead : val next = read (Gc n) (j+1) :=
      (congrArg (fun Z : T (CovariantSobolev.tensorRank 1 (j+1)) => val Z) hn).trans (hRead n (j+1))
    rw [hNextRead,hRead n j] at hk
    exact hk
  exact boostTwice S hGeom (slot 0) (slot 1) (slot 2)
    (hslot 0 (by omega)) (hslot 1 (by omega)) (hslot 2 (by omega))
    (fun _ _ => norm_nonneg _) (slopes 0) (slopes 1)


private def physicalValue
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (a : ASDWeightedGauge.ContinuousGauge E) (q : ASDGeometry.Complement G) :
    ASDWeightedGauge.EndFiber E q := (a.map q).toContinuousLinearMap

private theorem actualGradient (hGeom : S.GeometryConditions) (hM : Measured S)
    (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S) (a c : S.Configuration)
    (hd : ∀ n, firstEquation S (un n) (an n) (bn n))
    (ha : Tendsto (connRead S ∘ an) atTop (𝓝 a.val))
    (hc : Tendsto (connRead S ∘ bn) atTop (𝓝 c.val)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let X (n : ℕ) := physicalValue S.bundle (arrowRead S (un n)).1
    ∃ h : ℕ → P → ℝ, Cost S.measure 12 h ∧ ∀ n l,
      let f := fun q => ‖X n q - X l q‖^2
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ (∀ q, ‖f q‖ ≤ 4) ∧
      ∀ q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) f q v‖ ≤
          (h n q+h l q)*Real.sqrt (g.tensor q v v) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let m := S.order
  let D := S.nativeEnd
  let T := CovariantSobolev.Tensor (n := 4) (V := V)
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let read {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) a
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let U (n : ℕ) : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor F (U n) := (un n).property.2.1
  let δ (n : ℕ) : T 1 := EndHigherCovariantJets.endFirstTensor E H g D.val (U n) (hU n)
  let Gc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((an n).val.val q)
  let Bc (n : ℕ) : T 1 := fun q => (incl q).compContinuousMultilinearMap ((bn n).val.val q)
  obtain ⟨hGc,hG⟩ := conn12 S hGeom hM an a ha
  obtain ⟨hBc,hB⟩ := conn12 S hGeom hM bn c hc
  let X (n : ℕ) := physicalValue E (arrowRead S (un n)).1
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := V) q b
  let W0 (q : P) (v : V q) : CFCBlock r 0 := WithLp.toLp 2 (fun a => CF q v a.2)
  have hNorm (q : P) (v : V q) : ‖W0 q v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show ‖v‖ = ‖CF q v‖ by rw [(CF q).norm_map],
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [W0,Fintype.sum_prod_type] <;> rfl
  have hX (n : ℕ) (q : P) : ‖X n q‖ = 1 :=
    GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H _ q
  have hU0 (n : ℕ) (q : P) : ‖read (U n) 0 q‖ = 1 := by
    have he : read (U n) 0 q = W0 q (X n q) := by
      apply PiLp.ext
      intro l
      simp only [read,CovariantSobolev.weightedJet,one_mul]
      rfl
    rw [he,hNorm,hX]
  let val {p : ℕ} (Z : T p) (q : P) := CFCMetricReadout.originalTensorReadout F g q b (Z q)
  have hval {p : ℕ} (Z : T p) (q : P) : val Z q = read Z 0 q := by
    apply PiLp.ext
    intro i
    simp only [read,CovariantSobolev.weightedJet,one_mul]
    have hj (v : Fin p → TangentSpace (𝓡 4) q) :
        CovariantSobolev.jetAt F g D.val Z 0 q v = Z q v := by
      change Z q (fun i => FiberBundle.extend (Model 4) (v i) q) = Z q v
      simp only [FiberBundle.extend_apply_self]
    rw [hj]
    rfl
  have hsub {p : ℕ} (Z W : T p) (q : P) : val (Z - W) q = val Z q - val W q :=
    map_sub (CFCMetricReadout.originalTensorReadout F g q b) (Z q) (W q)
  let L := split_product r 0 1 splitNil (endModelProduct r b)
  let R := split_product r 1 0 splitNil (endModelProduct r b)
  let d (n : ℕ) (q : P) := ‖L‖ * ‖read (Gc n) 0 q‖ + ‖R‖ * ‖read (Bc n) 0 q‖
  have hd12 : Cost μ 12 d := (hG.scale ‖L‖).plus (hB.scale ‖R‖) (by norm_num)
  have hder (n : ℕ) (q : P) : ‖val (δ n) q‖ ≤ d n q := by
    let Z : T 1 := fun q => blockProduct (originalEndMultiplication (E.Fiber q)) (U n q) (Gc n q)
    let W : T 1 := fun q => blockProduct (originalEndMultiplication (E.Fiber q)) (Bc n q) (U n q)
    have he : δ n = Z - W := hd n
    have hl := (ordered_product_reads S 0 1 (U n) (Gc n) (hU n) (hGc n)).2 0 q
    have hr := (ordered_product_reads S 1 0 (Bc n) (U n) (hBc n) (hU n)).2 0 q
    change read Z 0 q = L (read (U n) 0 q) (read (Gc n) 0 q) + 0 at hl
    change read W 0 q = R (read (Bc n) 0 q) (read (U n) 0 q) + 0 at hr
    rw [he,hsub,hval Z,hval W,hl,hr,add_zero,add_zero]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (L.le_opNorm₂ _ _).trans_eq (by rw [hU0, mul_one])
    · exact (R.le_opNorm₂ _ _).trans_eq (by rw [hU0, mul_one])
  refine ⟨_,hd12.scale 4,?_⟩
  intro n l
  obtain ⟨hs,hnext⟩ := actual_end_tensor_subtracts_smoothly S 0 (U n) (U l) (hU n) (hU l)
  have hdiff (q : P) : ‖val (U n - U l) q‖ = ‖X n q - X l q‖ := by
    have he : val (U n - U l) q = W0 q (X n q - X l q) := by
      apply PiLp.ext
      intro i
      rfl
    rw [he,hNorm]
  let f := fun q => ‖X n q - X l q‖^2
  have hf : (fun q => ‖val (U n - U l) q‖^2) = f := funext fun q => congrArg (·^2) (hdiff q)
  have hdiff2 (q : P) : ‖X n q - X l q‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [hX,hX];norm_num)
  have hk := actual_native_end_tensor_squared_kato S 0 (U n - U l) hs
  change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖val (U n - U l) q‖^2) ∧
    ∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => ‖val (U n - U l) x‖^2) q v‖ ≤
        2 * ‖val (U n - U l) q‖ *
        (‖val (EndHigherCovariantJets.endFirstTensor E H g D.val (U n - U l) hs) q‖ *
          Real.sqrt (g.tensor q v v)) at hk
  rw [hnext,hf] at hk
  refine ⟨hk.1,?_,?_⟩
  · intro q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hdiff2 q) 2).trans_eq (by norm_num)
  intro q v
  have hq := hk.2 q v
  rw [hdiff,hsub] at hq
  have hbnd : ‖val (δ n) q - val (δ l) q‖ ≤ d n q + d l q :=
    (norm_sub_le _ _).trans (add_le_add (hder n q) (hder l q))
  refine hq.trans ?_
  rw [← mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hdiff2 q]) hbnd
    (norm_nonneg _) (by norm_num)) (Real.sqrt_nonneg _)

private theorem fourDirections (T : Model 4 →L[ℝ] ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i : Fin 4, ‖T (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ≤ D) :
    ‖T‖ ≤ 4*D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  have he : (∑ i : Fin 4, v i • B i) = v := by
    simpa only [B,EuclideanSpace.basisFun_repr] using B.sum_repr v
  calc
    ‖T v‖ = ‖T (∑ i : Fin 4, v i • B i)‖ := by rw [he]
    _ ≤ ∑ _i : Fin 4, ‖v‖ * D := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

set_option pp.maxSteps 350 in
private theorem localScalarControl (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    ∀ (a : P) (R : ℝ≥0∞), R ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 a, ∀ (f h : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → (∀ z, ‖f z‖ ≤ 4) → eLpNorm h 12 μ ≤ R →
      (∀ z (v : TangentSpace (𝓡 4) z),
        ‖mvfderiv (𝓡 4) f z v‖ ≤ h z * Real.sqrt (g.tensor z v v)) →
      ‖f q - f a‖ < ε := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ a R hR ε hε
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  obtain ⟨χ,V,hχ,hc,hD,hFoot,hV,ha,hVW,hVsrc,hPlateau⟩ :=
    original_regular_point_has_chart_cutoff_inside_native_open E J a Set.univ isOpen_univ (Set.mem_univ a)
  let e := extChartAt (𝓡 4) a
  let Q := tsupport χ
  have hQ : IsCompact Q := hc
  have hQT : Q ⊆ e.target := fun z hz => (hD hz).1
  let Foot := e.source ∩ e ⁻¹' Q
  let μQ := μ.restrict Foot
  have hqMap : Measure.map e μQ = PhysicalChartL2Comparison.chartWeighted G g a Q :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hGeom.volume Q hQ hQT
  obtain ⟨lo,hi,hlo,hhi,_,hMeasureLow,hMeasureHigh⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ hQT
  rw [← hqMap,PhysicalChartL2Comparison.chartLebesgue_full_value] at hMeasureLow hMeasureHigh
  have heM : AEMeasurable e μQ :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  letI := G.ambientT2
  have hFootCompact : IsCompact Foot := by
    have heq : Foot = e.symm '' Q := by
      ext x
      constructor
      · rintro ⟨hx,hxQ⟩
        exact ⟨e x,hxQ,e.left_inv hx⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨e.map_target (hQT hz),?_⟩
        change e (e.symm z) ∈ Q
        rwa [e.right_inv (hQT hz)]
    rw [heq]
    exact hQ.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQT)
  have hQae : ∀ᵐ q ∂μQ, q ∈ Foot := ae_restrict_mem hFootCompact.measurableSet
  let e_i (i : Fin 4) : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ i
  obtain ⟨Dg,hDg,hgBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => g.tensor (e.symm x) (chartFrame a x i) (chartFrame a x i))
    (fun i => ((g.coefficients_smooth a i i).mono hQT).continuousOn)
  obtain ⟨Dχ,hDχ,hχBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun (_ : Fin 1) x => χ x) (fun _ => hχ.continuous.continuousOn)
  obtain ⟨Dc,hDc,hcBound⟩ := compact_finite_continuous_uniform_bound Q hQ
    (fun i x => fderiv ℝ χ x (e_i i))
    (fun i => ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  let D := 1+Dc+Dχ+Dχ*Real.sqrt Dg
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD0 : Dχ ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD1 : Dc ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg Dg]
  have hD2 : Dχ*Real.sqrt Dg ≤ D := by dsimp [D]; linarith
  have hQμ : μQ univ < ⊤ := by
    have h := Measure.le_iff.mp hMeasureHigh univ MeasurableSet.univ
    rw [Measure.map_apply_of_aemeasurable heM MeasurableSet.univ,
      Set.preimage_univ, Measure.smul_apply, smul_eq_mul] at h
    have hvol : (volume.restrict Q) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hQ.measure_lt_top
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
  letI : IsFiniteMeasure μQ := ⟨hQμ⟩
  let A := eLpNorm (fun _ : P => (4 : ℝ)) 12 μQ
  have hA : A ≠ ⊤ := (memLp_const (μ := μQ) (4:ℝ)).eLpNorm_ne_top
  let r := (ENNReal.ofReal lo)⁻¹
  have hr : r ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlo).ne'
  have hle : volume.restrict Q ≤ r • Measure.map e μQ := by
    refine Measure.le_iff.mpr fun s hs => ?_
    have hk := Measure.le_iff.mp hMeasureLow s hs
    simp only [Measure.smul_apply, smul_eq_mul] at hk ⊢
    calc
      _ = r * (ENNReal.ofReal lo * (volume.restrict Q) s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlo).ne'
          ENNReal.ofReal_ne_top,one_mul]
      _ ≤ _ := mul_le_mul_right hk _
  let M := r ^ (1 / (12:ℝ≥0∞)).toReal * (‖4*D‖ₑ*(A+R))
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hr)
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.mpr ⟨hA,hR⟩))
  obtain ⟨C,hC,hMor⟩ :=
    OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl.the_same_unit_ball_smooth_fields_have_their_actual_morrey_control ℝ
  have hE : ContinuousAt e a := continuousAt_extChartAt (I := 𝓡 4) a
  have hdist : Tendsto (fun q => e q - e a) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self] using hE.tendsto.sub (tendsto_const_nhds (x := e a))
  have hsmall : Tendsto (fun q => C * M.toReal * ‖e q - e a‖ ^ (2/3:ℝ)) (𝓝 a) (𝓝 0) := by
    have hh : Tendsto (fun q => ‖e q - e a‖ ^ (2/3:ℝ)) (𝓝 a)
        (𝓝 (‖(0 : Model 4)‖ ^ (2/3:ℝ))) :=
      hdist.norm.rpow_const (Or.inr (by norm_num))
    simpa only [norm_zero, Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num), mul_zero] using
      hh.const_mul (C * M.toReal)
  have hb : ∀ᶠ q in 𝓝 a, e q - e a ∈ Metric.closedBall (0 : Model 4) 1 :=
    hdist.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [hV.mem_nhds ha,hb,(tendsto_order.1 hsmall).2 ε hε] with q hq hqB hqSmall
  intro f h hSmooth hf hh hSlope
  let lift := f ∘ e.symm
  let cut : Model 4 → ℝ := fun x => χ x * lift x
  have hLift (z : Model 4) (hz : z ∈ Q) :
      ContDiffAt ℝ ∞ lift z ∧
      ∀ i : Fin 4, fderiv ℝ lift z (e_i i) =
        mvfderiv (𝓡 4) f (e.symm z) (chartFrame a z i) := by
    have hF := hSmooth (e.symm z)
    have hE := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a) z (hQT hz)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds (hQT hz))
    refine ⟨(hF.comp z hE).contDiffAt,?_⟩
    intro i
    have hd := mvfderiv_comp_apply (f := (e.symm : Model 4 → P)) (g := f) z
      (hF.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e_i i))
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hd
    exact hd
  have hCutGlobal : ContDiff ℝ ∞ cut := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Q
    · exact hχ.contDiffAt.mul (hLift x hx).1
    · have he : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      change χ y = 0 at hy
      simp [cut,hy]
  let energy (q : P) := ‖f q‖+‖h q‖
  have hDifNorm (z : Model 4) (hz : z ∈ Q) (i : Fin 4) :
      ‖fderiv ℝ cut z (e_i i)‖ ≤ D*energy (e.symm z) := by
    obtain ⟨hs,hr⟩ := hLift z hz
    have hDlift : ‖fderiv ℝ lift z (e_i i)‖ ≤ ‖h (e.symm z)‖*Real.sqrt Dg := by
      rw [hr]
      refine (hSlope (e.symm z) _).trans ?_
      have hm : Real.sqrt (g.tensor (e.symm z) (chartFrame a z i) (chartFrame a z i)) ≤ Real.sqrt Dg :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hgBound i z hz))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    change ‖fderiv ℝ (fun x => χ x * lift x) z (e_i i)‖ ≤ _
    rw [fderiv_fun_mul (hχ.differentiable (by simp)).differentiableAt (hs.differentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    calc
      _ ≤ ‖χ z‖*‖fderiv ℝ lift z (e_i i)‖ +
          ‖f (e.symm z)‖*‖fderiv ℝ χ z (e_i i)‖ := by
        simpa only [norm_mul,lift,Function.comp_apply] using norm_add_le (χ z*fderiv ℝ lift z (e_i i))
          (f (e.symm z)*fderiv ℝ χ z (e_i i))
      _ ≤ Dχ*(‖h (e.symm z)‖*Real.sqrt Dg)+‖f (e.symm z)‖*Dc := by
        gcongr
        · exact hχBound 0 z hz
        · exact hcBound i z hz
      _ ≤ D*energy (e.symm z) := by
        dsimp only [energy]
        nlinarith [mul_le_mul_of_nonneg_right hD2 (norm_nonneg (h (e.symm z))),
          mul_le_mul_of_nonneg_right hD1 (norm_nonneg (f (e.symm z)))]
  have hμh : MemLp h 12 μ := hh.trans_lt (lt_top_iff_ne_top.mpr hR)
  have hEn : eLpNorm energy 12 μQ ≤ A+R := by
    refine (eLpNorm_add_le (f := fun q => ‖f q‖) (g := fun q => ‖h q‖)
      (by norm_num : (1:ℝ≥0∞) ≤ 12)).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono_ae hSmooth.continuous.norm.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      simpa only [norm_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] using hf z
    · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rwa [eLpNorm_norm _ hμh.aestronglyMeasurable]
  let U := fderiv ℝ cut
  have hu : Continuous U := hCutGlobal.continuous_fderiv (by simp)
  have huM : eLpNorm U 12 (Measure.map e μQ) ≤ ‖4*D‖ₑ*(A+R) := by
    rw [eLpNorm_map_measure hu.aestronglyMeasurable heM]
    calc
      _ ≤ eLpNorm ((4*D) • energy) 12 μQ := by
        refine eLpNorm_mono_ae ((hu.measurable.comp_aemeasurable heM).aestronglyMeasurable) ?_
        filter_upwards [hQae] with z hz
        have hzE := fourDirections (U (e z)) (D*energy (e.symm (e z)))
          (by dsimp only [energy]; positivity) (hDifNorm (e z) hz.2)
        rw [e.left_inv hz.1] at hzE
        change ‖U (e z)‖ ≤ ‖(4*D) * energy z‖
        rw [Real.norm_of_nonneg (by dsimp only [energy]; positivity),mul_assoc]
        exact hzE
      _ ≤ _ := (eLpNorm_const_smul_le (c := 4*D) (f := energy) (p := 12) (μ := μQ)).trans
        (mul_le_mul_right hEn _)
  have huQ : eLpNorm U 12 volume ≤ M := by
    have hRestr : eLpNorm U 12 volume = eLpNorm U 12 (volume.restrict Q) := by
      have hU : U = Q.indicator U := by
        funext z
        by_cases hz : z ∈ Q
        · rw [indicator_of_mem hz]
        rw [indicator_of_notMem hz]
        have hv : cut =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport χ from hz)]
            with y hy
          change χ y = 0 at hy
          simp [cut,hy]
        exact hv.fderiv_eq.trans (by simp)
      conv_lhs => rw [hU]
      exact eLpNorm_indicator_eq_eLpNorm_restrict (f := U) (p := 12) (μ := volume) hQ.measurableSet
    rw [hRestr]
    refine (eLpNorm_mono_measure U hle).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),smul_eq_mul]
    exact mul_le_mul_right huM _
  let F : Model 4 → ℝ := fun z => cut (z + e a)
  have hF : ContDiff ℝ ∞ F := hCutGlobal.comp (contDiff_id.add contDiff_const)
  have hFbound : eLpNorm (fderiv ℝ F) 12 (volume.restrict (Metric.ball 0 1)) ≤ M := by
    have heq : fderiv ℝ F = U ∘ (fun x => x + e a) := by
      funext x
      exact fderiv_comp_add_right (𝕜 := ℝ) (f := cut) (x := x) (e a)
    rw [heq]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
      (measurePreserving_add_right (volume : Measure (Model 4)) (e a))]
    exact huQ
  have hMor' := (hMor F hF).2 (e q - e a) hqB 0 (by simp)
  have hPlate (z : P) (hz : z ∈ V) : F (e z - e a) = f z := by
    change χ (e z - e a + e a) * f (e.symm (e z - e a + e a)) = _
    rw [sub_add_cancel,hPlateau z hz,e.left_inv (hVsrc hz),one_mul]
  have haF : F 0 = f a := by simpa only [sub_self] using hPlate a ha
  rw [hPlate q hq,haF,sub_zero] at hMor'
  refine hMor'.trans_lt (lt_of_le_of_lt ?_ hqSmall)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hM hFbound) hC.le) (Real.rpow_nonneg (norm_nonneg _) _)


/-- Equicontinuity of real two-point defect functions suffices. This avoids
any fixed global frame and uses compact fibers only on a countable set. -/
private theorem denseAnchors {P : Type*} [TopologicalSpace P]
    [SecondCountableTopology P]
    {Y : P → Type*} [∀ q, NormedAddCommGroup (Y q)] [∀ q, ProperSpace (Y q)]
    (x : ℕ → ∀ q, Y q) (hx : ∀ n q, ‖x n q‖ ≤ 1)
    (hdef : ∀ a : P, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 a,
      ∀ n m, ‖‖x n q - x m q‖^2 - ‖x n a - x m a‖^2‖ < ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ y : ∀ q, Y q,
      (∀ q, Tendsto (fun n => x (f n) q) atTop (𝓝 (y q))) ∧
      ∀ q : P, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ z in 𝓝 q,
        ∀ n ≥ N, ‖x (f n) z - y z‖ < ε := by
  classical
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense P
  letI : Countable D := hD.to_subtype
  let u (n : ℕ) : ∀ z : D, Y z.val := fun z => x n z.val
  have hK := isCompact_univ_pi (fun z : D => isCompact_closedBall (0 : Y z.val) 1)
  obtain ⟨v,_,f,hf,hv⟩ := hK.tendsto_subseq (x := u) (by
    intro n z _
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx n z.val)
  have hloc (q : P) (ε : ℝ) (he : 0 < ε) :
      ∃ N : ℕ, ∀ᶠ z in 𝓝 q, ∀ n ≥ N, ∀ m ≥ N, ‖x (f n) z - x (f m) z‖ < ε := by
    have hw := hdef q (ε^2/4) (by positivity)
    obtain ⟨p,hp,hp'⟩ := (mem_closure_iff_nhds.mp (hDense q)) _ hw
    let d : D := ⟨p,hp'⟩
    have hlim : Tendsto (fun n => x (f n) p) atTop (𝓝 (v d)) :=
      ((continuous_apply d).tendsto v).comp hv
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε/2) (by positivity)
    refine ⟨N,?_⟩
    filter_upwards [hw] with z hz n hn m hm
    have h1 := hp (f n) (f m)
    have h2 := hz (f n) (f m)
    rw [Real.norm_eq_abs,abs_lt] at h1 h2
    have h3 : dist (x (f n) p) (x (f m) p) < ε/2 := hN n hn m hm
    rw [dist_eq_norm] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3.le 2
    nlinarith [h1.1,h2.2,sq_pos_of_pos he]
  have hlim (q : P) : ∃ y : Y q, Tendsto (fun n => x (f n) q) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := hloc q ε he
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact hN.self_of_nhds n hn m hm
  choose y hy using hlim
  refine ⟨f,hf,y,hy,?_⟩
  intro q ε he
  obtain ⟨N,hN⟩ := hloc q (ε/2) (by positivity)
  refine ⟨N,?_⟩
  filter_upwards [hN] with z hz n hn
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto ((tendsto_const_nhds (x := x (f n) z)).sub (hy z)).norm
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hz n hn m hm).le

private theorem localConvergence {B X : Type*} [TopologicalSpace B] [PseudoMetricSpace X]
    (u : ℕ → B → X) (v : B → X) (a : B)
    (hc : ∀ n, ContinuousAt (u n) a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ z in 𝓝 a,
      ∀ n ≥ N, dist (u n z) (v z) < ε) :
    ContinuousAt v a ∧ Tendsto (fun p : ℕ × B => u p.1 p.2) (atTop ×ˢ 𝓝 a) (𝓝 (v a)) := by
  have hv : ContinuousAt v a := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    have h0 := hN.self_of_nhds N le_rfl
    have h1 := Metric.tendsto_nhds.mp (hc N).tendsto (ε/3) (by positivity)
    filter_upwards [hN,h1] with z hz hz'
    have hh := hz N le_rfl
    rw [dist_comm] at hh
    exact (dist_triangle (v z) (u N z) (v a)).trans_lt
      (by linarith [dist_triangle (u N z) (u N a) (v a)])
  refine ⟨hv, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  have h1 := Metric.tendsto_nhds.mp hv.tendsto (ε/2) (by positivity)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop N),
    tendsto_snd.eventually (hN.and h1)] with z hn hz
  exact (dist_triangle (u z.1 z.2) (v z.2) (v a)).trans_lt
    (by linarith [hz.1 z.1 hn, hz.2])

private theorem totalFromLocal {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (φ : ℕ → ∀ q : ASDGeometry.Complement G, E.Fiber q → E.Fiber q)
    (ψ : ∀ q : ASDGeometry.Complement G, E.Fiber q → E.Fiber q)
    (F : ℕ → C(ASDWeightedGauge.OriginalTotal E, ASDWeightedGauge.OriginalTotal E))
    (hF : ∀ n z, F n z = ⟨z.proj,φ n z.proj z.snd⟩)
    (hDiff : ∀ q : ASDGeometry.Complement G, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ᶠ z in 𝓝 q, ∀ n ≥ N, ∀ ξ : E.Fiber z, ‖φ n z ξ - ψ z ξ‖ ≤ ε * ‖ξ‖) :
    let B := ASDWeightedGauge.OriginalTotal E
    let Y := fun z : B => (⟨z.proj,ψ z.proj z.snd⟩ : B)
    Continuous Y ∧ ∀ x : B, Tendsto (fun p : ℕ × B => F p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (Y x)) := by
  intro B Y
  have hProj : Continuous (fun z : B => z.proj) :=
    FiberBundle.continuous_proj SU2Model E.Fiber
  suffices ∀ x : B, ContinuousAt Y x ∧ Tendsto (fun p : ℕ × B => F p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (Y x)) from
    ⟨continuous_iff_continuousAt.mpr (fun x => (this x).1), fun x => (this x).2⟩
  intro x
  let e := trivializationAt SU2Model E.Fiber x.proj
  have hx : x.proj ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber x.proj
  have hy : Y x ∈ e.source := by rw [e.mem_source]; exact hx
  obtain ⟨C,hC,hLocal⟩ :=
    trivialization_local_norm_bound e (originalTotal_norm_continuous E)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) (by simp) x.proj hx
  let u (n : ℕ) (z : B) := (e (F n z)).2
  let v (z : B) := (e (Y z)).2
  have hu (n : ℕ) : ContinuousAt (u n) x := by
    have hz : F n x ∈ e.source := by rw [e.mem_source,hF]; exact hx
    exact (e.continuousAt hz).snd.comp (F n).continuous.continuousAt
  have h (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ᶠ z in 𝓝 x, ∀ n ≥ N, dist (u n z) (v z) < ε := by
    let R := ‖x.snd‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hZ : ∀ᶠ z : B in 𝓝 x, ‖z.snd‖ < R :=
      (originalTotal_norm_continuous E).continuousAt
        ((isOpen_Iio (a := R)).mem_nhds (show ‖x.snd‖ < R by dsimp [R]; linarith))
    let d := ε / (2*C*R)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨N,hN⟩ := hDiff x.proj d hd
    refine ⟨N,?_⟩
    filter_upwards [hProj.continuousAt.eventually (hLocal.and hN),hZ] with z hz hRz n hn
    obtain ⟨⟨hBase,hTriv⟩,hdiff⟩ := hz
    have hSub : u n z - v z =
        e.continuousLinearMapAt ℂ z.proj (φ n z.proj z.snd - ψ z.proj z.snd) := by
      dsimp only [u,v,Y]
      rw [hF,map_sub,e.continuousLinearMapAt_apply_of_mem ℂ hBase,
        e.continuousLinearMapAt_apply_of_mem ℂ hBase]
    rw [dist_eq_norm,hSub]
    calc
      _ ≤ C * ‖φ n z.proj z.snd - ψ z.proj z.snd‖ := hTriv _
      _ ≤ C * (d*‖z.snd‖) := mul_le_mul_of_nonneg_left (hdiff n hn z.snd) hC.le
      _ ≤ C * (d*R) := by gcongr
      _ = ε/2 := by dsimp [d]; field_simp
      _ < _ := half_lt_self he
  obtain ⟨hv,hjoint⟩ := localConvergence u v x hu h
  refine ⟨(e.tendsto_nhds_iff hy).mpr ⟨hProj.continuousAt.tendsto,hv.tendsto⟩,
    (e.tendsto_nhds_iff hy).mpr ⟨?_,hjoint⟩⟩
  have hz : (fun p : ℕ × B => (F p.1 p.2).proj) = fun p => p.2.proj := by
    funext p
    rw [hF]
  change Tendsto (fun p : ℕ × B => (F p.1 p.2).proj) (atTop ×ˢ 𝓝 x) (𝓝 x.proj)
  rw [hz]
  exact hProj.continuousAt.tendsto.comp tendsto_snd

private theorem liftLimits
    (gn : ℕ → ASDWeightedGauge.ContinuousGauge S.bundle)
    (y : ∀ q, ASDWeightedGauge.EndFiber S.bundle q)
    (hy : ∀ q, Tendsto (fun n => physicalValue S.bundle (gn n) q) atTop (𝓝 (y q)))
    (hloc : ∀ q : ASDGeometry.Complement S.completion, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ᶠ z in 𝓝 q, ∀ n ≥ N, ‖physicalValue S.bundle (gn n) z - y z‖ < ε) :
    ∃ g : ASDWeightedGauge.ContinuousGauge S.bundle, Tendsto gn atTop (𝓝 g) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let Y := ASDWeightedGauge.EndFiber E
  let X := ASDWeightedGauge.EndModel
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let Gauge := ASDWeightedGauge.ContinuousGauge E
  let L (q : M) := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (y q)
  have hL (q : M) (v : E.Fiber q) :
      Tendsto (fun n => (gn n).map q v) atTop (𝓝 (L q v)) := by
    let R := ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)
    have ho : Tendsto (fun n => ((gn n).map q).toContinuousLinearMap) atTop (𝓝 (L q)) :=
      (R.continuous.tendsto _).comp (hy q)
    exact ((ContinuousLinearMap.apply ℂ (E.Fiber q) v).continuous.tendsto _).comp ho
  have hHerm (q : M) (v w : E.Fiber q) : inner ℂ (L q v) (L q w) = inner ℂ v w := by
    have ht : Tendsto (fun n => inner ℂ ((gn n).map q v) ((gn n).map q w))
        atTop (𝓝 (inner ℂ (L q v) (L q w))) := (hL q v).inner (hL q w)
    exact tendsto_nhds_unique ht
      (tendsto_const_nhds.congr fun n => ((gn n).hermitian q v w).symm)
  have hNorm (q : M) (v : E.Fiber q) : ‖L q v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),hHerm]
  let I (q : M) : E.Fiber q →ₗᵢ[ℂ] E.Fiber q := ⟨(L q).toLinearMap,hNorm q⟩
  let T (q : M) : E.Fiber q ≃ₗᵢ[ℂ] E.Fiber q := LinearIsometryEquiv.ofSurjective (I q)
    (LinearMap.injective_iff_surjective.mp (I q).injective)
  let B (q : M) := (T q).toContinuousLinearEquiv
  have hDet (q : M) (v w : E.Fiber q) : E.Determinant q (B q v) (B q w) = E.Determinant q v w := by
    let D := E.bundle.determinant q.val
    have ht : Tendsto (fun n => (![(gn n).map q v,(gn n).map q w] : Fin 2 → E.Fiber q))
        atTop (𝓝 ![L q v,L q w]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact hL q v
      · exact hL q w
    have hcont : Continuous D := D.cont
    have hd := (hcont.tendsto _).comp ht
    exact tendsto_nhds_unique hd
      (tendsto_const_nhds.congr fun n => ((gn n).determinant q v w).symm)
  let frame (q : M) := trivializationAt X Y q
  let value := physicalValue E
  let Cop : ℝ := ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap‖
  have hCop : 0 ≤ Cop :=
    norm_nonneg (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap
  let readAt (q : M) (h : Gauge) : X := (frame q).continuousLinearMapAt ℝ q (value h q)
  have hDiff (n m : ℕ) (q : M) (v : E.Fiber q) :
      ‖(gn n).map q v - (gn m).map q v‖ ≤ Cop * ‖value (gn n) q - value (gn m) q‖ * ‖v‖ := by
    have hq : q ∈ (frame q).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt X Y q
    let e := (frame q).continuousLinearEquivAt ℝ q hq
    have hRead (h : Gauge) : readAt q h = e (value h q) := by
      have hL := (frame q).coe_continuousLinearEquivAt_eq' (R := ℝ) hq
      change (frame q).continuousLinearMapAt ℝ q (value h q) = _
      rw [← hL]
      rfl
    let U := H.unitaryFrame q q hq
    have hFrame (T : Y q) : ‖e T‖ = ‖T‖ := by
      apply norm_in_unitary_frame U T (e T)
      change ASDAdjoint.FrobeniusEnd.toEnd SU2Model
        ((frame q).continuousLinearEquivAt ℝ q hq T) = _
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
      exact H.frame_conjugation q q hq T
    have h₀ := (originalGauge_fiber_diff_bounds S q q hq (gn n) (gn m) v).1
    change _ ≤ Cop * ‖readAt q (gn n) - readAt q (gn m)‖ * ‖v‖ at h₀
    rw [hRead, hRead, ← map_sub, hFrame] at h₀
    exact h₀
  have hA (n : ℕ) (q : M) (v : E.Fiber q) :
      ‖(gn n).map q v - B q v‖ ≤ Cop * ‖value (gn n) q - y q‖ * ‖v‖ := by
    exact le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := (gn n).map q v)).sub (hL q v)).norm
      ((((tendsto_const_nhds (x := value (gn n) q)).sub (hy q)).norm.const_mul Cop).mul_const ‖v‖)
      (Eventually.of_forall fun m => hDiff n m q v)
  have hB (n : ℕ) (q : M) (v : E.Fiber q) :
      ‖((gn n).map q).symm v - (B q).symm v‖ ≤ Cop * ‖value (gn n) q - y q‖ * ‖v‖ := by
    let w := (B q).symm v
    have hw : ‖w‖ = ‖v‖ := (T q).symm.norm_map v
    have hi (ξ : E.Fiber q) : ‖(gn n).map q ξ‖ = ‖ξ‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re ((gn n).hermitian q ξ ξ)
    calc
      _ = ‖(gn n).map q (((gn n).map q).symm v - w)‖ := (hi _).symm
      _ = ‖(gn n).map q w - B q w‖ := by
        rw [map_sub,ContinuousLinearEquiv.apply_symm_apply,norm_sub_rev]
        simp only [w,ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ _ := (hA n q w).trans_eq (by rw [hw])
  have hSmall (q : M) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ᶠ z in 𝓝 q, ∀ n ≥ N, Cop * ‖value (gn n) z - y z‖ ≤ ε := by
    have hp : 0 < Cop+1 := by positivity
    obtain ⟨N,hN⟩ := hloc q (ε/(Cop+1)) (div_pos hε hp)
    refine ⟨N,?_⟩
    filter_upwards [hN] with z hz n hn
    have hh : ‖value (gn n) z - y z‖ * (Cop+1) < ε := (lt_div_iff₀ hp).mp (hz n hn)
    nlinarith [norm_nonneg (value (gn n) z - y z)]
  obtain ⟨hc,hf⟩ := totalFromLocal E (fun n q v => (gn n).map q v) (fun q v => B q v)
    (fun n => ASDWeightedGauge.ContinuousGauge.forward E (gn n)) (fun _ _ => rfl) (by
      intro q ε he
      obtain ⟨N,hN⟩ := hSmall q ε he
      refine ⟨N,?_⟩
      filter_upwards [hN] with z hz n hn v
      exact (hA n z v).trans (mul_le_mul_of_nonneg_right (hz n hn) (norm_nonneg _)))
  obtain ⟨hi,hb⟩ := totalFromLocal E (fun n q v => ((gn n).map q).symm v)
    (fun q v => (B q).symm v)
    (fun n => ASDWeightedGauge.ContinuousGauge.backward E (gn n)) (fun _ _ => rfl) (by
      intro q ε he
      obtain ⟨N,hN⟩ := hSmall q ε he
      refine ⟨N,?_⟩
      filter_upwards [hN] with z hz n hn v
      exact (hB n z v).trans (mul_le_mul_of_nonneg_right (hz n hn) (norm_nonneg _)))
  let u : Gauge := ⟨B,hHerm,hDet,hc,hi⟩
  refine ⟨u,?_⟩
  let evalPair := fun h : Gauge =>
    (ASDWeightedGauge.ContinuousGauge.forward E h, ASDWeightedGauge.ContinuousGauge.backward E h)
  have hInd : Topology.IsInducing evalPair := ⟨rfl⟩
  apply hInd.tendsto_nhds_iff.mpr
  exact (compactOpen_of_joint_limit (fun n => ASDWeightedGauge.ContinuousGauge.forward E (gn n))
    (ASDWeightedGauge.ContinuousGauge.forward E u) hf).prodMk_nhds
    (compactOpen_of_joint_limit (fun n => ASDWeightedGauge.ContinuousGauge.backward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.backward E u) hb)


/-- The order-zero component of the actual gauge extraction problem.
No compactness of the gauge sequence and no estimate beyond the original
smooth-arrow equation and strong convergence of the two jets is assumed. -/
theorem the_same_original_smooth_arrows_have_their_actual_compact_open_subsequence :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S) (a b : S.Configuration),
    (∀ n, coreArrow S (un n) (an n) (bn n)) →
    Tendsto (connRead S ∘ an) atTop (𝓝 a.val) →
    Tendsto (connRead S ∘ bn) atTop (𝓝 b.val) →
    (∀ n, firstEquation S (un n) (an n) (bn n)) ∧
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ g : ASDWeightedGauge.ContinuousGauge S.bundle,
        Tendsto (fun n => (arrowRead S (un (f n))).1) atTop (𝓝 g) := by
  classical
  intro K disk ν omega S hGeom hM un an bn a b he ha hb
  have hd (n : ℕ) : firstEquation S (un n) (an n) (bn n) :=
    coreArrow_firstEquation S _ _ _ (he n)
  refine ⟨hd,?_⟩
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel _
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : ∀ q : P, ProperSpace (ASDWeightedGauge.EndFiber E q) :=
    fun q => FiniteDimensional.proper ℂ _
  let X (n : ℕ) := physicalValue E (arrowRead S (un n)).1
  have hx (n : ℕ) (q : P) : ‖X n q‖ ≤ 1 :=
    (GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H (arrowRead S (un n)).1 q).le
  obtain ⟨h,⟨R,hR,hCost⟩,hp⟩ := actualGradient S hGeom hM un an bn a b hd ha hb
  have hdef (a : P) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ q in 𝓝 a,
      ∀ n m, ‖‖X n q - X m q‖^2 - ‖X n a - X m a‖^2‖ < ε := by
    filter_upwards [localScalarControl S hGeom a (R+R) (ENNReal.add_ne_top.mpr ⟨hR,hR⟩)
      ε hε] with q hq n m
    obtain ⟨hs,hbnd,hdv⟩ := hp n m
    exact hq _ (h n + h m) hs hbnd ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add (hCost n) (hCost m))) hdv
  obtain ⟨f,hf,y,hy,hloc⟩ := denseAnchors X hx hdef
  exact ⟨f,hf,liftLimits S (fun n => (arrowRead S (un (f n))).1) y hy hloc⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsHaveTheirActualCompactOpenLimits
