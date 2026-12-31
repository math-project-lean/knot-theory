import KnotHolonomy.ProofExecution20261113.OriginalOneLateCentralStripProducesBothActualLinearStaircases
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedScalarPairsControlTheActualCompletedSupremum
import KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open ASDWeightedGauge CovariantSobolev
open private Section0 Smooth0 Block R from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private gauge from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private unit0 from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
open private scalar limits_unit limits_fixed_core from
  KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
open private native_end_subtract_reads actual_end_measured_l4 from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private same_original_scalar_regional_windows_glue
  original_scalar_compact_chart_estimate actual_native_end_tensor_squared_kato from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private locally_constant_has_zero_positive_read from
  KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative
open private originalMetricVolume_continuousBound_everywhere from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open scoped NNReal InnerProductSpace

open private scalar_germ_mvfderiv from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

namespace KnotHolonomy.ProofExecution20261113.OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private theorem physical_scalar_test (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f h : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
      MemLp f 2 S.measure → MemLp h 2 S.measure →
      (∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
        ‖mvfderiv (𝓡 4) f q v‖ ≤ h q * Real.sqrt (S.metricData.metric.tensor q v v)) →
      eLpNorm f 4 S.measure ≤ C * (eLpNorm f 2 S.measure + eLpNorm h 2 S.measure) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  obtain ⟨C,hC,htest⟩ := same_original_scalar_regional_windows_glue S hG
    (original_scalar_compact_chart_estimate S hG)
  refine ⟨C,hC,?_⟩
  intro f h hf hf₂ hh₂ hd
  simp only [Measure.restrict_univ] at htest
  exact htest f h hf.contMDiffOn hf₂ hh₂ (fun p _ v => hd p v)

/-- The recursive smooth tensor at slot j has the actual preferred read R;
taking one native derivative appends the next slot without a rank change
at the level of the original section. -/
private theorem slot_square (x : Section0 S) (hx : Smooth0 S x) (j : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let a := fun i q => ‖R S x i q‖
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a j q ^ 2) ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun p => a j p ^ 2) q v‖ ≤
        2 * a j q * (a (j+1) q * Real.sqrt (S.metricData.metric.tensor q v v)) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let b := endCoefficientBasis
  let T := CovariantSobolev.Tensor (n := 4) (V := EndFiber E)
  let J (r : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D x hx r
  have hJ (r : ℕ) : SmoothTensor EndModel (J r) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D x hx r
  let read {k : ℕ} (W : T k) (q : P) :=
    CFCMetricReadout.originalTensorReadout EndModel g q b (W q)
  have he (r : ℕ) : read (J r) = R S x r := by
    funext q
    apply PiLp.ext
    intro i
    have e := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D x hx r q)
      (fun l => metricFrame g q (i.1 l))
    change metricFiberCoefficient EndModel b q
        (J r q (fun l => metricFrame g q (i.1 l))) i.2 =
      1 * metricFiberCoefficient EndModel b q
        (jetAt EndModel g D.val x r q (fun l => metricFrame g q (i.1 l))) i.2
    unfold J
    rw [e,one_mul]
  let U := EndHigherCovariantJets.endFirstTensor E H g D.val (J j) (hJ j)
  have hU : U = J (j+1) :=
    (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D x hx j).symm
  have h := actual_native_end_tensor_squared_kato S _ (J j) (hJ j)
  change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖read (J j) q‖ ^ 2) ∧
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (fun p => ‖read (J j) p‖ ^ 2) q v‖ ≤
          2 * ‖read (J j) q‖ * (‖read U q‖ * Real.sqrt (g.tensor q v v)) at h
  simp only [hU,he] at h
  exact h

private theorem square_four_implies_eight.{v} {P : Type u} {V : Type v} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P} {f : P → V}
    (hm : AEStronglyMeasurable f μ)
    (h : eLpNorm (fun q => ‖f q‖ ^ 2) 4 μ < ⊤) :
    MemLp (fun q => ‖f q‖) 8 μ := by
  have he := eLpNorm_norm_rpow (p := (4 : ℝ≥0∞)) f hm (show (0 : ℝ) < 2 by norm_num)
  have hnum : (4 : ℝ≥0∞) * ENNReal.ofReal 2 = 8 := by norm_num
  have hpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
  rw [hnum] at he
  simp only [hpow] at he
  rw [he] at h
  exact (show MemLp f 8 μ from (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp h).norm

private theorem first_read_eight (hG : S.GeometryConditions) (hM : Measured S) (k : ArrowCore S) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (fun q => ‖R S (gauge S k.val) 1 q‖) 8 S.measure := by
  let P := ASDGeometry.Complement S.completion
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩
  let x := gauge S k.val
  let a (j : ℕ) (q : P) := ‖R S x j q‖
  have hx := limits_fixed_core S hG hM k
  have four (j : ℕ) (hj : 0 < j) (hj' : j < 4) : MemLp (R S x j) 4 S.measure := by
    obtain ⟨v,_,_,hv⟩ := actual_end_measured_l4 S hG 0 (fun _ => x) hx.1 j
      (hx.2.2 j hj hj'.le) (hx.2.2 (j+1) (by omega) hj')
    exact (Lp.memLp (v 0)).ae_eq (hv 0)
  have h₁ := four 1 (by decide) (by decide)
  have h₂ := four 2 (by decide) (by decide)
  have hf : MemLp (fun q => a 1 q ^ 2) 2 S.measure := by
    simp only [sq]
    exact h₁.norm.fun_mul h₁.norm
  have hb : MemLp (fun q => 2 * a 1 q * a 2 q) 2 S.measure :=
    (h₁.norm.const_mul 2).fun_mul h₂.norm
  obtain ⟨C,hC,hS⟩ := physical_scalar_test S hG
  obtain ⟨hs,hd⟩ := slot_square S x k.property.2.1 1
  apply square_four_implies_eight h₁.aestronglyMeasurable
  refine (hS _ _ hs hf hb ?_).trans_lt ?_
  · intro q v
    simpa only [mul_assoc] using hd q v
  · exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top,hb.eLpNorm_lt_top⟩)

private theorem zero_read_norm (x : Section0 S) (q : ASDGeometry.Complement S.completion) :
    ‖R S x 0 q‖ = ‖x q 0‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let CF := CFCMetricReadout.originalFiberIsometry EndModel (V := EndFiber E) q endCoefficientBasis
  let z := x q 0
  let W : Block 0 := WithLp.toLp 2 (fun i => CF z i.2)
  have hw : R S x 0 q = W := by
    apply PiLp.ext
    intro i
    let v := fun a : Fin (tensorRank 0 0) =>
      FiberBundle.extend (Model 4) (metricFrame S.metricData.metric q (i.1 a)) q
    have hv : v = (0 : Fin (tensorRank 0 0) → TangentSpace (𝓡 4) q) :=
      funext fun a => Fin.elim0 a
    change 1 * metricFiberCoefficient EndModel endCoefficientBasis q (x q v) i.2 = CF z i.2
    exact (one_mul _).trans (congrArg (fun w => metricFiberCoefficient EndModel endCoefficientBasis q (x q w) i.2) hv)
  rw [hw]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show ‖x q 0‖ = ‖CF z‖ from (CF.norm_map z).symm,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [W,Fintype.sum_prod_type,tensorRank]

private abbrev score (k : ArrowCore S) (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖gauge S k.val q 0 - unit0 S q 0‖^2

private theorem score_control (hG : S.GeometryConditions) (hM : Measured S) (k : ArrowCore S) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (score S k) ∧
    ∃ h : P → ℝ, (∀ q, 0 ≤ h q) ∧ MemLp h 2 S.measure ∧ MemLp h 8 S.measure ∧
    ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
      ‖mvfderiv (𝓡 4) (score S k) q v‖ ≤ h q * Real.sqrt (S.metricData.metric.tensor q v v) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let x := gauge S k.val
  let I := unit0 S
  have hI : Smooth0 S I := (limits_unit S hG hM k).1 0
  have hi (q : P) : R S I 1 q = 0 := by
    have he : scalar S (fun _ => 1) = I := funext fun q => one_smul ℝ (unit0 S q)
    rw [← he]
    exact locally_constant_has_zero_positive_read S hI _ contMDiff_const 1
      (by decide) q 1 (Eventually.of_forall fun _ => rfl)
  obtain ⟨hs,he⟩ := native_end_subtract_reads S 0 x I k.property.2.1 hI
  obtain ⟨hsm,hd⟩ := slot_square S (x-I) hs 0
  have h₀ (q : P) : ‖R S (x-I) 0 q‖ = ‖x q 0 - I q 0‖ := zero_read_norm S _ _
  have h₁ (q : P) : R S (x-I) 1 q = R S x 1 q := by
    have hsub : R S (x-I) 1 q = R S x 1 q - R S I 1 q := he 1 q
    rw [hsub,hi,sub_zero]
  simp only [h₀,h₁] at hsm hd
  have h2 : MemLp (R S x 1) 2 S.measure :=
    k.property.2.2 ⟨0,lt_of_lt_of_le (by decide : 0 < 4) hG.order_admissible⟩
  refine ⟨hsm,fun q => 4 * ‖R S x 1 q‖,fun _ => by positivity,
    h2.norm.const_mul 4,(first_read_eight S hG hM k).const_mul 4,?_⟩
  intro q v
  have hq : ‖x q 0 - I q 0‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    change ‖x q 0‖ + ‖I q 0‖ ≤ _
    rw [show ‖x q 0‖ = 1 from GaugeZeroJetCompactLimit.gauge_frobenius_norm_one S.bundle
        S.endGeometry (ContinuousGauge.ofSmooth S.bundle k.val) q,
      show ‖I q 0‖ = 1 from GaugeZeroJetCompactLimit.gauge_frobenius_norm_one S.bundle
        S.endGeometry (ContinuousGauge.identity S.bundle) q]
    norm_num
  refine (hd q v).trans ?_
  rw [mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem of_eighth {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (ENNReal.ofReal (t^8)) ^ ((d : ℝ)/8) = ENNReal.ofReal (t^d) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul ht]
  rw [show ((8 : ℕ) : ℝ) * ((d:ℝ)/8) = (d:ℝ) by push_cast; ring,Real.rpow_natCast]

section Measure

variable {P : Type u} [MeasurableSpace P] (μ : Measure P)

/-- A sufficiently small physical set supports both a small second norm
and a small eighth norm for any fixed constant W. -/
private theorem sparse_extent (W : ℝ) (hW : 0 ≤ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Z : Set P, MeasurableSet Z → μ Z ≤ ENNReal.ofReal ε →
      eLpNorm (Z.indicator fun _ => W) 2 μ ≤ 1 ∧
      eLpNorm (Z.indicator fun _ => W) 8 μ ≤ 1/2 := by
  let r : ℝ := 1 / (2*(W+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hwr : W * r ≤ 1/2 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨r^8,by positivity,?_⟩
  intro Z hz he
  have hsmall : ENNReal.ofReal W * ENNReal.ofReal r ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul hW]
    refine (ENNReal.ofReal_le_ofReal hwr).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h₈ : μ Z ^ (1/8 : ℝ) ≤ ENNReal.ofReal r := by
    refine (ENNReal.rpow_le_rpow he (by norm_num)).trans_eq ?_
    simpa only [Nat.cast_one,pow_one] using of_eighth hr.le 1
  have h₂ : μ Z ^ (1/2 : ℝ) ≤ ENNReal.ofReal r := by
    refine (ENNReal.rpow_le_rpow he (by norm_num)).trans ?_
    have h := of_eighth hr.le 4
    rw [show (1/2 : ℝ) = ((4:ℕ):ℝ)/8 by norm_num,h]
    exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one hr.le hr' (by decide))
  have hw : ‖W‖ₑ = ENNReal.ofReal W := Real.enorm_eq_ofReal hW
  constructor
  · rw [eLpNorm_indicator_const hz.nullMeasurableSet (by norm_num) (by norm_num),hw,
      show (2:ℝ≥0∞).toReal = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left h₂ bot_le).trans (hsmall.trans (by norm_num))
  · rw [eLpNorm_indicator_const hz.nullMeasurableSet (by norm_num) (by norm_num),hw,
      show (8:ℝ≥0∞).toReal = 8 by norm_num]
    exact (mul_le_mul_of_nonneg_left h₈ bot_le).trans hsmall

private theorem one_small_cell {m : ℕ} (Z : Fin m → Set P) (V : Set P)
    (hm : ∀ i, MeasurableSet (Z i)) (hs : ∀ i, Z i ⊆ V)
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (Z i) (Z j))
    (hf : μ V ≠ ⊤) (ε : ℝ) (hε : μ.real V < m * ε) :
    ∃ i, μ (Z i) ≤ ENNReal.ofReal ε := by
  classical
  have hne (i : Fin m) : μ (Z i) ≠ ⊤ := measure_ne_top_of_subset (hs i) hf
  have ex : ∃ i, μ.real (Z i) ≤ ε := by
    by_contra! h
    apply hε.not_ge
    calc
      (m:ℝ) * ε = ∑ _ : Fin m, ε := by simp
      _ ≤ ∑ i : Fin m, μ.real (Z i) := Finset.sum_le_sum fun i _ => (h i).le
      _ = μ.real (⋃ i, Z i) := (measureReal_iUnion_fintype hd hm hne).symm
      _ ≤ μ.real V := measureReal_mono (iUnion_subset hs) hf
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,(ofReal_measureReal (hne i)).symm.le.trans (ENNReal.ofReal_le_ofReal hi)⟩

/-- Select a single common late height for all the scalar cells. The
density already includes the arbitrarily large, but fixed, spatial factor. -/
private theorem one_late_tail (t : P → ℝ) (ht : Measurable t)
    (g : P → ℝ) (hg : MemLp g 8 μ) (A : ℝ) :
    ∃ N : ℝ, A ≤ N ∧ ∀ Z : Set P, MeasurableSet Z → (∀ p ∈ Z, N ≤ t p) →
      eLpNorm (Z.indicator g) 8 μ ≤ 1/2 := by
  let E (n : ℕ) := {p : P | (n:ℝ) ≤ t p}
  let w := fun p => ‖g p‖ₑ ^ (8 : ℝ≥0∞).toReal
  let ξ := μ.withDensity w
  have hξ : ξ Set.univ < ⊤ := by
    change μ.withDensity w Set.univ < ⊤
    rw [withDensity_apply w MeasurableSet.univ,Measure.restrict_univ]
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hg.eLpNorm_lt_top
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const ht
  have hempty : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨n,hn⟩ := exists_nat_gt (t p)
    exact hn.not_ge (mem_iInter.mp hp n)
  have hanti : Antitone E := fun i j hij p hp =>
    (show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij).trans (show (j : ℝ) ≤ t p from hp)
  have hlim := tendsto_measure_iInter_atTop (μ := ξ) (s := E)
    (fun n => (hE n).nullMeasurableSet) hanti
    ⟨0,measure_ne_top_of_subset (subset_univ _) hξ.ne⟩
  rw [hempty,measure_empty] at hlim
  have ha := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  have hv := hlim.eventually (gt_mem_nhds
    (show (0:ℝ≥0∞) < ENNReal.ofReal ((1/2 : ℝ)^8) by positivity))
  obtain ⟨n,hn,hn'⟩ := (ha.and hv).exists
  refine ⟨n,hn,?_⟩
  intro Z hz hs
  have hsmall : ξ Z ≤ ENNReal.ofReal ((1/2 : ℝ)^8) :=
    (measure_mono (μ := ξ) (show Z ⊆ E n from hs)).trans (le_of_lt hn')
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hz,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable.restrict,
    ← withDensity_apply w hz]
  refine (ENNReal.rpow_le_rpow hsmall (by positivity)).trans ?_
  have h := of_eighth (show (0:ℝ) ≤ 1/2 by norm_num) 1
  rw [show (8:ℝ≥0∞).toReal = 8 by norm_num]
  refine le_trans (b := ENNReal.ofReal (1/2)) ?_ ?_
  · simpa only [Nat.cast_one,pow_one] using h.le
  · rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end Measure

private def rescale (η : ℝ → ℝ) (a b x : ℝ) := η (a * (x-b))

private theorem rescale_smooth {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (a b : ℝ) :
    ContDiff ℝ ∞ (rescale η a b) :=
  hη.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem rescale_derivative {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {K : ℝ}
    (hk : ∀ t, ‖deriv η t‖ ≤ K) (a b : ℝ) (ha : 0 ≤ a) (t : ℝ) :
    ‖deriv (rescale η a b) t‖ ≤ K * a := by
  have h : HasDerivAt (fun x : ℝ => a * (x-b)) a t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const b).const_mul a
  have hd := ((hη.differentiable (by simp) _).hasDerivAt.comp t h).deriv
  change deriv (rescale η a b) t = _ at hd
  rw [hd,norm_mul,Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (hk _) ha

section Chain

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]

omit [IsManifold (𝓡 4) ∞ P] in
private theorem rescale_bound {f : P → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {K : ℝ} (hk : ∀ t, ‖deriv η t‖ ≤ K)
    (a b : ℝ) (ha : 0 ≤ a) (q : P) (v : TangentSpace (𝓡 4) q) :
    ‖mvfderiv (𝓡 4) (rescale η a b ∘ f) q v‖ ≤
      K * a * ‖mvfderiv (𝓡 4) f q v‖ := by
  have hd := ((rescale_smooth hη a b).differentiable (by simp) (f q)).hasDerivAt
  have h := (hd.hasFDerivAt.hasMFDerivAt.comp q ((hf q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have he := congrArg (fun A => NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (rescale η a b (f q)) (A v)) h
  change mvfderiv (𝓡 4) (rescale η a b ∘ f) q v =
    mvfderiv (𝓡 4) f q v * deriv (rescale η a b) (f q) at he
  rw [he,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rescale_derivative hη hk a b ha _) (norm_nonneg _)

omit [IsManifold (𝓡 4) ∞ P] in
private theorem zero_derivative_on_open (q : P) {f : P → ℝ} (hf : ∀ᶠ p in 𝓝 q, f p = 0) :
    mvfderiv (𝓡 4) f q = 0 := by
  have he : f =ᶠ[𝓝 q] fun _ => 0 := hf
  rw [scalar_germ_mvfderiv q he,mvfderiv_const]

end Chain

/-- A full-height sample costs a fixed amount of volume, independent of
the length or location of the strip. The large factor in the
spatial derivative is allowed to enter the L⁸-small tail. -/
private theorem not_attained_on_small_sets (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ, 0 ≤ W → ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Set P) (f b : P → ℝ), IsClosed Z → μ Z ≤ ENNReal.ofReal ε →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
        (∀ q, ‖f q‖ ≤ W) → (∀ q, q ∉ Z → f q = 0) →
        (∀ q, 0 ≤ b q) → MemLp b 2 μ → MemLp b 8 μ →
        eLpNorm (Z.indicator b) 8 μ ≤ 1/2 →
        (∀ q ∈ Z, ∀ v : TangentSpace (𝓡 4) q,
          ‖mvfderiv (𝓡 4) f q v‖ ≤ (W+b q) * Real.sqrt (S.metricData.metric.tensor q v v)) →
        ∀ q, f q ≠ A := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ
  obtain ⟨L,hL,hh,_⟩ :=
    OriginalNormalizedScalarPairsControlTheActualCompletedSupremum.normalized_scalar_pairs_control_the_actual_completed_supremum
      S hG 1
  refine ⟨L+1,by linarith,?_⟩
  intro W hW
  obtain ⟨ε,hε,hm⟩ := sparse_extent μ W hW
  refine ⟨ε,hε,?_⟩
  intro Z f b hc hZ hf hfW hzero hb hb₂ hb₈ hb' hdiff
  let z := Z.indicator (fun _ => W)
  let d := z + Z.indicator b
  have hz := hc.measurableSet
  have hfin : μ Z ≠ ⊤ := (hZ.trans_lt ENNReal.ofReal_lt_top).ne
  have hz₂ : MemLp z 2 μ := memLp_indicator_const 2 hz W (Or.inr hfin)
  have hz₈ : MemLp z 8 μ := memLp_indicator_const 8 hz W (Or.inr hfin)
  obtain ⟨hz2,hz8⟩ := hm Z hz hZ
  have hd (q : P) : 0 ≤ d q := by
    by_cases hq : q ∈ Z
    · simpa only [d,z,Pi.add_apply,Set.indicator_of_mem hq] using add_nonneg hW (hb q)
    · simp [d,z,hq]
  have hfm : AEStronglyMeasurable f μ := hf.continuous.aestronglyMeasurable
  have hfle (q : P) : ‖f q‖ ≤ ‖z q‖ := by
    by_cases hq : q ∈ Z
    · simpa only [z,Set.indicator_of_mem hq,Real.norm_of_nonneg hW] using hfW q
    · simp [hzero q hq,z,hq]
  have h₂ : MemLp f 2 μ := hz₂.of_le hfm (Eventually.of_forall hfle)
  have h₂' : eLpNorm f 2 μ ≤ 1 := (eLpNorm_mono hfm hfle).trans hz2
  have hd₂ : MemLp d 2 μ := hz₂.add (hb₂.indicator hz)
  have hd₈ : MemLp d 8 μ := hz₈.add (hb₈.indicator hz)
  have hd₈' : eLpNorm d 8 μ ≤ (↑(1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_one]
    exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hz8 hb').trans_eq (ENNReal.add_halves _))
  have hbound (q : P) (v : TangentSpace (𝓡 4) q) :
      ‖mvfderiv (𝓡 4) f q v‖ ≤ d q * Real.sqrt (S.metricData.metric.tensor q v v) := by
    by_cases hq : q ∈ Z
    · simpa only [d,z,Pi.add_apply,Set.indicator_of_mem hq] using hdiff q hq v
    · have he : ∀ᶠ p in 𝓝 q, f p = 0 := by
        filter_upwards [hc.isOpen_compl.mem_nhds hq] with p hp
        exact hzero p hp
      rw [zero_derivative_on_open q he,_root_.zero_apply,norm_zero]
      exact mul_nonneg (hd q) (Real.sqrt_nonneg _)
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => f p^2) := by
    simp only [sq]
    exact hf.mul hf
  have hgrad (q : P) (v : TangentSpace (𝓡 4) q) :
      ‖mvfderiv (𝓡 4) (fun p => f p^2) q v‖ ≤
        2 * ‖f q‖ * d q * Real.sqrt (S.metricData.metric.tensor q v v) := by
    let s := Real.sqrt (S.metricData.metric.tensor q v v)
    let y := mvfderiv (𝓡 4) f q v
    have hq := (hf q).mdifferentiableAt (by simp)
    simp only [sq,mvfderiv_fun_mul hq hq,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul]
    change ‖f q*y + f q*y‖ ≤ 2 * ‖f q‖ * d q * s
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,← two_mul,← mul_assoc 2 ‖f q‖]
    exact (mul_le_mul_of_nonneg_left (hbound q v)
      (show 0 ≤ 2 * ‖f q‖ by positivity)).trans_eq (by unfold s; ring)
  have hae : ∀ᵐ p ∂μ, ‖f p‖ ≤ L :=
    (hh f d ⟨hf.continuous,hd,hs,hgrad,h₂,hd₂,h₂',hd₈,hd₈'⟩).1
  have he := originalMetricVolume_continuousBound_everywhere S hG _ _ hf.continuous.norm hae
  intro q hq
  have h := he q
  rw [hq,Real.norm_of_nonneg (by linarith)] at h
  linarith

theorem sparse_score_control :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    S.GeometryConditions → Measured S →
    (∀ k : ArrowCore S,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ‖gauge S k.val q 0 - unit0 S q 0‖^2) ∧
      ∃ h : P → ℝ, (∀ q, 0 ≤ h q) ∧ MemLp h 2 S.measure ∧ MemLp h 8 S.measure ∧
      ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
        ‖mvfderiv (𝓡 4) (fun q : P => ‖gauge S k.val q 0 - unit0 S q 0‖^2) q v‖ ≤ h q * Real.sqrt (S.metricData.metric.tensor q v v)) ∧
    let μ := S.measure
    ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ, 0 ≤ W → ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Set P) (f b : P → ℝ), IsClosed Z → μ Z ≤ ENNReal.ofReal ε →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
        (∀ q, ‖f q‖ ≤ W) → (∀ q, q ∉ Z → f q = 0) →
        (∀ q, 0 ≤ b q) → MemLp b 2 μ → MemLp b 8 μ →
        eLpNorm (Z.indicator b) 8 μ ≤ 1/2 →
        (∀ q ∈ Z, ∀ v : TangentSpace (𝓡 4) q,
          ‖mvfderiv (𝓡 4) f q v‖ ≤ (W+b q) * Real.sqrt (S.metricData.metric.tensor q v v)) →
        ∀ q, f q ≠ A := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG hM
  exact ⟨score_control S hG hM, not_attained_on_small_sets S hG⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    S.GeometryConditions → Measured S →
    (∀ k : ArrowCore S,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ‖gauge S k.val q 0 - unit0 S q 0‖^2) ∧
      ∃ h : P → ℝ, (∀ q, 0 ≤ h q) ∧ MemLp h 2 S.measure ∧ MemLp h 8 S.measure ∧
      ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
        ‖mvfderiv (𝓡 4) (fun q : P => ‖gauge S k.val q 0 - unit0 S q 0‖^2) q v‖ ≤ h q * Real.sqrt (S.metricData.metric.tensor q v v)) ∧
    let μ := S.measure
    ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ, 0 ≤ W → ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Set P) (f b : P → ℝ), IsClosed Z → μ Z ≤ ENNReal.ofReal ε →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
        (∀ q, ‖f q‖ ≤ W) → (∀ q, q ∉ Z → f q = 0) →
        (∀ q, 0 ≤ b q) → MemLp b 2 μ → MemLp b 8 μ →
        eLpNorm (Z.indicator b) 8 μ ≤ 1/2 →
        (∀ q ∈ Z, ∀ v : TangentSpace (𝓡 4) q,
          ‖mvfderiv (𝓡 4) f q v‖ ≤ (W+b q) * Real.sqrt (S.metricData.metric.tensor q v v)) →
        ∀ q, f q ≠ A := sparse_score_control.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell
