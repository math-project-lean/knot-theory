import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open private ScalarRegionalEstimate same_original_scalar_regional_windows_glue
  original_scalar_compact_chart_estimate actual_native_end_tensor_regional_sobolev
  actual_native_end_tensor_squared_kato from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

namespace KnotHolonomy.ProofExecution20261113.OriginalEndJetsSupplyTheFirstEighthNormAndSquaredKato

universe u

private theorem squareAtFour {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {a : X → ℝ} (ha : AEStronglyMeasurable a μ) :
    eLpNorm (fun q => a q ^ 2) 4 μ = eLpNorm a 8 μ ^ 2 := by
  have he : (fun q => a q ^ 2) = (fun q => ‖a q‖ ^ (2 : ℝ)) := by
    funext q
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he, eLpNorm_norm_rpow _ ha zero_lt_two, ENNReal.rpow_two]
  norm_num

private theorem twoProducts {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 4 μ) (hb : MemLp b 4 μ)
    (D : ℝ≥0∞) (hA : eLpNorm a 4 μ ≤ D) (hB : eLpNorm b 4 μ ≤ D) :
    MemLp (fun q => a q ^ 2) 2 μ ∧
    MemLp (fun q => 2 * ‖a q‖ * b q) 2 μ ∧
    eLpNorm (fun q => a q ^ 2) 2 μ +
      eLpNorm (fun q => 2 * ‖a q‖ * b q) 2 μ ≤ D * D + 2 * (D * D) := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩
  have hf : (fun q => a q ^ 2) = a • a := by
    funext q
    exact sq (a q)
  have hh : (fun q => 2 * ‖a q‖ * b q) =
      (2 : ℝ) • ((fun q => ‖a q‖) • b) := by
    funext q
    exact mul_assoc (2 : ℝ) ‖a q‖ (b q)
  rw [hf, hh]
  have hm : MemLp ((fun q => ‖a q‖) • b) 2 μ := ha.norm.smul hb
  refine ⟨ha.smul ha, hm.const_smul (2 : ℝ), add_le_add ?_ ?_⟩
  · have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      ha.aestronglyMeasurable ha.aestronglyMeasurable
    exact h.trans (mul_le_mul' hA hA)
  · have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      ha.norm.aestronglyMeasurable hb.aestronglyMeasurable
    rw [eLpNorm_norm a ha.aestronglyMeasurable] at h
    have htwo : ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) := by
      rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [eLpNorm_const_smul, htwo]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul' hA hB)) bot_le

private theorem eighthBound (C C₁ : ℝ≥0) (R x : ℝ≥0∞)
    (h : x ^ 2 ≤ (C : ℝ≥0∞) *
      ((2 * (C₁ : ℝ≥0∞) * R) * (2 * (C₁ : ℝ≥0∞) * R) +
        2 * ((2 * (C₁ : ℝ≥0∞) * R) * (2 * (C₁ : ℝ≥0∞) * R)))) :
    x ≤ R * (NNReal.sqrt (12 * C * C₁ ^ 2) : ℝ≥0∞) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
  have he : (NNReal.sqrt (12 * C * C₁ ^ 2) : ℝ≥0∞) ^ 2 =
      12 * (C : ℝ≥0∞) * (C₁ : ℝ≥0∞) ^ 2 := by
    have he' := congrArg (fun y : ℝ≥0 => (y : ℝ≥0∞)) (NNReal.sq_sqrt (12 * C * C₁ ^ 2))
    simpa only [sq, ENNReal.coe_mul, ENNReal.coe_ofNat] using he'
  rw [he]
  exact h.trans_eq (by ring)

private theorem the_squared_scalar_test_controls_the_actual_eighth_norm :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let g := S.metricData.metric;
  let μ := S.measure;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ C₁ : ℝ≥0, ∃ B : ℝ≥0, ∀ a b : P → ℝ, (∀ q, 0 ≤ b q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
        2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) →
    MemLp a 4 μ → MemLp b 4 μ →
    ∀ N : ℝ, 0 ≤ N →
    eLpNorm a 4 μ ≤ 2 * (C₁ : ℝ≥0∞) * ENNReal.ofReal N →
    eLpNorm b 4 μ ≤ 2 * (C₁ : ℝ≥0∞) * ENNReal.ofReal N →
    MemLp a 8 μ ∧ eLpNorm a 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hGeom C₁
  have hScalar := same_original_scalar_regional_windows_glue S hGeom
    (original_scalar_compact_chart_estimate S hGeom)
  unfold ScalarRegionalEstimate at hScalar
  obtain ⟨C, hC, hSob⟩ := hScalar
  simp only [Measure.restrict_univ] at hSob
  let B := NNReal.sqrt (12 * C.toNNReal * C₁ ^ 2)
  refine ⟨B, ?_⟩
  intro a b _hb hsq hgrad ha4 hb4 N _hN hA hB
  obtain ⟨hf, hh, hsum⟩ := twoProducts ha4 hb4 _ hA hB
  have htest := hSob (fun q => a q ^ 2) (fun q => 2 * ‖a q‖ * b q)
    hsq.contMDiffOn hf hh (fun q _ v => hgrad q v)
  rw [squareAtFour ha4.aestronglyMeasurable] at htest
  have hbound : eLpNorm a 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) := by
    apply eighthBound C.toNNReal C₁ (ENNReal.ofReal N)
    rw [ENNReal.coe_toNNReal hC]
    exact htest.trans (mul_le_mul_of_nonneg_left hsum bot_le)
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top), hbound⟩


private theorem adjacentSum {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (C₁ : ℝ≥0)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h : eLpNorm a 4 μ ≤ (C₁ : ℝ≥0∞) * (eLpNorm a 2 μ + eLpNorm b 2 μ))
    (N : ℝ) (hA : (eLpNorm a 2 μ).toReal ≤ N) (hB : (eLpNorm b 2 μ).toReal ≤ N) :
    MemLp a 4 μ ∧ eLpNorm a 4 μ ≤ 2 * (C₁ : ℝ≥0∞) * ENNReal.ofReal N := by
  have h₁ : eLpNorm a 2 μ ≤ ENNReal.ofReal N := by
    exact (ENNReal.ofReal_toReal ha.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hA)
  have h₂ : eLpNorm b 2 μ ≤ ENNReal.ofReal N := by
    exact (ENNReal.ofReal_toReal hb.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hB)
  refine ⟨h.trans_lt ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨ha.eLpNorm_lt_top, hb.eLpNorm_lt_top⟩)
  · exact (h.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) bot_le)).trans_eq (by ring)

private theorem adjacent_fourth_norms_control_the_actual_first_jet_at_eight :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let g := S.metricData.metric;
  let μ := S.measure;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ C₁ : ℝ≥0, ∃ B : ℝ≥0, ∀ A₀ A₁ A₂ A₃ : P → ℝ, (∀ q, 0 ≤ A₂ q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => A₁ q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => A₁ x ^ 2) q v‖ ≤
        2 * ‖A₁ q‖ * A₂ q * Real.sqrt (g.tensor q v v)) →
    MemLp A₁ 2 μ → MemLp A₂ 2 μ → MemLp A₃ 2 μ →
    eLpNorm A₁ 4 μ ≤ (C₁ : ℝ≥0∞) * (eLpNorm A₁ 2 μ + eLpNorm A₂ 2 μ) →
    eLpNorm A₂ 4 μ ≤ (C₁ : ℝ≥0∞) * (eLpNorm A₂ 2 μ + eLpNorm A₃ 2 μ) →
    let N := (eLpNorm A₀ 2 μ).toReal + (eLpNorm A₁ 2 μ).toReal +
      (eLpNorm A₂ 2 μ).toReal + (eLpNorm A₃ 2 μ).toReal;
    MemLp A₁ 8 μ ∧ eLpNorm A₁ 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hGeom C₁
  obtain ⟨B, htest⟩ :=
    the_squared_scalar_test_controls_the_actual_eighth_norm S hGeom C₁
  refine ⟨B, ?_⟩
  intro A₀ A₁ A₂ A₃ hpos hsq hgrad h₁ h₂ h₃ h₁₂ h₂₃ N
  have n₀ : 0 ≤ (eLpNorm A₀ 2 μ).toReal := ENNReal.toReal_nonneg
  have n₁ : 0 ≤ (eLpNorm A₁ 2 μ).toReal := ENNReal.toReal_nonneg
  have n₂ : 0 ≤ (eLpNorm A₂ 2 μ).toReal := ENNReal.toReal_nonneg
  have n₃ : 0 ≤ (eLpNorm A₃ 2 μ).toReal := ENNReal.toReal_nonneg
  have b₁ : (eLpNorm A₁ 2 μ).toReal ≤ N :=
    (le_add_of_nonneg_left n₀).trans
      ((le_add_of_nonneg_right n₂).trans (le_add_of_nonneg_right n₃))
  have b₂ : (eLpNorm A₂ 2 μ).toReal ≤ N :=
    (le_add_of_nonneg_left (add_nonneg n₀ n₁)).trans (le_add_of_nonneg_right n₃)
  have b₃ : (eLpNorm A₃ 2 μ).toReal ≤ N :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg n₀ n₁) n₂)
  obtain ⟨hA, eA⟩ := adjacentSum C₁ h₁ h₂ h₁₂ N b₁ b₂
  obtain ⟨hB, eB⟩ := adjacentSum C₁ h₂ h₃ h₂₃ N b₂ b₃
  exact htest A₁ A₂ hpos hsq hgrad hA hB N (n₁.trans b₁) eA eB

theorem original_end_jets_supply_the_first_eighth_norm_and_squared_kato :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
    CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k;
    S.GeometryConditions →
    ∃ B : ℝ≥0, ∀ (p k : ℕ) (T : Tensor p), CovariantSobolev.SmoothTensor F T →
    MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
    MemLp (RE T (k + 2)) 2 μ → MemLp (RE T (k + 3)) 2 μ →
    let A₀ := fun q => ‖RE T k q‖;
    let A₁ := fun q => ‖RE T (k + 1) q‖;
    let A₂ := fun q => ‖RE T (k + 2) q‖;
    let A₃ := fun q => ‖RE T (k + 3) q‖;
    let N := (eLpNorm A₀ 2 μ).toReal + (eLpNorm A₁ 2 μ).toReal +
      (eLpNorm A₂ 2 μ).toReal + (eLpNorm A₃ 2 μ).toReal;
    MemLp A₁ 8 μ ∧ eLpNorm A₁ 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) ∧
    Continuous A₀ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => A₀ q ^ 2) ∧
    ∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => A₀ x ^ 2) q v‖ ≤
        2 * ‖A₀ q‖ * A₁ q * Real.sqrt (g.tensor q v v) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro E H g D μ
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tensor RE hGeom
  let A := S.reference.val.val
  let b := ASDWeightedGauge.endCoefficientBasis
  let read {m : ℕ} (W : Tensor m) (q : P) :=
    CFCMetricReadout.originalTensorReadout F g q b (W q)
  have hRead {p : ℕ} (W : Tensor p) (hW : CovariantSobolev.SmoothTensor F W) (k : ℕ) :
      read (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k) = RE W k := by
    funext q
    apply PiLp.ext
    intro i
    have he := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D W hW k q)
      (fun a => CovariantSobolev.metricFrame g q (i.1 a))
    change CovariantSobolev.metricFiberCoefficient F b q
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D W hW k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient F b q
        (CovariantSobolev.jetAt F g D.val W k q
          (fun a => CovariantSobolev.metricFrame g q (i.1 a))) i.2
    rw [he, one_mul]
  have hScalar := same_original_scalar_regional_windows_glue S hGeom
    (original_scalar_compact_chart_estimate S hGeom)
  obtain ⟨C, hC, _hCpos, hSob⟩ := actual_native_end_tensor_regional_sobolev S hScalar
  obtain ⟨B, h8⟩ :=
    adjacent_fourth_norms_control_the_actual_first_jet_at_eight S hGeom C.toNNReal
  refine ⟨B, ?_⟩
  intro p k T hT _h0 h1 h2 h3 A₀ A₁ A₂ A₃ N
  have hslot (k : ℕ) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖RE T k q‖ ^ 2) ∧
      (∀ q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (fun x => ‖RE T k x‖ ^ 2) q v‖ ≤
          2 * ‖‖RE T k q‖‖ * ‖RE T (k + 1) q‖ * Real.sqrt (g.tensor q v v)) ∧
      (MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
        eLpNorm (fun q => ‖RE T k q‖) 4 μ ≤ (C.toNNReal : ℝ≥0∞) *
          (eLpNorm (fun q => ‖RE T k q‖) 2 μ +
            eLpNorm (fun q => ‖RE T (k + 1) q‖) 2 μ)) := by
    let Jk := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k
    have hJk : CovariantSobolev.SmoothTensor F Jk :=
      EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT k
    let first := EndHigherCovariantJets.endFirstTensor E H g D.val Jk hJk
    have hFirstEq : first = EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT (k + 1) :=
      (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D T hT k).symm
    have hFirstRead : read first = RE T (k + 1) :=
      (congrArg (fun W : Tensor (CovariantSobolev.tensorRank p k + 1) => read W) hFirstEq).trans
        (hRead T hT (k + 1))
    have hs := hSob (CovariantSobolev.tensorRank p k) Jk hJk
    change MemLp (read Jk) 2 μ → MemLp (read first) 2 μ →
      eLpNorm (read Jk) 4 μ ≤ C * (eLpNorm (read Jk) 2 μ + eLpNorm (read first) 2 μ) at hs
    rw [hRead T hT k, hFirstRead] at hs
    have hk := actual_native_end_tensor_squared_kato S (CovariantSobolev.tensorRank p k) Jk hJk
    change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ‖read Jk q‖ ^ 2) ∧
      ∀ q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (fun x => ‖read Jk x‖ ^ 2) q v‖ ≤
          2 * ‖read Jk q‖ * (‖read first q‖ * Real.sqrt (g.tensor q v v)) at hk
    rw [hRead T hT k, hFirstRead] at hk
    refine ⟨hk.1, ?_, ?_⟩
    · intro q v
      rw [norm_norm, mul_assoc (2 * ‖RE T k q‖)]
      exact hk.2 q v
    · intro hL hR
      rw [ENNReal.coe_toNNReal hC, eLpNorm_norm _ hL.aestronglyMeasurable,
        eLpNorm_norm _ hL.aestronglyMeasurable, eLpNorm_norm _ hR.aestronglyMeasurable]
      exact hs hL hR
  obtain ⟨hs₀, hk₀, _⟩ := hslot k
  obtain ⟨hs₁, hk₁, h₁₂⟩ := hslot (k + 1)
  have h₂₃ := (hslot (k + 2)).2.2 h2 h3
  have hresult := h8 A₀ A₁ A₂ A₃ (fun q => norm_nonneg _) hs₁ hk₁
    h1.norm h2.norm h3.norm (h₁₂ h1 h2) h₂₃
  refine ⟨hresult.1, hresult.2, ?_, hs₀, hk₀⟩
  have he : A₀ = fun q => Real.sqrt (‖RE T k q‖ ^ 2) := by
    funext q
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [he]
  exact Real.continuous_sqrt.comp hs₀.continuous

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
    CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k;
    S.GeometryConditions →
    ∃ B : ℝ≥0, ∀ (p k : ℕ) (T : Tensor p), CovariantSobolev.SmoothTensor F T →
    MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
    MemLp (RE T (k + 2)) 2 μ → MemLp (RE T (k + 3)) 2 μ →
    let A₀ := fun q => ‖RE T k q‖;
    let A₁ := fun q => ‖RE T (k + 1) q‖;
    let A₂ := fun q => ‖RE T (k + 2) q‖;
    let A₃ := fun q => ‖RE T (k + 3) q‖;
    let N := (eLpNorm A₀ 2 μ).toReal + (eLpNorm A₁ 2 μ).toReal +
      (eLpNorm A₂ 2 μ).toReal + (eLpNorm A₃ 2 μ).toReal;
    MemLp A₁ 8 μ ∧ eLpNorm A₁ 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) ∧
    Continuous A₀ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => A₀ q ^ 2) ∧
    ∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => A₀ x ^ 2) q v‖ ≤
        2 * ‖A₀ q‖ * A₁ q * Real.sqrt (g.tensor q v v) := original_end_jets_supply_the_first_eighth_norm_and_squared_kato.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEndJetsSupplyTheFirstEighthNormAndSquaredKato
