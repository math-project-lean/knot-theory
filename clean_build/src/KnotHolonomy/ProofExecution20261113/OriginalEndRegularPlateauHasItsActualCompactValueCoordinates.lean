import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy

noncomputable section
open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover CovariantSobolev
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauHasItsActualCompactValueCoordinates

open scoped Classical in
def ExpectedWholeB2396 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let J := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let Form := (p : P) → TangentSpace (𝓡 3) p →L[ℝ] ℝ
    let tensor := fun (a : Form) (p : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)
    let readZero := fun (a : Form) (p : P) => (WithLp.toLp 2 (fun i => a p (e p i)) : E)
    let readJet := fun (a : Form) (p : P) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g D (tensor a) 1 p ![e p ij.1, e p ij.2]) : J)
    ∀ (q : P) (F : RegularChartData K n hn q),
      let U₀ := regularDomain q F.L (F.r / 2)
      let U := regularDomain q F.L F.r
      let chart := extChartAt (𝓡 3) q
      let coord := fun p : P => F.L.symm (chart p - chart q)
      let z := fun w : E => chart q + F.L w
      let basis := EuclideanSpace.basisFun (Fin 3) ℝ
      IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
      ∃ (χ : P → ℝ) (C : ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
        (∀ p ∈ U₀, χ p = 1) ∧ 0 < C ∧
        ∀ a : Form, SmoothTensor ℝ (tensor a) →
          ∀ (ha : MemLp (readZero a) 2 μ) (hj : MemLp (readJet a) 2 μ),
          let coef := fun (i : Fin 3) (w : E) =>
            if w ∈ Metric.ball (0 : E) F.r then
              (χ (chart.symm (z w)) • a (chart.symm (z w)))
                (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (F.L (basis i)))
            else 0
          let value := fun w : E => (WithLp.toLp 2 (fun i => coef i w) : E)
          let flat := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (coef ij.2) w (basis ij.1)) : J)
          (∀ i, ContDiff ℝ ∞ (coef i) ∧ support (coef i) ⊆ Metric.closedBall 0 F.r) ∧
          (∀ p ∈ U₀, ‖readZero a p‖ ≤ C * ‖value (coord p)‖) ∧
          ∃ (hv : MemLp value 2 (volume : Measure E)) (hf : MemLp flat 2 (volume : Measure E)),
            ‖hv.toLp value‖ + ‖hf.toLp flat‖ ≤
              C * (‖ha.toLp (readZero a)‖ + ‖hj.toLp (readJet a)‖)


set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

open private rows rowsCLM rowsCLM_eq rows_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
open private coordinate_frame_bound point_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
open private chart_vector_smooth_in_fixed_chart scalar_row_eval_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
open private norm_toLp_of_measure_le pullback_l2_by_bounded_density from
  KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauControlsItsActualPhysicalJetEnergy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem spatial_norm_le_of_entries (v : E3) (d : ℝ)
    (h : ∀ i : Fin 3, |v i| ≤ d) : ‖v‖ ≤ 3 * d := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum : (∑ i : Fin 3, v i • b i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  calc
    ‖v‖ = ‖∑ i : Fin 3, v i • b i‖ := congrArg norm hsum.symm
    _ ≤ ∑ i : Fin 3, ‖v i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, d := Finset.sum_le_sum (fun i _ => by
      simpa only [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] using h i)
    _ = 3 * d := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem inverse_regular_value {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : Complement K) (L : E3 ≃L[ℝ] E3) (r : ℝ)
    (ht : ∀ w ∈ Metric.closedBall (0 : E3) r,
      extChartAt (𝓡 3) q q + L w ∈ (extChartAt (𝓡 3) q).target) :
    let c := extChartAt (𝓡 3) q
    let z := fun w : E3 => c q + L w
    let point := fun w : E3 => c.symm (z w)
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∃ H : ℝ, 0 < H ∧ ∀ (a : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (w : E3), w ∈ Metric.closedBall 0 r →
      ‖(WithLp.toLp 2 (fun i => a (point w) (e (point w) i)) : E3)‖ ≤
        H * ‖(WithLp.toLp 2 (fun i => a (point w)
          (mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm (z w) (L (basis i)))) : E3)‖ := by
  intro c z point e basis
  let Ω := z ⁻¹' c.target
  let R (w : E3) (i : Fin 3) : E3 := L.symm (chartVector q (fun p => e p i) (z w))
  have hz : Continuous z := continuous_const.add L.continuous
  have hR (i : Fin 3) : ContinuousOn (fun w => R w i) Ω := by
    have h := chart_vector_smooth_in_fixed_chart q (fun p => e p i)
      (patchedConeFrame_contMDiff K hn 1 i)
    exact L.symm.continuous.comp_continuousOn
      (h.continuousOn.comp hz.continuousOn (fun _ hw => hw))
  have hRBack (w : E3) (hw : w ∈ Ω) (i : Fin 3) :
      mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm (z w) (L (R w i)) = e (point w) i := by
    change mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm (z w)
      (L (L.symm (chartVector q (fun p => e p i) (z w)))) = _
    rw [L.apply_symm_apply]
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3)
      (x := q) (show z w ∈ c.target from hw)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact DFunLike.congr_fun h (e (point w) i)
  have hRC : ContinuousOn R Ω := continuousOn_pi.mpr hR
  have hCompact : IsCompact (Metric.closedBall (0 : E3) r) := isCompact_closedBall _ _
  obtain ⟨bound, hBound⟩ := hCompact.exists_bound_of_continuousOn (hRC.mono ht)
  let Rmax := max bound 1
  have hRmax : 0 < Rmax := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨3 * (3 * Rmax), mul_pos (by norm_num) (mul_pos (by norm_num) hRmax), ?_⟩
  intro a w hw
  let N := (a (point w)).comp
    ((mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm (z w)).comp L.toContinuousLinearMap)
  let v : E3 := WithLp.toLp 2 (fun i => N (basis i))
  apply (spatial_norm_le_of_entries _ (3 * Rmax * ‖v‖) ?_).trans
  · change 3 * (3 * Rmax * ‖v‖) ≤ (3 * (3 * Rmax)) * ‖v‖
    rw [← mul_assoc 3 (3 * Rmax) ‖v‖]
  · intro i
    have hRead : N (R w i) = a (point w) (e (point w) i) :=
      congrArg (a (point w)) (hRBack w (ht w hw) i)
    have hRi : ‖R w i‖ ≤ Rmax :=
      (norm_le_pi_norm (R w) i).trans ((hBound w hw).trans (le_max_left _ _))
    change |a (point w) (e (point w) i)| ≤ _
    rw [← hRead]
    exact (scalar_row_eval_le N (R w i) ‖v‖ (fun j => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRi (by norm_num)) (norm_nonneg _))

private theorem lower_density_l2 {P E V : Type*} [MeasurableSpace P] [MeasurableSpace E]
    [NormedAddCommGroup V] (μ : Measure P) (ν : Measure E) (U : Set P) (B : Set E)
    (coord : P → E) (hCoord : AEMeasurable coord (μ.restrict U))
    (ρ : E → ℝ) (m : ℝ) (hm : 0 < m) (hB : MeasurableSet B)
    (hDensity : ∀ w ∈ B, m ≤ ρ w)
    (hMap : Measure.map coord (μ.restrict U) =
      (ν.restrict B).withDensity (fun w => ENNReal.ofReal (ρ w)))
    (f : E → V) (hf : MemLp f 2 ν) (hZero : ∀ w ∉ B, f w = 0)
    (hPull : MemLp (f ∘ coord) 2 (μ.restrict U))
    (hMapMeas : AEStronglyMeasurable f (Measure.map coord (μ.restrict U))) :
    Real.sqrt m * ‖hf.toLp f‖ ≤ ‖hPull.toLp (f ∘ coord)‖ := by
  let νmap := Measure.map coord (μ.restrict U)
  let bound := ENNReal.ofReal m
  have hLower : bound • ν.restrict B ≤ νmap := by
    dsimp only [νmap, bound]
    rw [hMap, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hB).mono fun w hw =>
      ENNReal.ofReal_le_ofReal (hDensity w hw))
  have hMapLp : MemLp f 2 νmap := (memLp_map_measure_iff hMapMeas hCoord).2 hPull
  have hScaled : MemLp f 2 (bound • ν.restrict B) := hMapLp.mono_measure hLower
  have hInd : B.indicator f = f := by
    funext w
    by_cases hw : w ∈ B
    · exact indicator_of_mem hw _
    · rw [indicator_of_notMem hw, hZero w hw]
  have hRestrictNorm : eLpNorm f 2 (ν.restrict B) = eLpNorm f 2 ν := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB, hInd]
  calc
    Real.sqrt m * ‖hf.toLp f‖ = ‖hScaled.toLp f‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp,
        eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hm),
        smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hm.le, Real.sqrt_eq_rpow, hRestrictNorm]
      norm_num
    _ ≤ ‖hMapLp.toLp f‖ := norm_toLp_of_measure_le hLower hMapLp hScaled
    _ = ‖hPull.toLp (f ∘ coord)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_map_measure hMapMeas hCoord]

private theorem norm_toLp_le_mul {P V W : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup W] {μ : Measure P}
    {f : P → V} {g : P → W} {C : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ C * ‖g p‖) :
    ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, h] with p hfp hgp hp
  rw [hfp, hgp]
  exact hp

/-- The original regular plateau yields compact, global Euclidean value coordinates. -/
theorem the_same_original_end_regular_plateau_has_its_actual_compact_value_coordinates :
    ExpectedWholeB2396 := by
  classical
  intro K n hnpos hn P E J μ g e D Form tensor readZero readJet
    q F U₀ U c coord z basis hU₀ hU₀compact hClosure
  let B := Metric.ball (0 : E) F.r
  let point := fun w : E => c.symm (z w)
  let oldCoordinates := fun w => SourceCoordinateDensity.coordinates K 1 (point w)
  let ρ := fun w => |(fderiv ℝ oldCoordinates w).toLinearMap.det| *
    SourceCoordinateDensity.density K (n : ℝ) 1 (oldCoordinates w)
  let readGraph := fun (a : Form) (p : P) => rows (readJet a p)
  have hSmall : U₀ ⊆ U := subset_closure.trans hClosure
  obtain ⟨hr, hm, hM, hChartC, _, hDensity, hMap, hLocal⟩ := F.estimate
  have ht (w : E) (hw : w ∈ Metric.closedBall 0 F.r) : z w ∈ c.target :=
    (hDensity w hw).1
  have hLower (w : E) (hw : w ∈ B) : F.m ≤ ρ w :=
    (hDensity w (Metric.ball_subset_closedBall hw)).2.1
  have hUpper (w : E) (hw : w ∈ B) : ρ w ≤ F.M :=
    (hDensity w (Metric.ball_subset_closedBall hw)).2.2
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hCut := _root_.KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs.the_same_original_regular_plateau_has_its_actual_graph_cutoff
    K n hn q F.L F.r
  have hU : MeasurableSet U := hCut.2.1
  obtain ⟨χ, dMax, hχ, hχSupport, _, hSupportU, hZero, hOne, _, _, _, _, hdMax, hCutBounds⟩ :=
    hCut.2.2 U₀ hU₀compact hClosure
  obtain ⟨A, hA, hFrame⟩ := coordinate_frame_bound n hn q F.L F.r hr ht
  obtain ⟨H, hH, hInverse⟩ := inverse_regular_value n hn q F.L F.r ht
  have hCoord : ContinuousOn coord c.source :=
    F.L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  have hCoordAE : AEMeasurable coord (μ.restrict U) :=
    (hCoord.mono inter_subset_left).aemeasurable hU
  have hPoint (p : P) (hp : p ∈ U) : point (coord p) = p := point_inverse q F.L hp.1
  let valueC := (Real.sqrt F.m)⁻¹ * A
  let weight := 2 + (6 * dMax + 1)
  let C := H + (valueC + F.C * weight)
  have hValueC : 0 ≤ valueC := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hA.le
  have hWeightJet : 2 ≤ weight := by dsimp only [weight]; linarith
  have hWeightZero : 6 * dMax + 1 ≤ weight := by dsimp only [weight]; linarith
  have hFlatC : 0 ≤ F.C * weight := mul_nonneg hChartC.le (by linarith)
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨χ, C, hχ, hχSupport, hSupportU, hOne, hC, ?_⟩
  intro a ha haZero haJet coef value flat
  let b : Form := fun p => χ p • a p
  obtain ⟨hb, _, _, _, _, _, hGraphBound⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows.the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows
      K n hnpos hn a χ ha hχ
  obtain ⟨hbZero, _, haGraph, hbGraph, hReadZeroBound, _, hReadGraphBound⟩ :=
    hGraphBound 1 dMax zero_le_one hdMax (fun p => (hCutBounds p).1)
      (fun p => (hCutBounds p).2) haZero haJet
  have hbSupport : ∃ S : Set P, IsCompact S ∧ S ⊆ U ∧ ∀ p ∉ S, b p = 0 := by
    refine ⟨tsupport χ, hχSupport, hSupportU, ?_⟩
    intro p hp
    dsimp only [b]
    rw [hZero p hp, zero_smul]
  obtain ⟨hSmooth, hFlat, _, _, hFlatBound⟩ := hLocal b hb hbSupport
  have hFlatMem : MemLp flat 2 (volume : Measure E) := hFlat
  have hFlatNorm : ‖hFlatMem.toLp flat‖ ≤ F.C *
      (‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖) := hFlatBound
  have hOut (i : Fin 3) (w : E) (hw : w ∉ B) : coef i w = 0 := ite_eq_right hw
  have hValueOut (w : E) (hw : w ∉ B) : value w = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    exact hOut i w hw
  have hRead (w : E) (hw : w ∈ B) : value w =
      (WithLp.toLp 2 (fun i => b (point w)
        (mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (basis i)))) : E) := by
    apply WithLp.ofLp_injective 2
    funext i
    exact ite_eq_left hw
  have hValueCont : Continuous value :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hSmooth i).1.continuous)
  have hValueSupport : HasCompactSupport value := by
    apply (isCompact_closedBall (0 : E) F.r).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro w hw
    exact Metric.ball_subset_closedBall (not_not.mp (fun h => hw (hValueOut w h)))
  have hv : MemLp value 2 (volume : Measure E) :=
    hValueCont.memLp_of_hasCompactSupport hValueSupport
  refine ⟨?_, ?_, hv, hFlatMem, ?_⟩
  · exact fun i => ⟨(hSmooth i).1, fun w hw =>
      Metric.ball_subset_closedBall (not_not.mp (fun h => hw (hOut i w h)))⟩
  · intro p hp
    have hpU := hSmall hp
    have hw : coord p ∈ B := hpU.2
    have hbEq : b p = a p := by dsimp only [b]; rw [hOne p hp, one_smul]
    have hInv : ‖readZero b (point (coord p))‖ ≤ H * ‖value (coord p)‖ := by
      rw [hRead _ hw]
      exact hInverse b (coord p) (Metric.ball_subset_closedBall hw)
    rw [hPoint p hpU] at hInv
    have hZeroEq : readZero b p = readZero a p := congrArg
      (fun f : TangentSpace (𝓡 3) p →L[ℝ] ℝ =>
        (WithLp.toLp 2 (fun i => f (e p i)) : E)) hbEq
    rw [hZeroEq] at hInv
    exact hInv.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _))
  obtain ⟨hPull, _⟩ := pullback_l2_by_bounded_density μ (volume : Measure E) U B coord
    hCoordAE ρ F.M hM hB hUpper hMap value hv
  have hPullBound : ‖hPull.toLp (value ∘ coord)‖ ≤ A * ‖hbZero.toLp (readZero b)‖ := by
    have hbZeroU := hbZero.restrict U
    have hAE : ∀ᵐ p ∂(μ.restrict U), ‖(value ∘ coord) p‖ ≤ A * ‖readZero b p‖ := by
      filter_upwards [ae_restrict_mem hU] with p hp
      have hw : coord p ∈ B := hp.2
      change ‖value (coord p)‖ ≤ _
      rw [hRead _ hw]
      have hBound : _ ≤ A * ‖readZero b (point (coord p))‖ :=
        hFrame b (coord p) (Metric.ball_subset_closedBall hw)
      rw [hPoint p hp] at hBound
      exact hBound
    exact (norm_toLp_le_mul hPull hbZeroU hAE).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_of_measure_le Measure.restrict_le_self hbZero hbZeroU) hA.le)
  have hValueLower := lower_density_l2 μ (volume : Measure E) U B coord hCoordAE
    ρ F.m hm hB hLower hMap value hv hValueOut hPull hValueCont.aestronglyMeasurable
  have hZeroNorm : ‖hbZero.toLp (readZero b)‖ ≤ ‖haZero.toLp (readZero a)‖ := by
    simpa only [one_mul] using hReadZeroBound
  have hValueNorm : ‖hv.toLp value‖ ≤ valueC * ‖haZero.toLp (readZero a)‖ := by
    have h := hValueLower.trans (hPullBound.trans (mul_le_mul_of_nonneg_left hZeroNorm hA.le))
    have hs := Real.sqrt_pos.2 hm
    dsimp only [valueC]
    rw [mul_assoc]
    exact (le_inv_mul_iff₀ hs).2 h
  have hOldGraph : ‖haGraph.toLp (readGraph a)‖ ≤ 2 * ‖haJet.toLp (readJet a)‖ := by
    apply norm_toLp_le_mul
    exact Filter.Eventually.of_forall fun p => by
      change ‖rows (readJet a p)‖ ≤ 2 * ‖readJet a p‖
      rw [← rowsCLM_eq]
      exact rows_norm_le (readJet a p)
  have hGraphNorm : ‖hbGraph.toLp (readGraph b)‖ ≤
      ‖haGraph.toLp (readGraph a)‖ + 6 * dMax * ‖haZero.toLp (readZero a)‖ := by
    rw [one_mul] at hReadGraphBound
    exact hReadGraphBound
  let zeroNorm := ‖haZero.toLp (readZero a)‖
  let jetNorm := ‖haJet.toLp (readJet a)‖
  have hGraphPlus : ‖hbGraph.toLp (readGraph b)‖ + ‖hbZero.toLp (readZero b)‖ ≤
      weight * (zeroNorm + jetNorm) := by
    calc
      _ ≤ (2 * jetNorm + 6 * dMax * zeroNorm) + zeroNorm :=
        add_le_add (hGraphNorm.trans (add_le_add hOldGraph le_rfl)) hZeroNorm
      _ = (6 * dMax + 1) * zeroNorm + 2 * jetNorm := by ring
      _ ≤ weight * zeroNorm + weight * jetNorm := add_le_add
        (mul_le_mul_of_nonneg_right hWeightZero (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hWeightJet (norm_nonneg _))
      _ = weight * (zeroNorm + jetNorm) := (mul_add _ _ _).symm
  have hFlatFinal := hFlatNorm.trans (mul_le_mul_of_nonneg_left hGraphPlus hChartC.le)
  have hZeroSum : zeroNorm ≤ zeroNorm + jetNorm := le_add_of_nonneg_right (norm_nonneg _)
  have hNormSum : 0 ≤ zeroNorm + jetNorm := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ valueC * (zeroNorm + jetNorm) + F.C * (weight * (zeroNorm + jetNorm)) :=
      add_le_add (hValueNorm.trans (mul_le_mul_of_nonneg_left hZeroSum hValueC)) hFlatFinal
    _ = (valueC + F.C * weight) * (zeroNorm + jetNorm) := by ring
    _ ≤ C * (zeroNorm + jetNorm) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hNormSum

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularPlateauHasItsActualCompactValueCoordinates
