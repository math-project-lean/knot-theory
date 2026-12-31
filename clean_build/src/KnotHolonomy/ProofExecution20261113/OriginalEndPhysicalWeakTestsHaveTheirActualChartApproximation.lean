import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput
import KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation

noncomputable section
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalWeakTestsHaveTheirActualChartApproximation

def ExpectedWholeB2437 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let grad := fun (f : P → ℝ) (p : P) => (WithLp.toLp 2
      (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f p (e p i)) : E)
    ∀ (q : P) (C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q),
      let O := Metric.ball (0 : E) (C.r / 2)
      let ν := (volume : Measure E).restrict O
      let chart := extChartAt (𝓡 3) q
      let z := fun w : E => chart q + C.L w
      let point := fun w : E => chart.symm (z w)
      let V := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.regularDomain q C.L (C.r / 8)
      ∀ (f : P → ℝ) (u : Lp E 2 μ) (uc : Lp E 2 ν), Continuous f →
        (∀ᵐ w ∂ν, ∀ i : Fin 3, uc w i = ∑ j : Fin 3,
          u (point w) j * g.tensor (point w)
            (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i : Fin 3,
            Integrable (fun w => f (point w) * fderiv ℝ φ w (basis i)) ν ∧
            Integrable (fun w => uc w i * φ w) ν ∧
            (∫ w, f (point w) * fderiv ℝ φ w (basis i) ∂ν) =
              -(∫ w, uc w i * φ w ∂ν)) →
        ∀ η : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ η → HasCompactSupport η → tsupport η ⊆ V →
          ∃ (fₙ : ℕ → P → ℝ) (wₙ : ℕ → Lp E 2 μ) (w : Lp E 2 μ),
            (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fₙ j) ∧ HasCompactSupport (fₙ j)) ∧
            (∀ j, ⇑(wₙ j) =ᵐ[μ] grad (fₙ j)) ∧
            (⇑w =ᵐ[μ] fun p => η p • u p + f p • grad η p) ∧
            Tendsto wₙ atTop (𝓝 w)

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open private regular_domain_open from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open private point_inverse shift_inverse coord_continuousOn coord_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
open private native_value_expansion from
  KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private theorem lp_sum_read {P Z ι : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    {μ : Measure P} (s : Finset ι) (v : ι → Lp Z 2 μ) :
    ((∑ i ∈ s, v i : Lp Z 2 μ) : P → Z) =ᵐ[μ] fun p => ∑ i ∈ s, v i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero (E := Z) (p := 2) (μ := μ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i ∈ s, v i), ih] with p hp hs
    exact hp.trans (congrArg (v a p + ·) hs)

private theorem weighted_chart_pullback {P X Z : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure P) (ν : Measure X) (V : Set P) (hV : MeasurableSet V)
    (coord : P → X) (hCoord : AEMeasurable coord (μ.restrict V)) (c : ℝ≥0∞) (hc : c ≠ (⊤ : ℝ≥0∞))
    (hMap : Measure.map coord (μ.restrict V) ≤ c • ν)
    (a : P → Z) (ha : AEStronglyMeasurable a μ) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p, ‖a p‖ ≤ M) :
    ∃ T : Lp ℝ 2 ν →L[ℝ] Lp Z 2 μ,
      ∀ (v : Lp ℝ 2 ν) (h : X → ℝ), (v : X → ℝ) =ᵐ[ν] h →
        (T v : P → Z) =ᵐ[μ] V.indicator (fun p => h (coord p) • a p) := by
  classical
  let m := Measure.map coord (μ.restrict V)
  let R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 m := Lp.LpToLpOfMeasureLeSMul hc hMap
  have hTransport {Q : X → Prop} (h : ∀ᵐ x ∂ν, Q x) :
      ∀ᵐ p ∂μ, p ∈ V → Q (coord p) :=
    (ae_restrict_iff' hV).1 (Measure.tendsto_ae_map hCoord
      ((Measure.absolutelyContinuous_of_le_smul hMap).ae_le h))
  let b (v : Lp ℝ 2 ν) := V.indicator (fun p => v (coord p))
  have hMapLp (v : Lp ℝ 2 ν) : MemLp (v : X → ℝ) 2 m :=
    (Lp.memLp v).of_measure_le_smul hc hMap
  have hb (v : Lp ℝ 2 ν) : MemLp (b v) 2 μ :=
    (memLp_indicator_iff_restrict hV).2 ((hMapLp v).comp_of_map hCoord)
  have hbn (v : Lp ℝ 2 ν) : eLpNorm (b v) 2 μ = eLpNorm (R v : X → ℝ) 2 m := by
    dsimp only [b]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV]
    change eLpNorm ((v : X → ℝ) ∘ coord) 2 (μ.restrict V) = _
    rw [← eLpNorm_map_measure (hMapLp v).aestronglyMeasurable hCoord]
    exact (eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hMap v)).symm
  let F (v : Lp ℝ 2 ν) := fun p => b v p • a p
  have hFae (v : Lp ℝ 2 ν) : AEStronglyMeasurable (F v) μ := (hb v).aestronglyMeasurable.smul ha
  have hFn (v : Lp ℝ 2 ν) : ∀ᵐ p ∂μ, ‖F v p‖ ≤ M * ‖b v p‖ :=
    Eventually.of_forall fun p => by
      dsimp only [F]
      rw [norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hBound p) (norm_nonneg _)
  have hF (v : Lp ℝ 2 ν) : MemLp (F v) 2 μ := (hb v).of_le_mul (hFae v) (hFn v)
  let L : Lp ℝ 2 ν →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := fun v => (hF v).toLp (F v)
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [(hF (v + w)).coeFn_toLp, (hF v).coeFn_toLp, (hF w).coeFn_toLp,
          Lp.coeFn_add ((hF v).toLp (F v)) ((hF w).toLp (F w)),
          hTransport (Lp.coeFn_add v w)] with p hvw hv hw hsum hread
        change (hF (v + w)).toLp (F (v + w)) p =
          (((hF v).toLp (F v)) + ((hF w).toLp (F w)) : Lp Z 2 μ) p
        rw [hvw, hsum, Pi.add_apply, hv, hw]
        by_cases hp : p ∈ V
        · simp only [F, b, indicator_of_mem hp, hread hp, Pi.add_apply, add_smul]
        · simp only [F, b, indicator_of_notMem hp, zero_smul, add_zero]
      map_smul' := fun r v => by
        apply Lp.ext
        filter_upwards [(hF (r • v)).coeFn_toLp, (hF v).coeFn_toLp,
          Lp.coeFn_smul r ((hF v).toLp (F v)), hTransport (Lp.coeFn_smul r v)]
          with p hrv hv hsmul hread
        change (hF (r • v)).toLp (F (r • v)) p = (r • ((hF v).toLp (F v)) : Lp Z 2 μ) p
        rw [hrv, hsmul, Pi.smul_apply, hv]
        by_cases hp : p ∈ V
        · simp only [F, b, indicator_of_mem hp, hread hp, Pi.smul_apply, smul_assoc]
        · simp only [F, b, indicator_of_notMem hp, zero_smul, smul_zero] }
  have hNorm (v : Lp ℝ 2 ν) : ‖L v‖ ≤ (M * ‖R‖) * ‖v‖ := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hFae v) (hFn v) 2
    rw [hbn v] at h
    change ‖(hF v).toLp (F v)‖ ≤ _
    rw [Lp.norm_toLp]
    have ht : ENNReal.ofReal M * eLpNorm (R v : X → ℝ) 2 m ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (R v)).eLpNorm_ne_top
    refine (ENNReal.toReal_mono ht h).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← Lp.norm_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.le_opNorm v) hM
  refine ⟨L.mkContinuous (M * ‖R‖) hNorm, ?_⟩
  intro v h hh
  filter_upwards [(hF v).coeFn_toLp, hTransport hh] with p hp hRead
  change (hF v).toLp (F v) p = _
  rw [hp]
  by_cases hpV : p ∈ V
  · simp only [F, b, indicator_of_mem hpV, hRead hpV]
  · simp only [F, b, indicator_of_notMem hpV, zero_smul]

private theorem compact_weight {P Z : Type*} [TopologicalSpace P] [NormedAddCommGroup Z]
    {S : Set P} (hS : IsCompact S) (a : P → Z) (ha : ContinuousOn a S)
    (hz : ∀ p ∉ S, a p = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖a p‖ ≤ M := by
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn ha
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro p
  by_cases hp : p ∈ S
  · exact (hM p hp).trans (le_max_left _ _)
  · rw [hz p hp, norm_zero]
    exact le_max_right _ _

private theorem derivative_vanishes_off_tsupport {K : Representative} (f : Complement K → ℝ)
    {p : Complement K} (hp : p ∉ tsupport f) :
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f p = 0 := by
  have h : f =ᶠ[𝓝 p] (0 : Complement K → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hp
  rw [h.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))]
  change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (fun _ : Complement K => (0 : ℝ)) p = 0
  exact mfderiv_const

private theorem physical_direction_continuousOn {K : Representative} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℝ} (hn : n ≠ 0) (i : Fin 3) {U : Set (Complement K)} (hU : IsOpen U)
    (f : Complement K → Z) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,Z) ∞ f U) :
    ContinuousOn (fun p => (mfderiv (𝓡 3) 𝓘(ℝ,Z) f p (patchedConeFrame K n 1 p i) : Z)) U := by
  let s (p : Complement K) : TangentBundle (𝓡 3) (Complement K) :=
    ⟨p, patchedConeFrame K n 1 p i⟩
  have hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ s := patchedConeFrame_contMDiff K hn 1 i
  have ht := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).continuousOn
  have hComp := ht.comp hs.continuous.continuousOn (fun p (hp : p ∈ U) => hp)
  have hSnd : Continuous (fun v : TangentBundle 𝓘(ℝ,Z) Z => (v.2 : Z)) :=
    (contMDiff_snd_tangentBundle_modelSpace Z 𝓘(ℝ,Z) (n := ∞)).continuous
  refine (hSnd.comp_continuousOn hComp).congr ?_
  intro p hp
  change (mfderiv (𝓡 3) 𝓘(ℝ,Z) f p (patchedConeFrame K n 1 p i) : Z) =
    (mfderivWithin (𝓡 3) 𝓘(ℝ,Z) f U p (patchedConeFrame K n 1 p i) : Z)
  rw [mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn p hp)
    (((hf p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))]

private theorem coord_smoothOn {K : Representative} (q : Complement K)
    (L : Spatial ≃L[ℝ] Spatial) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,Spatial) ∞
      (fun p => L.symm (extChartAt (𝓡 3) q p - extChartAt (𝓡 3) q q))
      (extChartAt (𝓡 3) q).source := by
  rw [extChartAt_source]
  exact (L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := q))

/-- The normalizer and the original inverse chart reconstruct the same physical direction. -/
private theorem inverse_directions {K : Representative} (q : Complement K)
    (L : Spatial ≃L[ℝ] Spatial) {p : Complement K}
    (hp : p ∈ (extChartAt (𝓡 3) q).source) (v : TangentSpace (𝓡 3) p) :
    let chart := extChartAt (𝓡 3) q
    let coord := fun y => L.symm (chart y - chart q)
    let z := fun w : Spatial => chart q + L w
    let t : Spatial := mfderiv (𝓡 3) 𝓘(ℝ,Spatial) coord p v
    ∑ i : Fin 3, t i •
      mfderiv 𝓘(ℝ,Spatial) (𝓡 3) chart.symm (z (coord p))
        (L (EuclideanSpace.basisFun (Fin 3) ℝ i)) = v := by
  intro chart coord z t
  let c := chartAt Spatial q
  have hc : c.MDifferentiable (𝓡 3) 𝓘(ℝ,Spatial) := mdifferentiable_chart q
  have hpC : p ∈ c.source := by simpa only [c, extChartAt_source] using hp
  let b := mfderiv (𝓡 3) 𝓘(ℝ,Spatial) c p
  have hz : z (coord p) = c p := shift_inverse q L p
  let J := mfderiv 𝓘(ℝ,Spatial) (𝓡 3) c.symm (c p)
  have hJ : J (b v) = v :=
    DFunLike.congr_fun (hc.symm_comp_deriv hpC) v
  let φ (w : Spatial) := L.symm (w - chart q)
  have hφ : HasFDerivAt φ L.symm.toContinuousLinearMap (c p) := by
    have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp (c p)
        ((hasFDerivAt_id (c p)).sub_const (chart q))
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have ht : t = L.symm (b v) := by
    have hMD : MDifferentiableAt 𝓘(ℝ,Spatial) 𝓘(ℝ,Spatial) φ (c p) :=
      hφ.differentiableAt.mdifferentiableAt
    have hD := DFunLike.congr_fun (mfderiv_comp p hMD (hc.mdifferentiableAt hpC)) v
    change t = _ at hD
    rw [mfderiv_eq_fderiv, hφ.fderiv] at hD
    exact hD
  have hSum : ∑ i : Fin 3, t i • (EuclideanSpace.basisFun (Fin 3) ℝ i) = t := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr t
  rw [hz]
  change (∑ i : Fin 3, t i • J (L (EuclideanSpace.basisFun (Fin 3) ℝ i))) = v
  have h := congrArg (fun w : Spatial => J (L w)) hSum
  simp only [map_sum, map_smul] at h
  exact h.trans (by rw [ht,L.apply_symm_apply]; exact hJ)

private theorem scalar_chart_gradient
    {K : Representative} {n : ℝ} (η : Complement K → ℝ)
    (F : Spatial → ℝ) (coord : Complement K → Spatial)
    {p : Complement K} (hη : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) η p)
    (hF : DifferentiableAt ℝ F (coord p))
    (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ,Spatial) coord p) (i : Fin 3) :
    let v := patchedConeFrame K n 1 p i
    let t : Spatial := mfderiv (𝓡 3) 𝓘(ℝ,Spatial) coord p v
    mvfderiv (𝓡 3) (fun y => η y * F (coord y)) p v =
      F (coord p) * mvfderiv (𝓡 3) η p v +
        ∑ k : Fin 3, fderiv ℝ F (coord p) (EuclideanSpace.basisFun (Fin 3) ℝ k) *
          (η p * t k) := by
  intro v t
  have hMD : MDifferentiableAt 𝓘(ℝ,Spatial) 𝓘(ℝ,ℝ) F (coord p) :=
    hF.mdifferentiableAt
  have h := DFunLike.congr_fun (mvfderiv_mul hη (hMD.comp p hc)) v
  change mvfderiv (𝓡 3) (fun y => η y * F (coord y)) p v =
    η p * mvfderiv (𝓡 3) (F ∘ coord) p v +
      F (coord p) * mvfderiv (𝓡 3) η p v at h
  rw [mvfderiv_comp_apply p hMD hc, mvfderiv_eq_fderiv] at h
  change _ = η p * fderiv ℝ F (coord p) t +
    F (coord p) * mvfderiv (𝓡 3) η p v at h
  have hSum : ∑ k : Fin 3, t k • (EuclideanSpace.basisFun (Fin 3) ℝ k) = t := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr t
  have hEval := congrArg (fderiv ℝ F (coord p)) hSum
  simp only [map_sum, map_smul, smul_eq_mul] at hEval
  rw [← hEval, Finset.mul_sum] at h
  rw [h, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Euclidean weak approximants return to the same physical cutoff with the same gradient limit. -/
theorem the_same_original_end_physical_weak_tests_have_their_actual_chart_approximation :
    ExpectedWholeB2437 := by
  classical
  intro K n hnPos hn P E μ g e basis grad q C O ν chart z point V f u uc hf huc hWeak η hη hηK hηV
  let B := Metric.ball (0 : E) (C.r / 8)
  let Bbig := Metric.ball (0 : E) C.r
  let Ubig := regularDomain q C.L C.r
  let ν₀ := (volume : Measure E).restrict B
  let coord := fun p : P => C.L.symm (chart p - chart q)
  have hr : 0 < C.r := C.estimate.1
  have hr₈ : 0 < C.r / 8 := by linarith
  have hBbig : B ⊆ Bbig := Metric.ball_subset_ball (by linarith)
  have hBO : B ⊆ O := Metric.ball_subset_ball (by linarith)
  have hVO : Metric.closedBall (0 : E) (2 * (C.r / 8)) ⊆ O :=
    Metric.closedBall_subset_ball (by linarith)
  have hVOpen : IsOpen V := regular_domain_open q C.L (C.r / 8)
  have hVmeas : MeasurableSet V := hVOpen.measurableSet
  have hUmeas : MeasurableSet Ubig := (regular_domain_open q C.L C.r).measurableSet
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hCoordU : AEMeasurable coord (μ.restrict Ubig) :=
    ((coord_continuousOn q C.L).mono inter_subset_left).aemeasurable hUmeas
  have hCoordV : AEMeasurable coord (μ.restrict V) :=
    ((coord_continuousOn q C.L).mono inter_subset_left).aemeasurable hVmeas
  have hTarget (w : E) (hw : w ∈ O) : z w ∈ chart.target :=
    (C.estimate.2.2.2.2.2.1 w
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw))).1
  have hPointO : ContinuousOn point O :=
    (continuousOn_extChartAt_symm q).comp
      (continuous_const.add C.L.continuous).continuousOn hTarget
  have hOc : IsCompact (closure O) := (isCompact_closedBall (0 : E) (C.r / 2)).of_isClosed_subset
    isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  obtain ⟨f₀, u₀, F, s, j, hf₀, hu₀, hF, hs, hj, hsLim, hjLim⟩ :=
    SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation.the_spatial_weak_scalar_gradients_have_their_actual_smooth_approximation
      O Metric.isOpen_ball hOc (f ∘ point) uc (hf.comp_continuousOn hPointO) hWeak 0 (C.r / 8) hr₈ hVO
  let ψ := fun w : E => SourceCoordinateDensity.coordinates K 1 (point w)
  let ρ := fun w : E => |(fderiv ℝ ψ w).toLinearMap.det| * SourceCoordinateDensity.density K (n : ℝ) 1 (ψ w)
  have hMapLarge : Measure.map coord (μ.restrict Ubig) = ((volume : Measure E).restrict Bbig).withDensity
      (fun w => ENNReal.ofReal (ρ w)) := C.estimate.2.2.2.2.2.2.1
  have hSet : coord ⁻¹' B ∩ Ubig = V := by
    ext p
    constructor
    · rintro ⟨hp, hpU⟩
      exact ⟨hpU.1,hp⟩
    · intro hp
      exact ⟨hp.2,hp.1,hBbig hp.2⟩
  have hMap : Measure.map coord (μ.restrict V) ≤ ENNReal.ofReal C.M • ν₀ := by
    have hMapSmall : Measure.map coord (μ.restrict V) = ν₀.withDensity (fun w => ENNReal.ofReal (ρ w)) := by
      rw [← hSet, ← Measure.restrict_restrict' hUmeas,
        ← Measure.restrict_map_of_aemeasurable hCoordU hBmeas, hMapLarge,
        restrict_withDensity hBmeas, Measure.restrict_restrict_of_subset hBbig]
    rw [hMapSmall, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hBmeas).mono fun w hw =>
      ENNReal.ofReal_le_ofReal (C.estimate.2.2.2.2.2.1 w
        (Metric.ball_subset_closedBall (hBbig hw))).2.2)
  have hCoordDiff := coord_smoothOn q C.L
  have hCoordAt (p : P) (hp : p ∈ V) : ContMDiffAt (𝓡 3) 𝓘(ℝ,E) ∞ coord p :=
    (hCoordDiff p hp.1).contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hp.1)
  let A₀ := grad η
  let t (p : P) (i : Fin 3) : E := mfderiv (𝓡 3) 𝓘(ℝ,E) coord p (e p i)
  let A (k : Fin 3) (p : P) : E := η p • pack (fun i => t p i k)
  have hηZero (p : P) (hp : p ∉ tsupport η) : η p = 0 :=
    image_eq_zero_of_notMem_tsupport hp
  have hA₀Zero (p : P) (hp : p ∉ tsupport η) : A₀ p = 0 := by
    change pack (fun i => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) η p (e p i)) = 0
    rw [derivative_vanishes_off_tsupport η hp]
    simp only [_root_.zero_apply, ← Pi.zero_def, map_zero]
  have hAZero (k : Fin 3) (p : P) (hp : p ∉ tsupport η) : A k p = 0 := by
    simp only [A, hηZero p hp, zero_smul]
  have hA₀Cont : ContinuousOn A₀ V := pack.continuous.comp_continuousOn (continuousOn_pi.2 fun i =>
    physical_direction_continuousOn hn i hVOpen η (hη.contMDiffOn))
  have hACont (k : Fin 3) : ContinuousOn (A k) V :=
    hη.continuous.continuousOn.smul (pack.continuous.comp_continuousOn (continuousOn_pi.2 fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
        (physical_direction_continuousOn hn i hVOpen coord (hCoordDiff.mono inter_subset_left))))
  have hOperator (a : P → E) (ha : ContinuousOn a V) (hz : ∀ p ∉ tsupport η, a p = 0) :
      ∃ T : Lp ℝ 2 ν₀ →L[ℝ] Lp E 2 μ,
        ∀ (v : Lp ℝ 2 ν₀) (h : E → ℝ), (v : E → ℝ) =ᵐ[ν₀] h →
          (T v : P → E) =ᵐ[μ] V.indicator (fun p => h (coord p) • a p) := by
    have hSub : tsupport a ⊆ tsupport η := closure_minimal
      (fun p hp => by by_contra h; exact hp (hz p h)) isClosed_closure
    have hCont : Continuous a := continuous_of_tsupport fun p hp =>
      (ha p (hηV (hSub hp))).continuousAt (hVOpen.mem_nhds (hηV (hSub hp)))
    obtain ⟨M,hM,hBound⟩ := compact_weight hηK a (ha.mono hηV) hz
    exact weighted_chart_pullback μ ν₀ V hVmeas coord hCoordV _ ENNReal.ofReal_ne_top hMap
      a hCont.aestronglyMeasurable M hM hBound
  obtain ⟨T₀,hT₀⟩ := hOperator A₀ hA₀Cont hA₀Zero
  choose T hT using fun k => hOperator (A k) (hACont k) (hAZero k)
  let fₙ (j : ℕ) (p : P) := η p * F j (coord p)
  let wₙ (k : ℕ) := T₀ (s k) + ∑ i : Fin 3, T i (j k i)
  let w := T₀ f₀ + ∑ i : Fin 3, T i (u₀ i)
  have hSupp (k : ℕ) : tsupport (fₙ k) ⊆ tsupport η := closure_minimal
    (fun p hp => by by_contra he; exact hp (by simp only [fₙ, hηZero p he, zero_mul]))
    isClosed_closure
  have hSmooth (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fₙ k) := by
    apply contMDiff_of_tsupport
    intro p hp
    exact hη.contMDiffAt.mul ((hF k).contMDiff.contMDiffAt.comp p (hCoordAt p (hηV (hSupp k hp))))
  have hSumRead (v : Lp ℝ 2 ν₀) (d : Fin 3 → Lp ℝ 2 ν₀) (F₀ : E → ℝ)
      (D : Fin 3 → E → ℝ) (hv : (v : E → ℝ) =ᵐ[ν₀] F₀)
      (hd : ∀ i, (d i : E → ℝ) =ᵐ[ν₀] D i) :
      ((T₀ v + ∑ i : Fin 3, T i (d i) : Lp E 2 μ) : P → E) =ᵐ[μ]
        V.indicator (fun p => F₀ (coord p) • A₀ p + ∑ i : Fin 3, D i (coord p) • A i p) := by
    have hRows := ae_all_iff.2 (fun i : Fin 3 => hT i (d i) (D i) (hd i))
    filter_upwards [Lp.coeFn_add (T₀ v) (∑ i : Fin 3, T i (d i)),
      lp_sum_read Finset.univ (fun i => T i (d i)), hT₀ v F₀ hv, hRows] with p hAdd hSum hZero hRead
    rw [hAdd, Pi.add_apply, hZero, hSum]
    by_cases hp : p ∈ V
    · simp only [indicator_of_mem hp]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [indicator_of_mem hp] using hRead i
    · simp only [indicator_of_notMem hp, zero_add]
      exact Finset.sum_eq_zero (fun i _ => by simpa only [indicator_of_notMem hp] using hRead i)
  refine ⟨fₙ, wₙ, w, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hSmooth k, hηK.of_isClosed_subset isClosed_closure (hSupp k)⟩
  · intro k
    let D (i : Fin 3) (x : E) := fderiv ℝ (F k) x (basis i)
    filter_upwards [hSumRead (s k) (j k) (F k) D (hs k).symm (fun i => (hj k i).symm)] with p hp
    change (wₙ k : P → E) p = grad (fₙ k) p
    rw [hp]
    by_cases hpV : p ∈ V
    · rw [indicator_of_mem hpV]
      apply pack.symm.injective
      funext i
      change (F k (coord p) • A₀ p + ∑ k' : Fin 3, D k' (coord p) • A k' p) i =
        mvfderiv (𝓡 3) (fₙ k) p (e p i)
      have hFD : DifferentiableAt ℝ (F k) (coord p) :=
        (show ContDiff ℝ ∞ (F k) from hF k).differentiable (by simp) (coord p)
      exact (scalar_chart_gradient (n := (n : ℝ)) η (F k) coord
        (hη.mdifferentiableAt (by simp)) hFD
        ((hCoordAt p hpV).mdifferentiableAt (by simp)) i).symm
    · rw [indicator_of_notMem hpV]
      have hDer := derivative_vanishes_off_tsupport (fₙ k)
        (fun hpS => hpV (hηV (hSupp k hpS)))
      change 0 = pack (fun i => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (fₙ k) p (e p i))
      simp only [hDer, _root_.zero_apply, ← Pi.zero_def, map_zero]
  · have huSmall := huc.filter_mono (ae_mono (Measure.restrict_mono_set (volume : Measure E) hBO))
    have huPhys := (ae_restrict_iff' hVmeas).1 (Measure.tendsto_ae_map hCoordV
      ((Measure.absolutelyContinuous_of_le_smul hMap).ae_le huSmall))
    filter_upwards [hSumRead f₀ u₀ (f ∘ point) (fun i x => uc x i) hf₀.symm (fun i => (hu₀ i).symm),
      huPhys] with p hp hU
    change w p = η p • u p + f p • A₀ p
    rw [hp]
    by_cases hpV : p ∈ V
    · have hPoint : point (coord p) = p := point_inverse q C.L hpV.1
      rw [indicator_of_mem hpV, comp_apply, hPoint]
      let dir (k : Fin 3) := mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z (coord p)) (C.L (basis k))
      have hURead (k : Fin 3) : uc (coord p) k =
          ∑ j : Fin 3, u p j * g.tensor p (dir k) (e p j) := by
        let row (y : P) := ∑ j : Fin 3, u y j * g.tensor y (dir k) (e y j)
        have hR : uc (coord p) k = row (point (coord p)) := hU hpV k
        have hVal := congrArg row hPoint
        exact hR.trans hVal
      let α : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
        ∑ j : Fin 3, u p j • patchedConeCoframe K (n : ℝ) 1 p j
      have hα (i : Fin 3) : α (e p i) = u p i := by
        simp [α, e, patchedConeCoframe_frame K hn, mul_ite]
      have hEval (k : Fin 3) : α (dir k) = uc (coord p) k := by
        have hNative : α (dir k) = ∑ j : Fin 3, α (e p j) * g.tensor p (dir k) (e p j) :=
          native_value_expansion n hn p α (dir k)
        rw [hNative]
        simpa only [hα] using (hURead k).symm
      have hCoordinates (i : Fin 3) : ∑ k : Fin 3, t p i k * uc (coord p) k = u p i := by
        have hDir := inverse_directions q C.L hpV.1 (e p i)
        have h := congrArg α hDir
        change α (∑ k : Fin 3, t p i k • dir k) = α (e p i) at h
        simpa only [map_sum, map_smul, smul_eq_mul, hEval, hα] using h
      apply pack.symm.injective
      funext i
      change (f p • A₀ p + ∑ k : Fin 3, uc (coord p) k • A k p) i =
        (η p • u p + f p • A₀ p) i
      change f p * A₀ p i + (∑ k : Fin 3, uc (coord p) k * (η p * t p i k)) =
        η p * u p i + f p * A₀ p i
      rw [add_comm]
      congr 1
      calc
        (∑ k : Fin 3, uc (coord p) k * (η p * t p i k)) =
            η p * ∑ k : Fin 3, t p i k * uc (coord p) k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = _ := by rw [hCoordinates]
    · simp only [indicator_of_notMem hpV, hηZero p (fun hpS => hpV (hηV hpS)),
        hA₀Zero p (fun hpS => hpV (hηV hpS)), zero_smul, smul_zero, add_zero]
  · exact ((T₀.continuous.tendsto f₀).comp hsLim).add
      (tendsto_finsetSum _ fun i _ => (T i).continuous.tendsto (u₀ i) |>.comp (hjLim i))

end KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalWeakTestsHaveTheirActualChartApproximation
