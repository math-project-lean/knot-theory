import KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
import KnotHolonomy.ProofExecution20261113.SourceCoordinateDensity

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate

open scoped Classical in
def ExpectedWholeB2361 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let W := WithLp 2 (E × ℝ)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let s := SourceCoordinateDensity.coordinates K 1
    let ρ₀ := SourceCoordinateDensity.density K (n : ℝ) 1
    let rows := fun J : V =>
      let curl := (WithLp.toLp 2 (![J (1,2) - J (2,1),J (2,0) - J (0,2),
        J (0,1) - J (1,0)] : Fin 3 → ℝ) : E)
      let div := -(∑ i : Fin 3, J (i,i))
      (WithLp.toLp 2 (curl,div) : W)
    ∀ q : P,
      let c := extChartAt (𝓡 3) q
      let x := c q
      ∃ (L : E ≃L[ℝ] E) (r m M C : ℝ),
        0 < r ∧ 0 < m ∧ 0 < M ∧ 0 < C ∧
        (∀ i : Fin 3, mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm x (L (basis i)) = e q i) ∧
        let z := fun w : E => x + L w
        let chart := fun p : P => L.symm (c p - x)
        let U := c.source ∩ chart ⁻¹' Metric.ball (0 : E) r
        let ψ := fun w : E => s (c.symm (z w))
        let ρ := fun w : E => |(fderiv ℝ ψ w).toLinearMap.det| * ρ₀ (ψ w)
        (∀ w ∈ Metric.closedBall (0 : E) r, z w ∈ c.target ∧ m ≤ ρ w ∧ ρ w ≤ M) ∧
        Measure.map chart (μ.restrict U) =
          ((volume : Measure E).restrict (Metric.ball 0 r)).withDensity (fun w => ENNReal.ofReal (ρ w)) ∧
        ∀ a : (p : P) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
          let T := fun p : P => ContinuousMultilinearMap.ofSubsingleton ℝ
            (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)
          CovariantSobolev.SmoothTensor ℝ T →
          (∃ S : Set P, IsCompact S ∧ S ⊆ U ∧ ∀ p ∉ S, a p = 0) →
          let coef := fun (i : Fin 3) (w : E) =>
            if w ∈ Metric.ball (0 : E) r then
              a (c.symm (z w)) (mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (basis i)))
            else 0
          let du := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (coef ij.2) w (basis ij.1)) : V)
          let α := fun p : P => (WithLp.toLp 2 (fun i : Fin 3 => a p (e p i)) : E)
          let Q := fun p : P => rows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            CovariantSobolev.jetAt ℝ g D T 1 p ![e p ij.1,e p ij.2]))
          (∀ i, ContDiff ℝ ∞ (coef i) ∧ HasCompactSupport (coef i)) ∧
          ∃ (hdu : MemLp du 2 (volume : Measure E)) (hα : MemLp α 2 μ) (hQ : MemLp Q 2 μ),
            ‖hdu.toLp du‖ ≤ C * (‖hQ.toLp Q‖ + ‖hα.toLp α‖)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
  (the_same_original_end_cone_local_rows_have_their_actual_flat_perturbation)
open OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
  (the_same_original_end_flat_scalar_curl_div_controls_its_actual_first_jet)
open CovariantSobolev
open scoped Classical

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Rows3 := WithLp 2 (E3 × ℝ)
private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev I3 := 𝓡 3
private abbrev Iₑ := 𝓘(ℝ,E3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev ext {K : Representative} (q : P3 K) := extChartAt I3 q
private abbrev shift {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (w : E3) :=
  ext q q + L w
private abbrev pointAt {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (w : E3) :=
  (ext q).symm (shift q L w)
private abbrev coordAt {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (p : P3 K) :=
  L.symm (ext q p - ext q q)
private abbrev chartDomain {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (r : ℝ) : Set (P3 K) :=
  (ext q).source ∩ coordAt q L ⁻¹' Metric.ball 0 r

private theorem shift_inverse {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (p : P3 K) :
    shift q L (coordAt q L p) = ext q p := by
  change ext q q + L (L.symm (ext q p - ext q q)) = _
  rw [L.apply_symm_apply]
  abel

private theorem coord_inverse {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3)
    {w : E3} (hw : shift q L w ∈ (ext q).target) : coordAt q L (pointAt q L w) = w := by
  change L.symm (ext q ((ext q).symm (shift q L w)) - ext q q) = w
  rw [(ext q).right_inv hw]
  change L.symm (ext q q + L w - ext q q) = w
  rw [add_sub_cancel_left, L.symm_apply_apply]

private theorem point_inverse {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3)
    {p : P3 K} (hp : p ∈ (ext q).source) : pointAt q L (coordAt q L p) = p := by
  change (ext q).symm (shift q L (coordAt q L p)) = p
  rw [shift_inverse, (ext q).left_inv hp]

private theorem coord_continuousOn {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) :
    ContinuousOn (coordAt q L) (ext q).source :=
  L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)

private theorem chart_domain_open {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) (r : ℝ) :
    IsOpen (chartDomain q L r) :=
  (coord_continuousOn q L).isOpen_inter_preimage (isOpen_extChartAt_source q)
    Metric.isOpen_ball

private theorem coord_in_domain {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) {r : ℝ}
    {w : E3} (hw : w ∈ Metric.ball (0 : E3) r) (ht : shift q L w ∈ (ext q).target) :
    pointAt q L w ∈ chartDomain q L r := by
  exact ⟨(ext q).map_target ht, by rwa [Set.mem_preimage, coord_inverse q L ht]⟩

private theorem point_contMDiffOn {K : Representative} (q : P3 K) (L : E3 ≃L[ℝ] E3) :
    ContMDiffOn Iₑ I3 ∞ (pointAt q L) (shift q L ⁻¹' (ext q).target) := by
  have hShift : ContDiff ℝ ∞ (shift q L) := contDiff_const.add L.toContinuousLinearMap.contDiff
  exact (contMDiffOn_extChartAt_symm (I := I3) (n := ∞) q).comp
    hShift.contMDiff.contMDiffOn (fun _ hw => hw)

private abbrev lpCoords := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private theorem source_coordinates_embedding (K : Representative) :
    MeasurableEmbedding (SourceCoordinateDensity.coordinates K 1) :=
  lpCoords.toHomeomorph.measurableEmbedding.comp (complementCoordinates_measurableEmbedding K 1)

private theorem source_coordinates_smooth (K : Representative) :
    ContMDiff I3 Iₑ ∞ (SourceCoordinateDensity.coordinates K 1) :=
  lpCoords.toContinuousLinearMap.contDiff.contMDiff.comp (complementCoordinates_contMDiff K 1)

private theorem source_coordinates_mem (K : Representative) (p : P3 K) :
    SourceCoordinateDensity.coordinates K 1 p ∈ SourceCoordinateDensity.domain K 1 :=
  complementCoordinates_mem K 1 p

private theorem source_coordinates_inv_derivative (K : Representative) (p : P3 K) :
    (mfderiv I3 Iₑ (SourceCoordinateDensity.coordinates K 1) p).IsInvertible := by
  let lp : R3 → E3 := lpCoords
  let y := complementCoordinates K 1 p
  change (mfderiv I3 Iₑ (lp ∘ complementCoordinates K 1) p).IsInvertible
  have hlpSmooth : ContMDiff 𝓘(ℝ,R3) Iₑ ∞ lp := lpCoords.toContinuousLinearMap.contDiff.contMDiff
  have hlp : MDifferentiableAt 𝓘(ℝ,R3) Iₑ lp y := hlpSmooth.mdifferentiableAt (by simp)
  rw [mfderiv_comp p hlp ((complementCoordinates_contMDiff K 1).mdifferentiableAt (by simp))]
  have hInv : (mfderiv 𝓘(ℝ,R3) Iₑ lp y).IsInvertible := by
    have hd : fderiv ℝ lp y = lpCoords.toContinuousLinearMap := lpCoords.toContinuousLinearMap.fderiv
    rw [mfderiv_eq_fderiv, hd]
    simp only [ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.isInvertible_equiv]
  exact hInv.comp (complementCoordinates_mfderiv_isInvertible K 1 p)

private theorem normalized_measure {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : P3 K) (L : E3 ≃L[ℝ] E3) (r : ℝ) (hr : 0 < r)
    (ht : ∀ w ∈ Metric.closedBall (0 : E3) r, shift q L w ∈ (ext q).target) :
    let ball := Metric.ball (0 : E3) r
    let U := chartDomain q L r
    let ψ := SourceCoordinateDensity.coordinates K 1 ∘ pointAt q L
    let ρ₀ := SourceCoordinateDensity.density K (n : ℝ) 1
    let ρ := fun w : E3 => |(fderiv ℝ ψ w).toLinearMap.det| * ρ₀ (ψ w)
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ w ∈ Metric.closedBall (0 : E3) r, m ≤ ρ w ∧ ρ w ≤ M) ∧
      Measure.map (coordAt q L) ((patchedConeMeasure K (n : ℝ)).restrict U) =
        ((volume : Measure E3).restrict ball).withDensity (fun w => ENNReal.ofReal (ρ w)) := by
  classical
  intro ball U ψ ρ₀ ρ
  let c := ext q
  let Ω := shift q L ⁻¹' c.target
  let closed := Metric.closedBall (0 : E3) r
  let μ := patchedConeMeasure K (n : ℝ)
  let source := SourceCoordinateDensity.coordinates K 1
  let domain := SourceCoordinateDensity.domain K 1
  have hShift : ContDiff ℝ ∞ (shift q L) := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target q).preimage hShift.continuous
  have hBall : ball ⊆ Ω := fun w hw => ht w (Metric.ball_subset_closedBall hw)
  have hTarget (w : E3) (hw : w ∈ Ω) : ψ w ∈ domain := source_coordinates_mem K _
  have hψ : ContDiffOn ℝ ∞ ψ Ω :=
    ((source_coordinates_smooth K).comp_contMDiffOn (point_contMDiffOn q L)).contDiffOn
  have hψDiff (w : E3) (hw : w ∈ Ω) : DifferentiableAt ℝ ψ w :=
    ((hψ w hw).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hψInj : InjOn ψ Ω := by
    intro w hw y hy h
    have hEq : pointAt q L w = pointAt q L y := (source_coordinates_embedding K).injective h
    exact ((coord_inverse q L hw).symm.trans (congrArg (coordAt q L) hEq)).trans
      (coord_inverse q L hy)
  have hJac (w : E3) (hw : w ∈ Ω) : (fderiv ℝ ψ w).IsInvertible := by
    have hInv : MDifferentiableAt Iₑ I3 c.symm (shift q L w) :=
      ((contMDiffOn_extChartAt_symm (I := I3) (n := ∞) q _ hw).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hw)).mdifferentiableAt (by simp)
    have hShiftMD : MDifferentiableAt Iₑ Iₑ (shift q L) w :=
      (hShift.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hd := mfderiv_comp w ((source_coordinates_smooth K).mdifferentiableAt (by simp))
      (hInv.comp w hShiftMD)
    change mfderiv Iₑ Iₑ ψ w =
      (mfderiv I3 Iₑ source (pointAt q L w)).comp (mfderiv Iₑ I3 (c.symm ∘ shift q L) w) at hd
    rw [mfderiv_comp w hInv hShiftMD] at hd
    have hf : fderiv ℝ (shift q L) w = L.toContinuousLinearMap :=
      (L.toContinuousLinearMap.hasFDerivAt.const_add (c q)).fderiv
    have hShiftInv : (mfderiv Iₑ Iₑ (shift q L) w).IsInvertible := by
      rw [mfderiv_eq_fderiv, hf]
      simp only [ContinuousLinearMap.isInvertible_equiv_comp,
        ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.isInvertible_equiv]
    have hIsInv : (mfderiv Iₑ Iₑ ψ w).IsInvertible := by
      rw [hd]
      exact (source_coordinates_inv_derivative K _).comp
        ((ChartMetricCoefficients.inverseChart_invertible q _ hw).comp hShiftInv)
    rwa [mfderiv_eq_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] at hIsInv
  have hρPos (w : E3) (hw : w ∈ Ω) : 0 < ρ w := by
    obtain ⟨A, hA⟩ := hJac w hw
    have hd : (fderiv ℝ ψ w).toLinearMap.det ≠ 0 := by
      rw [← hA]
      exact A.toLinearEquiv.isUnit_det'.ne_zero
    exact mul_pos (abs_pos.mpr hd) (SourceCoordinateDensity.density_pos K _ hn 1 _ (hTarget w hw))
  have hρC : ContinuousOn ρ Ω := by
    have hψD : ContDiffOn ℝ ∞ (fderiv ℝ ψ) Ω := hψ.fderiv_of_isOpen hΩ (by simp)
    have hd : ContinuousOn (fun w => (fderiv ℝ ψ w).toLinearMap.det) Ω :=
      ContinuousLinearMap.continuous_det.comp_continuousOn hψD.continuousOn
    exact hd.abs.mul ((SourceCoordinateDensity.density_contDiffOn K _ hn 1).continuousOn.comp
      hψ.continuousOn hTarget)
  have hCompact : IsCompact closed := isCompact_closedBall _ _
  have hNonempty : closed.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨wmin, hwmin, hmin⟩ := hCompact.exists_isMinOn hNonempty (hρC.mono ht)
  obtain ⟨wmax, hwmax, hmax⟩ := hCompact.exists_isMaxOn hNonempty (hρC.mono ht)
  refine ⟨ρ wmin, ρ wmax, hρPos _ (ht _ hwmin), hρPos _ (ht _ hwmax),
    fun w hw => ⟨hmin hw, hmax hw⟩, ?_⟩
  have hU : IsOpen U := chart_domain_open q L r
  have hχ : AEMeasurable (coordAt q L) (μ.restrict U) :=
    ((coord_continuousOn q L).mono inter_subset_left).aemeasurable hU.measurableSet
  apply Measure.ext
  intro H hH
  rw [Measure.map_apply_of_aemeasurable hχ hH, Measure.restrict_apply' hU.measurableSet,
    withDensity_apply _ hH, Measure.restrict_restrict hH]
  let V := H ∩ ball
  have hV : MeasurableSet V := hH.inter Metric.isOpen_ball.measurableSet
  have hVΩ : V ⊆ Ω := fun _ hw => hBall hw.2
  let A := coordAt q L ⁻¹' H ∩ U
  have hImage : source '' A = ψ '' V := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨coordAt q L p, ⟨hp.1, hp.2.2⟩, congrArg source (point_inverse q L hp.2.1)⟩
    · rintro ⟨w, hw, rfl⟩
      have hIn : pointAt q L w ∈ U := coord_in_domain q L hw.2 (hVΩ hw)
      refine ⟨pointAt q L w, ⟨?_, hIn⟩, rfl⟩
      change coordAt q L (pointAt q L w) ∈ H
      rw [coord_inverse q L (hVΩ hw)]
      exact hw.1
  have hDeriv (w : E3) (hw : w ∈ V) : HasFDerivWithinAt ψ (fderiv ℝ ψ w) V w :=
    (hψDiff _ (hVΩ hw)).hasFDerivAt.hasFDerivWithinAt
  have hImageMeas : MeasurableSet (ψ '' V) :=
    measurable_image_of_fderivWithin hV hDeriv (hψInj.mono hVΩ)
  have hImageDomain : ψ '' V ⊆ domain := by
    rintro y ⟨w, hw, rfl⟩
    exact hTarget _ (hVΩ hw)
  change μ A = ∫⁻ w in V, ENNReal.ofReal (ρ w) ∂(volume : Measure E3)
  calc
    μ A = (Measure.map source μ) (source '' A) := by
      rw [(source_coordinates_embedding K).map_apply, (source_coordinates_embedding K).injective.preimage_image]
    _ = ∫⁻ y in ψ '' V, ENNReal.ofReal (ρ₀ y) ∂(volume : Measure E3) := by
      rw [hImage, SourceCoordinateDensity.map_measure_eq, withDensity_apply _ hImageMeas,
        Measure.restrict_restrict hImageMeas, Set.inter_eq_left.mpr hImageDomain]
    _ = _ := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E3) hV hDeriv
        (hψInj.mono hVΩ)]
      apply setLIntegral_congr_fun hV
      intro w _
      exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

open private chartRead Gamma chart_vector_smooth_in_fixed_chart coordinate_field_smooth_at
  actual_jet_of_fixed_chart_directions from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
open FirstCovariantTensor (tensorEvaluation_mdifferentiableAt)
open OriginalEndScalarOneFormCurlIsItsActualChartDerivative
  (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative)

private abbrev ScalarForm (K : Representative) := (p : P3 K) → TangentSpace I3 p →L[ℝ] ℝ

private def formTensor {K : Representative} (a : ScalarForm K) :
    Tensor (n := 3) (V := Bundle.Trivial (P3 K) ℝ) 1 :=
  fun p => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace I3 p) ℝ (0 : Fin 1) (a p)

private def rowsOf (J : J3) : Rows3 :=
  WithLp.toLp 2 ((WithLp.toLp 2 (![J (1,2) - J (2,1), J (2,0) - J (0,2),
    J (0,1) - J (1,0)] : Fin 3 → ℝ) : E3), -(∑ i : Fin 3, J (i,i)))

private theorem rowsOf_zero : rowsOf 0 = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [rowsOf]
  · simp [rowsOf]

private theorem rows_continuous {P : Type} [TopologicalSpace P] {F : P → J3}
    (h : ∀ ij : Fin 3 × Fin 3, Continuous (fun p => F p ij)) :
    Continuous (rowsOf ∘ F) := by
  apply (WithLp.prod_continuous_toLp 2 E3 ℝ).comp
  refine Continuous.prodMk ?_ ?_
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (h (1,2)).sub (h (2,1))
    · exact (h (2,0)).sub (h (0,2))
    · exact (h (0,1)).sub (h (1,0))
  · exact (continuous_finsetSum _ (fun i _ => h (i,i))).neg

private theorem physical_form_continuous {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (hT : SmoothTensor ℝ (formTensor a)) :
    Continuous (fun p => (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (n : ℝ) 1 p i)) : E3)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro p
  let X (_ : Fin 1) := fun x : P3 K => patchedConeFrame K (n : ℝ) 1 x i
  have hX (j : Fin 1) : MDifferentiableAt I3 I3.tangent
      (fun x => (⟨x, X j x⟩ : TangentBundle I3 (P3 K))) p :=
    (patchedConeFrame_contMDiff K hn 1 i).mdifferentiableAt (by simp)
  have hEval := tensorEvaluation_mdifferentiableAt ℝ (formTensor a) hT p X hX
  exact ((mdifferentiableAt_trivial_section_iff I3 ℝ (fun x => formTensor a x (fun j => X j x)) p).mp
    hEval).continuousAt

private theorem physical_jet_continuous {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (hT : SmoothTensor ℝ (formTensor a)) (i j : Fin 3) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P3 K) I3 ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    Continuous (fun p => jetAt ℝ g D (formTensor a) 1 p ![e p i, e p j]) := by
  intro g D e
  apply continuous_iff_continuousAt.mpr
  intro q
  let c := ext q
  let C := chartRead a q
  let X (k : Fin 3) (y : E3) := chartVector q (fun p => e p k) y
  let J (y : E3) := fderiv ℝ C y (X i y) (X j y) - C y (Gamma g q y (X i y) (X j y))
  have hOpen : IsOpen c.target := isOpen_extChartAt_target (I := I3) q
  have hSource : q ∈ c.source := mem_extChartAt_source q
  have hTarget : c q ∈ c.target := c.map_source hSource
  have hCoeff : ContDiffOn ℝ ∞ C c.target :=
    (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn a hT q).1
  have hX (k : Fin 3) : ContinuousOn (X k) c.target :=
    (chart_vector_smooth_in_fixed_chart q (fun p => e p k)
      (patchedConeFrame_contMDiff K hn 1 k)).continuousOn
  have hΓ : ContinuousOn (fun y => Gamma g q y (X i y) (X j y)) c.target := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro k
    apply continuousOn_finsetSum
    intro l _
    apply continuousOn_finsetSum
    intro m _
    exact ((ChartLeviCivita.christoffel_smooth g q k l m).continuousOn.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_continuousOn (hX i))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp_continuousOn (hX j))
  have hCDeriv : ContDiffOn ℝ ∞ (fderiv ℝ C) c.target := hCoeff.fderiv_of_isOpen hOpen (by simp)
  have hLoc : ContinuousOn J c.target :=
    ((hCDeriv.continuousOn.clm_apply (hX i)).clm_apply
      (hX j)).sub (hCoeff.continuousOn.clm_apply hΓ)
  have hEquality (y : E3) (hy : y ∈ c.target) :
      jetAt ℝ g D (formTensor a) 1 (c.symm y) ![e (c.symm y) i, e (c.symm y) j] = J y := by
    let d := mfderiv Iₑ I3 c.symm y
    have hBack (k : Fin 3) : d (X k y) = e (c.symm y) k := by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I3) hy
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      exact DFunLike.congr_fun h (e (c.symm y) k)
    have hFixed := actual_jet_of_fixed_chart_directions g a hT q y (X i y) (X j y) hy
    change jetAt ℝ g D (formTensor a) 1 (c.symm y) ![d (X i y), d (X j y)] =
      fderiv ℝ (fun y' => C y' (X j y)) y (X i y) - C y (Gamma g q y (X i y) (X j y)) at hFixed
    rw [hBack i, hBack j] at hFixed
    have hCoeffAt := ((hCoeff y hy).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
    let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (X j y)
    have h := (ev.hasFDerivAt.comp y hCoeffAt.hasFDerivAt).fderiv
    exact hFixed.trans (congrArg (fun z => z - C y (Gamma g q y (X i y) (X j y)))
      (DFunLike.congr_fun h (X i y)))
  have hChart : ContinuousAt c q := (continuousOn_extChartAt q q hSource).continuousAt
    ((isOpen_extChartAt_source q).mem_nhds hSource)
  refine ((hLoc (c q) hTarget).continuousAt (hOpen.mem_nhds hTarget)).comp hChart |>.congr ?_
  filter_upwards [(isOpen_extChartAt_source q).mem_nhds hSource] with p hp
  change J (c p) = jetAt ℝ g D (formTensor a) 1 p ![e p i, e p j]
  have h := hEquality (c p) (c.map_source hp)
  rw [c.left_inv hp] at h
  exact h.symm

private theorem form_jet_zero_of_zero_germ {K : Representative}
    (g : SmoothMetric (n := 3) (P3 K)) (a : ScalarForm K) (p : P3 K)
    (h : ∀ᶠ x in 𝓝 p, a x = 0)
    (v : Fin 2 → TangentSpace I3 p) :
    jetAt ℝ g (trivialNativeCovariantDerivative (M := P3 K) I3 ℝ) (formTensor a) 1 p v = 0 := by
  let T := formTensor a
  let D := trivialNativeCovariantDerivative (M := P3 K) I3 ℝ
  let X (i : Fin 2) := FiberBundle.extend E3 (v i)
  let σ (x : P3 K) := T x (fun j : Fin 1 => X j.succ x)
  have hT : ∀ᶠ x in 𝓝 p, T x = 0 := h.mono (fun x hx => by ext w; simp [T, formTensor, hx])
  have hσ : σ =ᶠ[𝓝 p] (fun _ => 0) := hT.mono (fun x hx => by simp [σ, hx])
  have hDer := hσ.mfderiv_eq (I := I3) (I' := 𝓘(ℝ,ℝ))
  have hD : D σ p (X 0 p) = 0 := by
    rw [trivialNativeCovariantDerivative_apply, mvfderiv, hDer, mfderiv_const]
    simp
  change D σ p (X 0 p) - ∑ i : Fin 1,
    T p (fun j => Function.update (fun k : Fin 1 => X k.succ) i
      (leviCivitaFormula g (X i.succ) (X 0)) j p) = 0
  simp [hD, hT.self_of_nhds]

private theorem coordinate_frame_bound {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : P3 K) (L : E3 ≃L[ℝ] E3) (r : ℝ) (hr : 0 < r)
    (ht : ∀ w ∈ Metric.closedBall (0 : E3) r, shift q L w ∈ (ext q).target) :
    let t := fun (w : E3) (i : Fin 3) => mfderiv Iₑ I3 (ext q).symm (shift q L w) (L (basis3 i))
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ScalarForm K) (w : E3), w ∈ Metric.closedBall 0 r →
      ‖(WithLp.toLp 2 (fun i => a (pointAt q L w) (t w i)) : E3)‖ ≤
        A * ‖(WithLp.toLp 2 (fun i => a (pointAt q L w) (patchedConeFrame K (n : ℝ) 1
          (pointAt q L w) i)) : E3)‖ := by
  intro t
  let Ω := shift q L ⁻¹' (ext q).target
  let Z (w : E3) (i j : Fin 3) := patchedConeCoframe K (n : ℝ) 1 (pointAt q L w) j (t w i)
  have hZ (i j : Fin 3) : ContinuousOn (fun w => Z w i j) Ω := by
    intro w hw
    let X := nativeChartCoordinateField I3 q (L (basis3 i))
    have hOn : ContMDiffOn I3 I3.tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle I3 (P3 K))) (ext q).source :=
      fun p hp => (coordinate_field_smooth_at q (L (basis3 i)) hp).contMDiffWithinAt
    have hSec := hOn.comp (point_contMDiffOn q L) (fun y hy => (ext q).map_target hy)
    have hRead := ((patchedConeCoframe_contMDiff K hn 1 j).comp_contMDiffOn hSec).continuousOn
    apply (hRead.congr (fun y hy => ?_)) w hw
    change patchedConeCoframe K (n : ℝ) 1 (pointAt q L y) j (t y i) =
      patchedConeCoframe K (n : ℝ) 1 (pointAt q L y) j (X (pointAt q L y))
    have hXEq : X (pointAt q L y) = t y i :=
      nativeChartCoordinateField_inverseChart I3 q (L (basis3 i)) hy
    rw [hXEq]
  have hZWhole : ContinuousOn Z Ω := continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hZ i))
  obtain ⟨wmax, _, hmax⟩ := (isCompact_closedBall (0 : E3) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ (hZWhole.norm.mono ht)
  let C := ‖Z wmax‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨9 * C, by positivity, ?_⟩
  intro a w hw
  let p := pointAt q L w
  let u : E3 := WithLp.toLp 2 (fun i => a p (t w i))
  let α : E3 := WithLp.toLp 2 (fun j => a p (patchedConeFrame K (n : ℝ) 1 p j))
  have hZBound (i j : Fin 3) : |Z w i j| ≤ C := by
    calc
      |Z w i j| ≤ ‖Z w i‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Z w i) j
      _ ≤ ‖Z w‖ := norm_le_pi_norm (Z w) i
      _ ≤ ‖Z wmax‖ := hmax hw
      _ ≤ C := by dsimp only [C]; linarith
  have hEntry (i : Fin 3) : ‖u i‖ ≤ 3 * C * ‖α‖ := by
    have hRead : u i = ∑ j : Fin 3, Z w i j * α j := by
      have h := congrArg (a p) (patchedConeFrame_expansion K hn 1 p (t w i))
      simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
    rw [Real.norm_eq_abs, hRead]
    calc
      |∑ j : Fin 3, Z w i j * α j| ≤ ∑ j : Fin 3, |Z w i j * α j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, C * ‖α‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hZBound i j) (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le α j)
          (abs_nonneg _) hC.le
      _ = _ := by rw [Fin.sum_univ_three]; ring
  have hAxes : u = ∑ i : Fin 3, u i • basis3 i := by
    simpa only [EuclideanSpace.basisFun_repr] using (basis3.sum_repr u).symm
  change ‖u‖ ≤ 9 * C * ‖α‖
  calc
    ‖u‖ = ‖∑ i : Fin 3, u i • basis3 i‖ := congrArg norm hAxes
    _ ≤ ∑ i : Fin 3, ‖u i • basis3 i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, 3 * C * ‖α‖ := Finset.sum_le_sum (fun i _ => by
      simpa only [norm_smul, basis3.norm_eq_one, mul_one] using hEntry i)
    _ = _ := by rw [Fin.sum_univ_three]; ring

private theorem compact_continuous_extension {Y : Type} [TopologicalSpace Y] [Zero Y]
    {f : E3 → Y} {B S : Set E3} (hB : IsOpen B) (hS : IsCompact S) (hSB : S ⊆ B)
    (hLoc : ContinuousOn f B) (hZero : ∀ w ∉ S, f w = 0) : Continuous f ∧ HasCompactSupport f := by
  refine ⟨continuous_iff_continuousAt.mpr ?_, HasCompactSupport.intro hS hZero⟩
  intro w
  by_cases hw : w ∈ B
  · exact (hLoc w hw).continuousAt (hB.mem_nhds hw)
  · have hConst : ContinuousAt (fun _ : E3 => (0 : Y)) w := continuousAt_const
    refine hConst.congr_of_eventuallyEq ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds (show w ∉ S from fun h => hw (hSB h))] with x hx
    exact hZero x hx

private theorem compact_smooth_extension {f : E3 → ℝ} {B S : Set E3}
    (hB : IsOpen B) (hS : IsCompact S) (hSB : S ⊆ B)
    (hLoc : ContDiffOn ℝ ∞ f B) (hZero : ∀ w ∉ S, f w = 0) :
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.intro hS hZero⟩
  intro w
  by_cases hw : w ∈ B
  · exact (hLoc w hw).contDiffAt (hB.mem_nhds hw)
  · have hConst : ContDiffAt ℝ ∞ (fun _ : E3 => (0 : ℝ)) w := contDiffAt_const
    refine hConst.congr_of_eventuallyEq ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds (show w ∉ S from fun h => hw (hSB h))] with x hx
    exact hZero x hx

private theorem weighted_chart_l2_lower {K : Representative} {Y : Type}
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure (P3 K)) (χ : P3 K → E3) {U : Set (P3 K)} {B : Set E3}
    (hU : MeasurableSet U) (hB : MeasurableSet B) (hχ : AEMeasurable χ (μ.restrict U))
    (ρ : E3 → ℝ) (m : ℝ) (hm : 0 < m) (hlow : ∀ w ∈ B, m ≤ ρ w)
    (hMap : Measure.map χ (μ.restrict U) =
      ((volume : Measure E3).restrict B).withDensity (fun w => ENNReal.ofReal (ρ w)))
    (f : E3 → Y) (g : P3 K → Y) (hf : Continuous f)
    (hfLp : MemLp f 2 (volume : Measure E3)) (hg : MemLp g 2 μ)
    (hfSupp : f.support ⊆ B) (hgSupp : g.support ⊆ U)
    (hfg : ∀ p ∈ U, f (χ p) = g p) :
    ‖hfLp.toLp f‖ ≤ (Real.sqrt m)⁻¹ * ‖hg.toLp g‖ := by
  let ν₀ := (volume : Measure E3).restrict B
  let ν := Measure.map χ (μ.restrict U)
  let lower := ENNReal.ofReal m
  have hLower : lower • ν₀ ≤ ν := by
    change lower • ν₀ ≤ Measure.map χ (μ.restrict U)
    rw [← withDensity_const, hMap]
    refine Measure.le_iff.mpr ?_
    intro H hH
    simp only [withDensity_apply _ hH, ν₀, Measure.restrict_restrict hH]
    apply setLIntegral_mono' (hH.inter hB)
    intro w hw
    exact ENNReal.ofReal_le_ofReal (hlow w hw.2)
  have hEq : f ∘ χ =ᵐ[μ.restrict U] g := (ae_restrict_mem hU).mono hfg
  have hfν : MemLp f 2 ν :=
    (memLp_map_measure_iff (hf.measurable.aestronglyMeasurable) hχ).mpr
      ((memLp_congr_ae hEq).mpr (MemLp.restrict U hg))
  have hDom : (eLpNorm f 2 (lower • ν₀)).toReal ≤ (eLpNorm f 2 ν).toReal :=
    ENNReal.toReal_mono hfν.eLpNorm_ne_top (eLpNorm_mono_measure f hLower)
  have hEqLeft : (eLpNorm f 2 (lower • ν₀)).toReal = Real.sqrt m * ‖hfLp.toLp f‖ := by
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hm) f 2 ν₀,
      smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hm.le,
      Lp.norm_toLp, eLpNorm_restrict_eq_of_support_subset hfLp.aestronglyMeasurable hfSupp,
      Real.sqrt_eq_rpow]
    norm_num
  have hEqRight : (eLpNorm f 2 ν).toReal = ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp, eLpNorm_map_measure hfν.aestronglyMeasurable hχ,
      eLpNorm_congr_ae hEq, eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hgSupp]
  rw [hEqLeft, hEqRight] at hDom
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hm)).mpr (by simpa only [mul_comm] using hDom)

private theorem toLp_norm_le_of_pointwise {Y Z : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {f : E3 → Y} {g : E3 → Z} (hf : MemLp f 2 (volume : Measure E3))
    (hg : MemLp g 2 (volume : Measure E3)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w, ‖f w‖ ≤ A * ‖g w‖) : ‖hf.toLp f‖ ≤ A * ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal hA, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall h) 2)

private theorem compact_chart_read {K : Representative} {Y : Type} [TopologicalSpace Y] [Zero Y]
    (q : P3 K) (L : E3 ≃L[ℝ] E3) (r : ℝ) {S : Set (P3 K)}
    (hS : IsCompact S) (hSU : S ⊆ chartDomain q L r)
    (ht : ∀ w ∈ Metric.closedBall (0 : E3) r, shift q L w ∈ (ext q).target)
    (f : P3 K → Y) (hf : Continuous f) (hfZero : ∀ p ∉ S, f p = 0) :
    let B := Metric.ball (0 : E3) r
    let F := fun w : E3 => if w ∈ B then f (pointAt q L w) else 0
    Continuous F ∧ HasCompactSupport F ∧ F.support ⊆ B ∧
      ∀ p ∈ chartDomain q L r, F (coordAt q L p) = f p := by
  classical
  intro B F
  have hSχ : IsCompact (coordAt q L '' S) := hS.image_of_continuousOn
    ((coord_continuousOn q L).mono (fun p hp => (hSU hp).1))
  have hSB : coordAt q L '' S ⊆ B := by
    rintro w ⟨p, hp, rfl⟩
    exact (hSU hp).2
  have hFZero (w : E3) (hw : w ∉ coordAt q L '' S) : F w = 0 := by
    by_cases hwB : w ∈ B
    · have hwT := ht w (Metric.ball_subset_closedBall hwB)
      have hOut : pointAt q L w ∉ S := fun h => hw ⟨pointAt q L w, h, coord_inverse q L hwT⟩
      simp only [F, ite_eq_left hwB, hfZero _ hOut]
    · exact ite_eq_right hwB
  have hFLoc : ContinuousOn F B := by
    apply (hf.comp_continuousOn ((point_contMDiffOn q L).continuousOn.mono
      (fun w hw => ht w (Metric.ball_subset_closedBall hw)))).congr
    intro w hw
    exact ite_eq_left hw
  obtain ⟨hFC, hFS⟩ := compact_continuous_extension Metric.isOpen_ball hSχ hSB hFLoc hFZero
  refine ⟨hFC, hFS, (Function.support_subset_iff'.mpr hFZero).trans hSB, ?_⟩
  intro p hp
  change (if coordAt q L p ∈ B then f (pointAt q L (coordAt q L p)) else 0) = f p
  rw [ite_eq_left (show coordAt q L p ∈ B from hp.2), point_inverse q L hp.1]

set_option maxHeartbeats 11000000 in
theorem the_same_original_end_cone_compact_charts_have_their_actual_first_jet_estimate :
    ExpectedWholeB2361 := by
  classical
  intro K n hn P E V W μ g e D basis s ρ₀ rows q c x
  obtain ⟨L, r₀, B₀, hr₀, hB₀, hAxes, hTarget₀, hActual⟩ :=
    the_same_original_end_cone_local_rows_have_their_actual_flat_perturbation K n hn q
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hSmall : Metric.closedBall (0 : E) r ⊆ Metric.closedBall 0 r₀ :=
    Metric.closedBall_subset_closedBall (half_le_self hr₀.le)
  have ht (w : E) (hw : w ∈ Metric.closedBall 0 r) : shift q L w ∈ c.target :=
    hTarget₀ w (hSmall hw)
  obtain ⟨m, M, hm, hM, hDensity, hMap⟩ := normalized_measure n hn q L r hr ht
  obtain ⟨A, hA, hFrame⟩ := coordinate_frame_bound n hn q L r hr ht
  let factor := (Real.sqrt m)⁻¹
  have hfactor : 0 < factor := inv_pos.2 (Real.sqrt_pos.2 hm)
  let C := 2 * factor * (1 + B₀ * A)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨L, r, m, M, C, hr, hm, hM, hC, hAxes, ?_⟩
  intro z chart U ψ ρ
  refine ⟨fun w hw => ⟨ht w hw, hDensity w hw⟩, hMap, ?_⟩
  intro a T hT hSupport coef du α Q
  obtain ⟨S, hS, hSU, hZero⟩ := hSupport
  let B := Metric.ball (0 : E) r
  let Sχ := chart '' S
  let A₀ (i : Fin 3) (w : E) :=
    a (pointAt q L w) (mfderiv Iₑ I3 c.symm (z w) (L (basis i)))
  let u₀ (w : E) : E := WithLp.toLp 2 (fun i => A₀ i w)
  let J₀ (w : E) : V := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    fderiv ℝ (A₀ ij.2) w (basis ij.1))
  have hBU : B ⊆ Metric.closedBall (0 : E) r := Metric.ball_subset_closedBall
  have hSχ : IsCompact Sχ := hS.image_of_continuousOn
    ((coord_continuousOn q L).mono (fun p hp => (hSU hp).1))
  have hSχB : Sχ ⊆ B := by
    rintro w ⟨p, hp, rfl⟩
    exact (hSU hp).2
  have hLocalEq (i : Fin 3) (w : E) (hw : w ∈ B) : coef i w = A₀ i w := ite_eq_left hw
  have hCoefZero (i : Fin 3) (w : E) (hw : w ∉ Sχ) : coef i w = 0 := by
    by_cases hwB : w ∈ B
    · have hOut : pointAt q L w ∉ S := fun h =>
        hw ⟨pointAt q L w, h, coord_inverse q L (ht w (hBU hwB))⟩
      rw [hLocalEq i w hwB]
      change a (pointAt q L w) _ = 0
      simp only [hZero _ hOut, _root_.zero_apply]
    · exact ite_eq_right hwB
  have hCoef (i : Fin 3) : ContDiff ℝ ∞ (coef i) ∧ HasCompactSupport (coef i) := by
    apply compact_smooth_extension Metric.isOpen_ball hSχ hSχB _ (hCoefZero i)
    exact (((hActual a hT).1 i).mono (hBU.trans hSmall)).congr (hLocalEq i)
  refine ⟨hCoef, ?_⟩
  have hU : IsOpen U := chart_domain_open q L r
  have hχ : AEMeasurable chart (μ.restrict U) :=
    ((coord_continuousOn q L).mono inter_subset_left).aemeasurable hU.measurableSet
  have hMapUniv : Measure.map chart (μ.restrict U) univ = (μ.restrict U) univ := by
    rw [Measure.map_apply_of_aemeasurable hχ MeasurableSet.univ, preimage_univ]
  have hMapChart : Measure.map chart (μ.restrict U) =
      ((volume : Measure E).restrict B).withDensity (fun w => ENNReal.ofReal (ρ w)) := hMap
  have hν : (μ.restrict U) univ < ⊤ := by
    rw [← hMapUniv, hMapChart, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      (∫⁻ w in B, ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ≤
          ∫⁻ _w in B, ENNReal.ofReal M ∂(volume : Measure E) :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet (fun w hw =>
          ENNReal.ofReal_le_ofReal (hDensity w (hBU hw)).2)
      _ < ⊤ := by rw [lintegral_const, Measure.restrict_apply_univ];
                   exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  let : IsFiniteMeasure (μ.restrict U) := ⟨hν⟩
  have hαC : Continuous α := physical_form_continuous n hn a hT
  have hQC : Continuous Q := rows_continuous (fun ij => physical_jet_continuous n hn a hT ij.1 ij.2)
  have hαZero (p : P) (hp : p ∉ S) : α p = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    change a p (e p i) = 0
    simp only [hZero p hp, _root_.zero_apply]
  have hQZero (p : P) (hp : p ∉ S) : Q p = 0 := by
    have hNear : ∀ᶠ y in 𝓝 p, a y = 0 := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hp] with y hy
      exact hZero y hy
    have hJ : (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        jetAt ℝ g D T 1 p ![e p ij.1,e p ij.2]) : V) = 0 := by
      apply WithLp.ofLp_injective 2
      funext ij
      exact form_jet_zero_of_zero_germ g a p hNear _
    change rowsOf _ = 0
    rw [hJ, rowsOf_zero]
  have hαRes : MemLp α 2 (μ.restrict U) :=
    hαC.memLp_of_hasCompactSupport (HasCompactSupport.intro hS hαZero)
  have hQRes : MemLp Q 2 (μ.restrict U) :=
    hQC.memLp_of_hasCompactSupport (HasCompactSupport.intro hS hQZero)
  have hα : MemLp α 2 μ := by
    have hEq : U.indicator α = α := Set.indicator_eq_self.mpr
      ((Function.support_subset_iff'.mpr hαZero).trans hSU)
    rw [← hEq]
    exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hαRes
  have hQ : MemLp Q 2 μ := by
    have hEq : U.indicator Q = Q := Set.indicator_eq_self.mpr
      ((Function.support_subset_iff'.mpr hQZero).trans hSU)
    rw [← hEq]
    exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hQRes
  let F (w : E) : W := if w ∈ B then Q (pointAt q L w) else 0
  let H (w : E) : E := if w ∈ B then α (pointAt q L w) else 0
  obtain ⟨hFC, hFS, hFB, hFRead⟩ := compact_chart_read q L r hS hSU ht Q hQC hQZero
  obtain ⟨hHC, hHS, hHB, hHRead⟩ := compact_chart_read q L r hS hSU ht α hαC hαZero
  have hF : MemLp F 2 (volume : Measure E) := hFC.memLp_of_hasCompactSupport hFS
  have hH : MemLp H 2 (volume : Measure E) := hHC.memLp_of_hasCompactSupport hHS
  have hFBound := weighted_chart_l2_lower μ chart hU.measurableSet Metric.isOpen_ball.measurableSet
    hχ ρ m hm (fun w hw => (hDensity w (hBU hw)).1) hMap F Q hFC hF hQ hFB
    ((Function.support_subset_iff'.mpr hQZero).trans hSU) hFRead
  have hHBound := weighted_chart_l2_lower μ chart hU.measurableSet Metric.isOpen_ball.measurableSet
    hχ ρ m hm (fun w hw => (hDensity w (hBU hw)).1) hMap H α hHC hH hα hHB
    ((Function.support_subset_iff'.mpr hαZero).trans hSU) hHRead
  obtain ⟨hu, hdu, _, _, hFlat⟩ :=
    the_same_original_end_flat_scalar_curl_div_controls_its_actual_first_jet coef hCoef
  let u (w : E) : E := WithLp.toLp 2 (fun i => coef i w)
  have hP (w : E) : ‖F w - rows (du w)‖ ≤ (1/2 : ℝ) * ‖du w‖ + B₀ * ‖u w‖ := by
    by_cases hw : w ∈ B
    · have heq (i : Fin 3) : coef i =ᶠ[𝓝 w] A₀ i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
        exact hLocalEq i y hy
      have hD : du w = J₀ w := by
        apply WithLp.ofLp_injective 2
        funext ij
        change fderiv ℝ (coef ij.2) w (basis ij.1) = fderiv ℝ (A₀ ij.2) w (basis ij.1)
        rw [(heq ij.2).fderiv_eq]
      have hV : u w = u₀ w := by
        apply WithLp.ofLp_injective 2
        funext i
        exact hLocalEq i w hw
      rw [show F w = Q (pointAt q L w) from ite_eq_left hw, hD, hV]
      exact (hActual a hT).2 w (hSmall (hBU hw))
    · have hwS : w ∉ Sχ := fun hx => hw (hSχB hx)
      have hD : du w = 0 := by
        apply WithLp.ofLp_injective 2
        funext ij
        have heq : coef ij.2 =ᶠ[𝓝 w] (fun _ => 0) := by
          filter_upwards [hSχ.isClosed.isOpen_compl.mem_nhds hwS] with y hy
          exact hCoefZero ij.2 y hy
        change fderiv ℝ (coef ij.2) w (basis ij.1) = 0
        rw [heq.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
      have hRowZero : rows (0 : V) = 0 := rowsOf_zero
      rw [show F w = 0 from ite_eq_right hw, hD, hRowZero]
      simpa only [sub_zero, norm_zero, mul_zero, zero_add] using
        mul_nonneg hB₀ (norm_nonneg (u w))
  have hUPoint (w : E) : ‖u w‖ ≤ A * ‖H w‖ := by
    by_cases hw : w ∈ B
    · have heq : u w = u₀ w := by
        apply WithLp.ofLp_injective 2
        funext i
        exact hLocalEq i w hw
      rw [heq, show H w = α (pointAt q L w) from ite_eq_left hw]
      exact hFrame a w (hBU hw)
    · have hUZero : u w = 0 := by
        apply WithLp.ofLp_injective 2
        funext i
        exact ite_eq_right hw
      rw [hUZero, show H w = 0 from ite_eq_right hw]
      simp
  have hUNorm := toLp_norm_le_of_pointwise hu hH hA.le hUPoint
  have hEstimate := hFlat F hF B₀ hB₀ (Filter.Eventually.of_forall hP)
  refine ⟨hdu, hα, hQ, ?_⟩
  calc
    _ ≤ 2 * (‖hF.toLp F‖ + B₀ * ‖hu.toLp u‖) := hEstimate
    _ ≤ 2 * (factor * ‖hQ.toLp Q‖ + B₀ * (A * (factor * ‖hα.toLp α‖))) :=
      mul_le_mul_of_nonneg_left (add_le_add hFBound (mul_le_mul_of_nonneg_left
        (hUNorm.trans (mul_le_mul_of_nonneg_left hHBound hA.le)) hB₀)) (by norm_num)
    _ = 2 * factor * (‖hQ.toLp Q‖ + (B₀ * A) * ‖hα.toLp α‖) := by ring
    _ ≤ C * (‖hQ.toLp Q‖ + ‖hα.toLp α‖) := by
      have hBA : 0 ≤ B₀ * A := mul_nonneg hB₀ hA.le
      have hs₁ : ‖hQ.toLp Q‖ ≤ (1 + B₀ * A) * ‖hQ.toLp Q‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      have hs₂ : (B₀ * A) * ‖hα.toLp α‖ ≤ (1 + B₀ * A) * ‖hα.toLp α‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      calc
        _ ≤ (2 * factor) * ((1 + B₀ * A) * ‖hQ.toLp Q‖ +
            (1 + B₀ * A) * ‖hα.toLp α‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (by positivity)
        _ = _ := by dsimp only [C]; ring

end KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
