import KnotHolonomy.ProofExecution20261113.OriginalScalarFullAxisLpPullbackUsesItsActualMeasure
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

noncomputable section
open Set Function Manifold Bundle Filter MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2327 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let E := Model 4;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let coverMap := ASDGeometry.uniformizingMap G ν C;
    let x₀ := C.chart.symm (Completion.surfaceMap disk s);
    let V := (volume : Measure E);
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := (V.withDensity (fun z => ENNReal.ofReal (ρ z))).restrict U;
    ∃ (O : Set M), IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ C.chart.target ∧
      ∀ Q : Set M, IsCompact Q → Q ⊆ O →
      let L := U ∩ coverMap ⁻¹' Q;
      IsCompact L ∧ L ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧
      ∀ (β : F) (χ : M → ℝ) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        let γ := fun q : P => χ q.val • β q;
        (∀ q : M, q ∉ Q → χ q = 0) →
        ContDiffOn ℝ ∞ (χ ∘ coverMap) U →
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
        (∀ (k : ℤ) (z : E), z ∈ U → ∀ v : Fin 2 → E,
          lift (ASDAdjoint.deckCoordinates ν k z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = lift z v) →
        CovariantSobolev.SmoothTensor ℝ (tensor γ) →
        ∀ (h₀ : MemLp (readZero γ) 2 μ) (h₁ : MemLp (readOne γ) 2 μ) (i : Fin 6),
        ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
          (∀ z ∈ U, f z = χ (coverMap z) *
            lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) ∧
          let derivative  := fun (k : Fin 4) (z : E) => fderiv ℝ f z (b k);
          (∀ k : Fin 4, tsupport (derivative k) ⊆ L) ∧
          ∃ (hf : MemLp f 2 V) (hd : ∀ k, MemLp (derivative k) 2 V) (hw : MemLp f 2 μc),
            ‖hf.toLp f‖ + (∑ k : Fin 4, ‖(hd k).toLp (derivative k)‖) + ‖hw.toLp f‖ ≤
              c * (‖h₀.toLp (readZero γ)‖ + ‖h₁.toLp (readOne γ)‖)


open private extend_cell_zero
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect
open private compact_density_lower_bound norm_volume_le
  from KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

private theorem norm_of_two_bounded_rows
    {X A B : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [NormedAddCommGroup B]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (v₀ : Lp A 2 μ) (v₁ : Lp B 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (‖v₀ x‖ + ‖v₁ x‖)) :
    ∃ H : MemLp f 2 μ, ‖H.toLp f‖ ≤ C * (‖v₀‖ + ‖v₁‖) := by
  let h₀ := (Lp.memLp v₀).norm
  let h₁ := (Lp.memLp v₁).norm
  let hSum := h₀.add h₁
  let hMajor := hSum.const_smul C
  have hMem : MemLp f 2 μ := hMajor.mono' hf h
  have hv₀ : ‖h₀.toLp (fun x => ‖v₀ x‖)‖ = ‖v₀‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable v₀)]
  have hv₁ : ‖h₁.toLp (fun x => ‖v₁ x‖)‖ = ‖v₁‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable v₁)]
  refine ⟨hMem, ?_⟩
  calc
    _ ≤ ‖hMajor.toLp (C • ((fun x => ‖v₀ x‖) + (fun x => ‖v₁ x‖)))‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono hMajor.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)
    _ = C * ‖h₀.toLp (fun x => ‖v₀ x‖) + h₁.toLp (fun x => ‖v₁ x‖)‖ := by
      rw [show hMajor.toLp _ = C • hSum.toLp _ from MemLp.toLp_const_smul C hSum,
        show hSum.toLp _ = h₀.toLp _ + h₁.toLp _ from MemLp.toLp_add h₀ h₁]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    _ ≤ _ := by
      rw [← hv₀, ← hv₁]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC

set_option linter.style.haveILetI false in
/-- The actual compact cutoff produces smooth compact coordinate rows, whose
weighted and ordinary first-order norms are controlled by the native graph rows. -/
theorem the_same_original_scalar_axis_cutoff_coordinates_have_their_actual_l2_bounds :
    ExpectedWholeB2327.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g
  letI : MeasurableSpace P := borel P
  intro μ E F Dref b e tensor readZero readOne hG s C U D φ j cover x₀ V ρ μc
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  obtain ⟨r, _, hBall, hOpenO, hCenterO, _, hLiftCompact⟩ :=
    OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover.the_same_original_scalar_axis_cutoffs_keep_their_actual_compact_full_cover
      S hG.metric.1 s (Set.univ : Set E) isOpen_univ (Set.mem_univ x₀)
  let O := cover '' Metric.ball x₀ r
  have hOTarget : O ⊆ C.chart.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact C.chart.map_source (hBall (Metric.ball_subset_closedBall hy)).1
  let μfull := V.withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap (fun z : D => z.val) μfull
  obtain ⟨_, _, _, hρSmooth, hρPos, hφ, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  let Z := EuclideanSpace ℝ (Fin 6)
  let Y := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
  obtain ⟨hRestrict, A₀, hA₀, _, hRead₀, _⟩ :=
    OriginalScalarFullAxisLpPullbackUsesItsActualMeasure.the_same_original_scalar_full_axis_lp_pullback_uses_its_actual_measure
      S hG s Z
  obtain ⟨_, A₁, hA₁, _, hRead₁, _⟩ :=
    OriginalScalarFullAxisLpPullbackUsesItsActualMeasure.the_same_original_scalar_full_axis_lp_pullback_uses_its_actual_measure
      S hG s Y
  have hDMeas : MeasurableSet (D : Set E) := (original_off_axis_source_isOpen G ν C).measurableSet
  have hMap : Measure.map (fun z : D => z.val) μd = μc :=
    (map_comap_subtype_coe hDMeas μfull).trans hRestrict
  have hCoverAE {p : E → Prop} : (∀ᵐ z ∂μc, p z) ↔ ∀ᵐ z ∂μd, p z.val := by
    rw [← hMap]
    exact (MeasurableEmbedding.subtype_coe hDMeas).ae_map_iff
  have hPhysicalAE {p : P → Prop} (h : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂μd, p (φ z) :=
    hφ.quasiMeasurePreserving.ae (ae_mono Measure.restrict_le_self h)
  refine ⟨O, hOpenO, hCenterO, hOTarget, ?_⟩
  intro Q hQ hQO L
  obtain ⟨hL, _, _, hCut⟩ := hLiftCompact Q hQ hQO
  have hLU : L ⊆ U := inter_subset_left
  obtain ⟨C₀, hC₀, hNative⟩ :=
    OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds.the_same_original_scalar_axis_coordinate_rows_have_their_actual_physical_bounds
      S hG s L hL hLU
  obtain ⟨d, hd, hdρ⟩ := compact_density_lower_bound hL hLU hρSmooth.continuous.continuousOn
    (fun z _ => hρPos z)
  let a := ((ENNReal.ofReal d) ^ (1 / 2 : ℝ)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let c := (5 * a + 1) * C₀
  have hc : 0 < c := mul_pos (by linarith only [ha]) hC₀
  refine ⟨hL, hLU, c, hc, ?_⟩
  intro β χ lift γ hχZero hχSmooth hLiftSmooth hLift hDeck hSmooth h₀ h₁ i
  let α := fun z : E => χ (cover z) • lift z
  obtain ⟨hα, hαZero, hαRead, _⟩ := hCut χ β lift hχZero hχSmooth hLiftSmooth hLift hDeck
  let v : Fin 2 → E := ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]
  let raw : E → ℝ := fun z => α z v
  let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ v).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
  have hRaw : ContDiffOn ℝ ∞ raw U := ev.contDiff.comp_contDiffOn hα
  have hRawZero (z : E) (hz : z ∈ U) (hzL : z ∉ L) : raw z = 0 := by
    change α z v = 0
    have hZero : α z = 0 := hαZero z hz hzL
    rw [hZero]
    rfl
  let f := U.indicator raw
  obtain ⟨hF, hFCompact, hFSupp⟩ := extend_cell_zero U L hU hL hLU raw hRaw hRawZero
  have hFVal (z : E) (hz : z ∈ U) : f z = raw z := Set.indicator_of_mem hz raw
  have hOriginalVal (z : E) (hz : z ∈ U) : f z = χ (cover z) * lift z v := by
    rw [hFVal z hz]
    rfl
  let derivative (k : Fin 4) (z : E) := fderiv ℝ f z (b k)
  have hDF (k : Fin 4) : Continuous (derivative k) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerivativeSupp (k : Fin 4) : tsupport (derivative k) ⊆ L := by
    have hSubset : Function.support (derivative k) ⊆ Function.support (fderiv ℝ f) := by
      intro z hz
      contrapose! hz
      exact Function.notMem_support.mpr (by
        change fderiv ℝ f z (b k) = 0
        rw [Function.notMem_support.mp hz, zero_apply])
    exact (closure_mono hSubset).trans ((tsupport_fderiv_subset ℝ).trans hFSupp)
  have hFVol : MemLp f 2 V := hF.continuous.memLp_of_hasCompactSupport hFCompact
  have hDVol (k : Fin 4) : MemLp (derivative k) 2 V :=
    (hDF k).memLp_of_hasCompactSupport (hL.of_isClosed_subset isClosed_closure (hDerivativeSupp k))
  let X₀ := h₀.toLp (readZero γ)
  let X₁ := h₁.toLp (readOne γ)
  let w₀ := A₀ X₀
  let w₁ := A₁ X₁
  have hNorm₀ : ‖w₀‖ ≤ ‖X₀‖ :=
    (A₀.le_opNorm X₀).trans ((mul_le_mul_of_nonneg_right hA₀ (norm_nonneg _)).trans_eq (one_mul _))
  have hNorm₁ : ‖w₁‖ ≤ ‖X₁‖ :=
    (A₁.le_opNorm X₁).trans ((mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _)).trans_eq (one_mul _))
  have hBounds : ∀ᵐ z ∂μc, ‖f z‖ ≤ C₀ * (‖w₀ z‖ + ‖w₁ z‖) ∧
      ∀ k : Fin 4, ‖derivative k z‖ ≤ C₀ * (‖w₀ z‖ + ‖w₁ z‖) := by
    apply hCoverAE.mpr
    filter_upwards [hRead₀ X₀, hRead₁ X₁, hPhysicalAE h₀.coeFn_toLp, hPhysicalAE h₁.coeFn_toLp]
      with z hz₀ hz₁ hPhys₀ hPhys₁
    change w₀ z.val = X₀ (φ z) at hz₀
    change w₁ z.val = X₁ (φ z) at hz₁
    change X₀ (φ z) = readZero γ (φ z) at hPhys₀
    change X₁ (φ z) = readOne γ (φ z) at hPhys₁
    by_cases hzL : z.val ∈ L
    · obtain ⟨hV, hD⟩ := hNative γ α hSmooth hα hαRead z hzL i
      have hzU := hLU hzL
      have hNear : f =ᶠ[𝓝 z.val] raw := by
        filter_upwards [hU.mem_nhds hzU] with y hy using hFVal y hy
      rw [hz₀, hz₁, hPhys₀, hPhys₁]
      constructor
      · rw [Real.norm_eq_abs, hFVal z.val hzU]
        exact hV.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC₀.le)
      · intro k
        change ‖fderiv ℝ f z.val (b k)‖ ≤ _
        rw [Real.norm_eq_abs, hNear.fderiv_eq]
        exact hD k
    · have hNonneg : 0 ≤ C₀ * (‖w₀ z.val‖ + ‖w₁ z.val‖) :=
        mul_nonneg hC₀.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hFZero : f z.val = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hzL (hFSupp hz))
      constructor
      · simpa only [hFZero, norm_zero] using hNonneg
      · intro k
        have hDZero : derivative k z.val = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hz => hzL (hDerivativeSupp k hz))
        simpa only [hDZero, norm_zero] using hNonneg
  obtain ⟨hW, hWBound⟩ := norm_of_two_bounded_rows hF.continuous.aestronglyMeasurable
    w₀ w₁ C₀ hC₀.le (hBounds.mono fun _ hz => hz.1)
  have hEach (k : Fin 4) := norm_of_two_bounded_rows (hDF k).aestronglyMeasurable
    w₀ w₁ C₀ hC₀.le (hBounds.mono fun _ hz => hz.2 k)
  choose hDW hDWBound using hEach
  let R := ‖X₀‖ + ‖X₁‖
  have hWeighted (u : E → ℝ) (hu : MemLp u 2 μc)
      (hBound : ‖hu.toLp u‖ ≤ C₀ * (‖w₀‖ + ‖w₁‖)) : ‖hu.toLp u‖ ≤ C₀ * R :=
    hBound.trans (mul_le_mul_of_nonneg_left (add_le_add hNorm₀ hNorm₁) hC₀.le)
  have hUnweighted (u : E → ℝ) (hu : MemLp u 2 V) (hw : MemLp u 2 μc)
      (hSupport : tsupport u ⊆ L) (hBound : ‖hw.toLp u‖ ≤ C₀ * R) :
      ‖hu.toLp u‖ ≤ a * (C₀ * R) :=
    (norm_volume_le hU hρSmooth.continuous.measurable hLU hd.le hdρ hu
      (subset_closure.trans hSupport) hw).trans (mul_le_mul_of_nonneg_left hBound ha)
  have hWeightedF := hWeighted f hW hWBound
  have hUnweightedF := hUnweighted f hFVol hW hFSupp hWeightedF
  have hUnweightedDerivative (k : Fin 4) :=
    hUnweighted (derivative k) (hDVol k) (hDW k) (hDerivativeSupp k)
      (hWeighted (derivative k) (hDW k) (hDWBound k))
  have hDerivativeSum : (∑ k : Fin 4, ‖(hDVol k).toLp (derivative k)‖) ≤ 4 * (a * (C₀ * R)) := by
    calc
      _ ≤ ∑ _k : Fin 4, a * (C₀ * R) := Finset.sum_le_sum (fun k _ => hUnweightedDerivative k)
      _ = _ := by simp
  refine ⟨f, hF, hFSupp, hOriginalVal, hDerivativeSupp, hFVol, hDVol, hW, ?_⟩
  calc
    _ ≤ a * (C₀ * R) + 4 * (a * (C₀ * R)) + C₀ * R :=
      add_le_add (add_le_add hUnweightedF hDerivativeSum) hWeightedF
    _ = c * R := by dsimp only [c]; ring

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds
