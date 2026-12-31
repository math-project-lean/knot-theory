import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource

universe u

/- Only the restriction to the source is pushed forward. The preimage
   under the total function representing c can contain points outside it. -/
private theorem inverse_image_inside_source
    {P : Type*} (c : PartialEquiv P (Model 4))
    {K : Set (Model 4)} (hK : K ⊆ c.target) :
    c.symm '' K = c ⁻¹' K ∩ c.source := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, c.map_target (hK hz)⟩
    change c (c.symm z) ∈ K
    rwa [c.right_inv (hK hz)]
  · rintro ⟨hq, hs⟩
    exact ⟨c q, hq, c.left_inv hs⟩

/- Evaluate the mass before changing the density into a real scalar.
   This identity needs neither measurability of the total chart nor
   a global bound on the volume of the physical source. -/
private theorem inverse_image_mass
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source)
    (hc : AEMeasurable c (μ.restrict c.source))
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict c.target)
    {K : Set (Model 4)} (hK : MeasurableSet K) (hKt : K ⊆ c.target) :
    μ (c.symm '' K) = ∫⁻ z in K, ENNReal.ofReal (ρ z) := by
  calc
    μ (c.symm '' K) = μ (c ⁻¹' K ∩ c.source) := by
      rw [inverse_image_inside_source c hKt]
    _ = μ.restrict c.source (c ⁻¹' K) :=
      (Measure.restrict_apply' hs).symm
    _ = Measure.map c (μ.restrict c.source) K :=
      (Measure.map_apply_of_aemeasurable hc hK).symm
    _ = ((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (ρ z))).restrict c.target K := by rw [hmap]
    _ = ((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (ρ z))) K := by
      rw [Measure.restrict_apply hK, inter_eq_self_of_subset_left hKt]
    _ = _ := withDensity_apply _ hK

private theorem compact_inverse_window
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source)
    (hc : ContinuousOn c c.source)
    (hi : ContinuousOn c.symm c.target)
    (hρ : ContinuousOn ρ c.target)
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict c.target)
    {K : Set (Model 4)} (hK : IsCompact K) (hKt : K ⊆ c.target) :
    IsCompact (c.symm '' K) ∧ c.symm '' K ⊆ c.source ∧ μ (c.symm '' K) < (⊤ : ENNReal) := by
  have hcompact : IsCompact (c.symm '' K) := hK.image_of_continuousOn (hi.mono hKt)
  have hsource : c.symm '' K ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hKt hz)
  have hmass := inverse_image_mass μ c ρ hs (hc.aemeasurable hs) hmap
    hK.measurableSet hKt
  have hInt : IntegrableOn ρ K volume := (hρ.mono hKt).integrableOn_compact hK
  refine ⟨hcompact, hsource, ?_⟩
  rw [hmass]
  exact hInt.setLIntegral_lt_top

/- Dividing by the density is only needed inside K. The weighted
   extension is literally H, including on the boundary of K. -/
private theorem normalized_weight
    {K : Set (Model 4)} (ρ H : Model 4 → ℝ)
    (hpos : ∀ z ∈ K, 0 < ρ z) (hHK : support H ⊆ K) :
    (fun z => (ENNReal.ofReal (ρ z)).toReal •
      K.indicator (fun y => H y / ρ y) z) = H := by
  funext z
  change (ENNReal.ofReal (ρ z)).toReal *
    K.indicator (fun y => H y / ρ y) z = H z
  by_cases hz : z ∈ K
  · have hp := hpos z hz
    rw [indicator_of_mem hz, ENNReal.toReal_ofReal hp.le]
    exact mul_div_cancel₀ _ hp.ne'
  · have hzero : H z = 0 := by
      by_contra hn
      exact hz (hHK hn)
    rw [indicator_of_notMem hz, mul_zero, hzero]

/- Work on the restricted base measure first. In particular the density
   need not be measurable outside the chart target. The weighted L¹
   equivalence also supplies strong measurability of the divided function. -/
private theorem normalized_integral
    {U K : Set (Model 4)} (ρ H : Model 4 → ℝ)
    (hU : MeasurableSet U) (hKt : K ⊆ U)
    (hρ : ContinuousOn ρ U) (hpos : ∀ z ∈ K, 0 < ρ z)
    (hH : Integrable H volume) (hHK : support H ⊆ K) :
    let D := ((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (ρ z))).restrict U;
    let R := K.indicator (fun z => H z / ρ z);
    Integrable R D ∧ (∫ z, R z ∂D) = ∫ z, H z := by
  intro D R
  let V := (volume : Measure (Model 4)).restrict U
  let w := fun z => ENNReal.ofReal (ρ z)
  have hw : AEMeasurable w V := by
    have hm : AEMeasurable ρ V := hρ.aemeasurable hU
    exact hm.ennreal_ofReal
  have hwfin : ∀ᵐ z ∂V, w z < (⊤ : ENNReal) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hD : D = V.withDensity w := restrict_withDensity hU w
  have hweight : (fun z => (w z).toReal • R z) = H :=
    normalized_weight ρ H hpos hHK
  have hz : ∀ z, z ∉ U → H z = 0 := by
    intro z hn
    by_contra hne
    exact hn (hKt (hHK hne))
  rw [hD]
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hw hwfin).mpr
    rw [hweight]
    exact hH.integrableOn
  · calc
      (∫ z, R z ∂V.withDensity w) = ∫ z, (w z).toReal • R z ∂V :=
        integral_withDensity_eq_integral_toReal_smul₀ hw hwfin R
      _ = ∫ z in U, H z := by rw [hweight]
      _ = ∫ z, H z := setIntegral_eq_integral_of_forall_compl_eq_zero hz

/- An arbitrary integrable coordinate function can be pulled back
   without knowing anything about c on the complement of the source. -/
private theorem pullback_and_extend
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : P → Model 4) {S : Set P}
    (hs : MeasurableSet S) (hc : AEMeasurable c (μ.restrict S))
    (R : Model 4 → ℝ)
    (hR : Integrable R (Measure.map c (μ.restrict S))) :
    Integrable (S.indicator (R ∘ c)) μ ∧
      (∫ q, S.indicator (R ∘ c) q ∂μ) = ∫ z, R z ∂Measure.map c (μ.restrict S) := by
  have hcomp : IntegrableOn (R ∘ c) S μ := hR.comp_aemeasurable hc
  refine ⟨hcomp.integrable_indicator hs, ?_⟩
  calc
    (∫ q, S.indicator (R ∘ c) q ∂μ) = ∫ q in S, (R ∘ c) q ∂μ :=
      integral_indicator hs
    _ = ∫ z, R z ∂Measure.map c (μ.restrict S) :=
      (integral_map hc hR.aestronglyMeasurable).symm

/- Recover the physical function from its weighted coordinate equation.
   Positivity away from K matters here: it forces Y to vanish wherever
   H is zero on the rest of the target. -/
private theorem identify_pullback
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) {K : Set (Model 4)}
    (ρ H : Model 4 → ℝ) (Y : P → ℝ)
    (hpos : ∀ z ∈ c.target, 0 < ρ z) (hHK : support H ⊆ K)
    (hY : ∀ᵐ q ∂μ, (q ∈ c.source → H (c q) = ρ (c q) * Y q) ∧
      (q ∉ c.source → Y q = 0)) :
    c.source.indicator ((K.indicator (fun z => H z / ρ z)) ∘ c) =ᵐ[μ] Y := by
  filter_upwards [hY] with q hq
  by_cases hs : q ∈ c.source
  · rw [indicator_of_mem hs, Function.comp_apply]
    have hn := (hpos (c q) (c.map_source hs)).ne'
    have hid := hq.1 hs
    by_cases hz : c q ∈ K
    · rw [indicator_of_mem hz]
      change H (c q) / ρ (c q) = Y q
      rw [hid, mul_div_cancel_left₀ _ hn]
    · rw [indicator_of_notMem hz]
      have hzero : H (c q) = 0 := by
        by_contra hne
        exact hz (hHK hne)
      exact ((mul_eq_zero.mp (hid.symm.trans hzero)).resolve_left hn).symm
  · rw [indicator_of_notMem hs]
    exact (hq.2 hs).symm

private theorem transfer_integrable_moment
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source) (ht : MeasurableSet c.target)
    (hc : AEMeasurable c (μ.restrict c.source))
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict c.target)
    (hρ : ContinuousOn ρ c.target) (hpos : ∀ z ∈ c.target, 0 < ρ z)
    {K : Set (Model 4)} (hKt : K ⊆ c.target)
    (H : Model 4 → ℝ) (Y : P → ℝ)
    (hH : Integrable H volume) (hHK : support H ⊆ K)
    (hY : ∀ᵐ q ∂μ, (q ∈ c.source → H (c q) = ρ (c q) * Y q) ∧
      (q ∉ c.source → Y q = 0)) :
    Integrable Y μ ∧ (∫ q, Y q ∂μ) = ∫ z, H z := by
  let R := K.indicator (fun z => H z / ρ z)
  have hnorm := normalized_integral ρ H ht hKt hρ
    (fun z hz => hpos z (hKt hz)) hH hHK
  have hR : Integrable R (Measure.map c (μ.restrict c.source)) := by
    rw [hmap]
    exact hnorm.1
  have hvalue : (∫ z, R z ∂Measure.map c (μ.restrict c.source)) = ∫ z, H z := by
    rw [hmap]
    exact hnorm.2
  obtain ⟨hint, heq⟩ := pullback_and_extend μ c hs hc R hR
  have hid : c.source.indicator (R ∘ c) =ᵐ[μ] Y :=
    identify_pullback μ c ρ H Y hpos hHK hY
  refine ⟨hint.congr hid, ?_⟩
  calc
    (∫ q, Y q ∂μ) = ∫ q, c.source.indicator (R ∘ c) q ∂μ :=
      integral_congr_ae hid.symm
    _ = ∫ z, R z ∂Measure.map c (μ.restrict c.source) := heq
    _ = ∫ z, H z := hvalue

theorem one_signed_chart_transfers_a_compact_zero_moment_to_the_physical_source :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall x r;
      let C := c.symm '' K;
      K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (∀ z ∈ K, 0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s) ∧
        ∀ (H : Model 4 → ℝ) (Y : P → ℝ), Integrable H volume → support H ⊆ K →
          (∀ᵐ q ∂μ, (q ∈ c.source → H (c q) = ρ (c q) * Y q) ∧
            (q ∉ c.source → Y q = 0)) →
          Integrable Y μ ∧ (∫ q, Y q ∂μ) = ∫ z, H z := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ε e hS hFrames p c j F mat ρ x hx
  obtain ⟨hmap, _, hwindows⟩ :=
    OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally.every_regular_scalar_probe_has_one_physical_orientation_sign_locally
      S hS hFrames p
  obtain ⟨r, hr, hKt, s, hs, hsign⟩ := hwindows x hx
  refine ⟨r, hr, ?_⟩
  intro K C
  have hK : IsCompact K := isCompact_closedBall x r
  have hsource : MeasurableSet c.source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have htarget : MeasurableSet c.target :=
    (isOpen_extChartAt_target (I := 𝓡 4) p).measurableSet
  have hc : ContinuousOn c c.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hi : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm (I := 𝓡 4) p
  have hρ : ContinuousOn ρ c.target :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn
  have hpos : ∀ z ∈ c.target, 0 < ρ z :=
    AdjointCoordinateDensity.density_pos (G := G) g p
  obtain ⟨hC, hCs, hfin⟩ := compact_inverse_window μ c ρ hsource hc hi hρ hmap
    hK hKt
  refine ⟨hKt, hC, hCs, hfin, s, hs, hsign, ?_⟩
  exact transfer_integrable_moment μ c ρ hsource htarget (hc.aemeasurable hsource)
    hmap hρ hpos hKt

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall x r;
      let C := c.symm '' K;
      K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (∀ z ∈ K, 0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s) ∧
        ∀ (H : Model 4 → ℝ) (Y : P → ℝ), Integrable H volume → support H ⊆ K →
          (∀ᵐ q ∂μ, (q ∈ c.source → H (c q) = ρ (c q) * Y q) ∧
            (q ∉ c.source → Y q = 0)) →
          Integrable Y μ ∧ (∫ q, Y q ∂μ) = ∫ z, H z := one_signed_chart_transfers_a_compact_zero_moment_to_the_physical_source.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource
