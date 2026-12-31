import KnotHolonomy.ProofExecution20261113.OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

universe u

/- Taking a preimage under the total function underlying the chart would
   include points outside the source.  Retain the source restriction even
   when the coordinate set is a very small closed ball. -/
private theorem identify_window
    {P : Type*} (c : PartialEquiv P (Model 4))
    {L : Set (Model 4)} (hLt : L ⊆ c.target) :
    c.symm '' L = c ⁻¹' L ∩ c.source ∧ c.symm '' L ⊆ c.source := by
  have he : c.symm '' L = c ⁻¹' L ∩ c.source := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, c.map_target (hLt hz)⟩
      change c (c.symm z) ∈ L
      rwa [c.right_inv (hLt hz)]
    · rintro ⟨hq, hs⟩
      exact ⟨c q, hq, c.left_inv hs⟩
  exact ⟨he, he.subset.trans inter_subset_right⟩

/- The chart need only be measurable for the restricted measure.  We
   restrict its pushforward first, so no global measurability of the
   preimage under the chosen total function is needed. -/
private theorem forward_window
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (D : Measure (Model 4))
    (hs : MeasurableSet c.source)
    (hc : AEMeasurable c (μ.restrict c.source))
    (hmap : Measure.map c (μ.restrict c.source) = D.restrict c.target)
    {L : Set (Model 4)} (hL : MeasurableSet L) (hLt : L ⊆ c.target) :
    Measure.map c (μ.restrict (c.symm '' L)) = D.restrict L := by
  have he := (identify_window c hLt).1
  calc
    Measure.map c (μ.restrict (c.symm '' L)) =
        Measure.map c ((μ.restrict c.source).restrict (c ⁻¹' L)) := by
      rw [Measure.restrict_restrict' hs, he]
    _ = (Measure.map c (μ.restrict c.source)).restrict L :=
      (Measure.restrict_map_of_aemeasurable hc hL).symm
    _ = (D.restrict c.target).restrict L := by rw [hmap]
    _ = D.restrict L := Measure.restrict_restrict_of_subset hLt

/- In the inverse direction use c.symm ∘ c = id on the physical
   restriction. This lets the physical representative be merely
   integrable, without any assumption of pointwise measurability. -/
private theorem inverse_window
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (D : Measure (Model 4))
    (hs : MeasurableSet c.source)
    (hc : AEMeasurable c (μ.restrict c.source))
    (hmap : Measure.map c (μ.restrict c.source) = D.restrict c.target)
    {L : Set (Model 4)} (hL : MeasurableSet L) (hLt : L ⊆ c.target)
    (hi : AEMeasurable c.symm (D.restrict L)) :
    Measure.map c.symm (D.restrict L) = μ.restrict (c.symm '' L) := by
  let A := c.symm '' L
  have hsub : A ⊆ c.source := (identify_window c hLt).2
  have hle : μ.restrict A ≤ μ.restrict c.source :=
    Measure.restrict_mono_set μ hsub
  have hf : Measure.map c (μ.restrict A) = D.restrict L :=
    forward_window μ c D hs hc hmap hL hLt
  have hci : AEMeasurable c.symm (Measure.map c (μ.restrict A)) := by
    rw [hf]
    exact hi
  have hid : c.symm ∘ c =ᵐ[μ.restrict A] id := by
    have ha : ∀ᵐ q ∂μ.restrict A, q ∈ c.source :=
      ae_mono hle (ae_restrict_mem hs)
    filter_upwards [ha] with q hq
    exact c.left_inv hq
  calc
    Measure.map c.symm (D.restrict L) =
        Measure.map c.symm (Measure.map c (μ.restrict A)) := by rw [hf]
    _ = Measure.map (c.symm ∘ c) (μ.restrict A) :=
      AEMeasurable.map_map_of_aemeasurable hci (hc.mono_measure hle)
    _ = Measure.map id (μ.restrict A) := Measure.map_congr hid
    _ = μ.restrict A := Measure.map_id

/- Record the inverse map and the exact weighted base measure together.
   Continuity of the inverse on L gives its measurability for that
   measure, independently of its extension to the rest of the model. -/
private theorem weighted_inverse
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source)
    (hc : ContinuousOn c c.source) (hi : ContinuousOn c.symm c.target)
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target)
    {L : Set (Model 4)} (hL : MeasurableSet L) (hLt : L ⊆ c.target) :
    let D := (volume.restrict L).withDensity (fun w => ENNReal.ofReal (ρ w));
    AEMeasurable c.symm D ∧ Measure.map c.symm D = μ.restrict (c.symm '' L) := by
  intro D
  let T := (volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))
  have hD : T.restrict L = D := restrict_withDensity hL _
  have him : AEMeasurable c.symm (T.restrict L) :=
    (hi.mono hLt).aemeasurable hL
  rw [← hD]
  exact ⟨him, inverse_window μ c T hs (hc.aemeasurable hs) hmap hL hLt him⟩

/- Remove the weight from the measure and put it on the integrand.
   The equality to a real product is only asserted almost everywhere
   for the volume on L.  The sign outside L plays no role. -/
private theorem return_density_to_integrand
    {L : Set (Model 4)} (hL : MeasurableSet L)
    (ρ Y : Model 4 → ℝ) (hρ : ContinuousOn ρ L)
    (hpos : ∀ w ∈ L, 0 < ρ w)
    (hY : Integrable Y ((volume.restrict L).withDensity
      (fun w => ENNReal.ofReal (ρ w)))) :
    Integrable (fun w => ρ w * Y w) (volume.restrict L) ∧
      (∫ w, Y w ∂(volume.restrict L).withDensity (fun z => ENNReal.ofReal (ρ z))) =
        ∫ w in L, ρ w * Y w := by
  let V := (volume : Measure (Model 4)).restrict L
  let d := fun w => ENNReal.ofReal (ρ w)
  have hd : AEMeasurable d V := by
    have hm : AEMeasurable ρ V := hρ.aemeasurable hL
    exact hm.ennreal_ofReal
  have hfin : ∀ᵐ w ∂V, d w < (⊤ : ENNReal) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ha : (fun w => (d w).toReal • Y w) =ᵐ[V] (fun w => ρ w * Y w) := by
    filter_upwards [ae_restrict_mem (μ := volume) hL] with w hw
    change (ENNReal.ofReal (ρ w)).toReal * Y w = ρ w * Y w
    rw [ENNReal.toReal_ofReal (hpos w hw).le]
  have hweighted : Integrable (fun w => (d w).toReal • Y w) V :=
    (integrable_withDensity_iff_integrable_smul₀' hd hfin).mp hY
  refine ⟨hweighted.congr ha, ?_⟩
  calc
    (∫ w, Y w ∂V.withDensity d) = ∫ w, (d w).toReal • Y w ∂V :=
      integral_withDensity_eq_integral_toReal_smul₀ hd hfin Y
    _ = ∫ w in L, ρ w * Y w := integral_congr_ae ha

private theorem return_physical_integral
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    {L : Set (Model 4)} (hL : MeasurableSet L)
    (hρ : ContinuousOn ρ L) (hpos : ∀ w ∈ L, 0 < ρ w)
    (hi : AEMeasurable c.symm ((volume.restrict L).withDensity
      (fun w => ENNReal.ofReal (ρ w))))
    (hinv : Measure.map c.symm ((volume.restrict L).withDensity
      (fun w => ENNReal.ofReal (ρ w))) = μ.restrict (c.symm '' L))
    (Y : P → ℝ) (hY : Integrable Y μ) :
    Integrable (fun w => ρ w * Y (c.symm w)) (volume.restrict L) ∧
      (∫ q in c.symm '' L, Y q ∂μ) = ∫ w in L, ρ w * Y (c.symm w) := by
  let D := (volume.restrict L).withDensity (fun w => ENNReal.ofReal (ρ w))
  change Measure.map c.symm D = μ.restrict (c.symm '' L) at hinv
  have hm : Integrable Y (Measure.map c.symm D) := by
    rw [hinv]
    exact hY.integrableOn
  have hcomp : Integrable (Y ∘ c.symm) D := hm.comp_aemeasurable hi
  obtain ⟨hint, hvalue⟩ :=
    return_density_to_integrand hL ρ (Y ∘ c.symm) hρ hpos hcomp
  refine ⟨hint, ?_⟩
  calc
    (∫ q in c.symm '' L, Y q ∂μ) = ∫ q, Y q ∂Measure.map c.symm D := by
      rw [hinv]
    _ = ∫ w, Y (c.symm w) ∂D := integral_map hi hm.aestronglyMeasurable
    _ = ∫ w in L, ρ w * Y (c.symm w) := hvalue

/- A single lower bound on the compact window compares the base
   measure to the weighted measure for every target space.  Scale
   back only after passing to the smaller measure. -/
private theorem remove_density_from_square
    {E : Type*} [NormedAddCommGroup E]
    {K : Set (Model 4)} (hK : MeasurableSet K)
    (ρ : Model 4 → ℝ) {b : ℝ} (hb : 0 < b)
    (hlower : ∀ w ∈ K, b ≤ ρ w) (y : Model 4 → E)
    (hy : MemLp y 2 ((volume.restrict K).withDensity
      (fun w => ENNReal.ofReal (ρ w)))) :
    MemLp y 2 (volume.restrict K) := by
  let V := (volume : Measure (Model 4)).restrict K
  let d := fun w => ENNReal.ofReal (ρ w)
  let a := ENNReal.ofReal b
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have htop : a ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have hle : (fun _ : Model 4 => a) ≤ᵐ[V] d := by
    filter_upwards [ae_restrict_mem (μ := volume) hK] with w hw
    exact ENNReal.ofReal_le_ofReal (hlower w hw)
  have hsmall : a • V ≤ V.withDensity d := by
    calc
      a • V = V.withDensity (fun _ => a) := (withDensity_const a).symm
      _ ≤ V.withDensity d := withDensity_mono hle
  have hscaled : MemLp y 2 (a • V) := hy.mono_measure hsmall
  have hback : MemLp y 2 (a⁻¹ • a • V) :=
    hscaled.smul_measure (ENNReal.inv_ne_top.2 ha)
  rw [smul_smul, ENNReal.inv_mul_cancel ha htop, one_smul] at hback
  exact hback

private theorem return_square
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    {K : Set (Model 4)} (hK : MeasurableSet K)
    {b : ℝ} (hb : 0 < b) (hlower : ∀ w ∈ K, b ≤ ρ w)
    (hi : AEMeasurable c.symm ((volume.restrict K).withDensity
      (fun w => ENNReal.ofReal (ρ w))))
    (hinv : Measure.map c.symm ((volume.restrict K).withDensity
      (fun w => ENNReal.ofReal (ρ w))) = μ.restrict (c.symm '' K))
    {E : Type*} [NormedAddCommGroup E] (y : P → E) (hy : MemLp y 2 μ) :
    MemLp (fun w => y (c.symm w)) 2 (volume.restrict K) := by
  have hm : MemLp y 2 (Measure.map c.symm ((volume.restrict K).withDensity
      (fun w => ENNReal.ofReal (ρ w)))) := by
    rw [hinv]
    exact hy.restrict _
  exact remove_density_from_square hK ρ hb hlower (y ∘ c.symm) (hm.comp_of_map hi)

private theorem density_bounds
    {K : Set (Model 4)} (hK : IsCompact K) (hne : K.Nonempty)
    (ρ : Model 4 → ℝ) (hρ : ContinuousOn ρ K) (hpos : ∀ w ∈ K, 0 < ρ w) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B := by
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hρ
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne hρ
  exact ⟨ρ u, ρ v, hpos u hu, hpos v hv, fun _ hw => ⟨hmin hw, hmax hw⟩⟩

/- Both assertions use the identical inverse map. The first can be
   restricted again to any measurable subwindow, and the second uses
   the same positive minimum for all fields simultaneously. -/
private theorem return_on_window
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source)
    (hc : ContinuousOn c c.source) (hi : ContinuousOn c.symm c.target)
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target)
    {K : Set (Model 4)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKt : K ⊆ c.target) (hρ : ContinuousOn ρ K) (hpos : ∀ w ∈ K, 0 < ρ w) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      (∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B) ∧
      (∀ L : Set (Model 4), L ⊆ K → MeasurableSet L →
        let A := c.symm '' L;
        ∀ Y : P → ℝ, Integrable Y μ →
          Integrable (fun w => ρ w * Y (c.symm w)) (volume.restrict L) ∧
          (∫ q in A, Y q ∂μ) = ∫ w in L, ρ w * Y (c.symm w)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (y : P → E), MemLp y 2 μ →
        MemLp (fun w => y (c.symm w)) 2 (volume.restrict K) := by
  obtain ⟨b, B, hb, hB, hbounds⟩ := density_bounds hK hne ρ hρ hpos
  refine ⟨b, B, hb, hB, hbounds, ?_, ?_⟩
  · intro L hLK hL A Y hY
    obtain ⟨him, hinv⟩ := weighted_inverse μ c ρ hs hc hi hmap hL (hLK.trans hKt)
    exact return_physical_integral μ c ρ hL (hρ.mono hLK)
      (fun w hw => hpos w (hLK hw)) him hinv Y hY
  · intro E _ _ _ y hy
    obtain ⟨him, hinv⟩ :=
      weighted_inverse μ c ρ hs hc hi hmap hK.measurableSet hKt
    exact return_square μ c ρ hK.measurableSet hb
      (fun w hw => (hbounds w hw).1) him hinv y hy

theorem the_same_regular_density_returns_both_integrable_physical_moments :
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
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      let C := c.symm '' K;
      K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
        (∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B) ∧
        (∀ L : Set (Model 4), L ⊆ K → MeasurableSet L →
          let A := c.symm '' L;
          ∀ Y : P → ℝ, Integrable Y μ →
            Integrable (fun w => ρ w * Y (c.symm w)) (volume.restrict L) ∧
            (∫ q in A, Y q ∂μ) = ∫ w in L, ρ w * Y (c.symm w)) ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (y : P → E), MemLp y 2 μ →
          MemLp (fun w => y (c.symm w)) 2 (volume.restrict K) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ε e hS hFrames p c j F ρ z hz
  obtain ⟨r, hr, hKt, hC, hCs, hfin, _, _, hsign, _⟩ :=
    OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource.one_signed_chart_transfers_a_compact_zero_moment_to_the_physical_source
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  refine ⟨hKt, hC, hCs, hfin, ?_⟩
  have hsource : MeasurableSet c.source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have hc : ContinuousOn c c.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hi : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm (I := 𝓡 4) p
  have hρ : ContinuousOn ρ c.target :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn
  have hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target :=
    hS.volume p
  have hK : IsCompact K := isCompact_closedBall z r
  have hne : K.Nonempty := ⟨z, Metric.mem_closedBall_self hr.le⟩
  exact return_on_window μ c ρ hsource hc hi hmap hK hne hKt (hρ.mono hKt)
    (fun w hw => (hsign w hw).1)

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
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      let C := c.symm '' K;
      K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
        (∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B) ∧
        (∀ L : Set (Model 4), L ⊆ K → MeasurableSet L →
          let A := c.symm '' L;
          ∀ Y : P → ℝ, Integrable Y μ →
            Integrable (fun w => ρ w * Y (c.symm w)) (volume.restrict L) ∧
            (∫ q in A, Y q ∂μ) = ∫ w in L, ρ w * Y (c.symm w)) ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (y : P → E), MemLp y 2 μ →
          MemLp (fun w => y (c.symm w)) 2 (volume.restrict K) := the_same_regular_density_returns_both_integrable_physical_moments.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments
