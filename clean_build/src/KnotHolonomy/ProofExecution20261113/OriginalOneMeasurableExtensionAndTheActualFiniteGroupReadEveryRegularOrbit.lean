import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

universe u

private theorem retain_map_on_the_entire_source
    {P : Type u} [MeasurableSpace P]
    {D : Set (Model 4)} (hD : IsOpen D)
    (φ : D → P) (hφ : Measurable φ)
    (μ : Measure (Model 4)) (μtarget : Measure P)
    (q₀ : Model 4 → P)
    (hmap : Measure.map q₀ μ = μtarget)
    (hread : ∀ᵐ y ∂μ, ∃ hy : y ∈ D, q₀ y = φ ⟨y,hy⟩) :
    ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μ = μtarget ∧
      (∀ y, ∀ hy : y ∈ D, q y = φ ⟨y,hy⟩) := by
  let i : D → Model 4 := Subtype.val
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe hD.measurableSet
  obtain ⟨q,hq,hrestrict⟩ := hi.exists_measurable_extend hφ
    (fun _ => ⟨q₀ 0⟩)
  have hpoint (y : Model 4) (hy : y ∈ D) :
      q y = φ ⟨y,hy⟩ :=
    congrFun hrestrict ⟨y,hy⟩
  have heq : q =ᵐ[μ] q₀ := by
    filter_upwards [hread] with y hy
    obtain ⟨hyD,hvalue⟩ := hy
    exact (hpoint y hyD).trans hvalue.symm
  exact ⟨q,hq,(Measure.map_congr heq).trans hmap,hpoint⟩

private theorem volume_regular_of_weighted_read
    (Ω D : Set (Model 4))
    (ρ : Model 4 → ℝ)
    (hsmooth : ContDiff ℝ ∞ ρ)
    (hpos : ∀ y, 0 < ρ y)
    (hdom : ∀ᵐ y ∂((volume : Measure (Model 4)).restrict Ω).withDensity
      (fun z => ENNReal.ofReal (ρ z)), y ∈ D) :
    ∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D := by
  have hweight : Measurable (fun z => ENNReal.ofReal (ρ z)) :=
    hsmooth.continuous.measurable.ennreal_ofReal
  have hcondition := (ae_withDensity_iff hweight).mp hdom
  filter_upwards [hcondition] with y hy
  exact hy (ne_of_gt (ENNReal.ofReal_pos.mpr (hpos y)))

private theorem finite_orbits_of_integer_coordinates
    (ν : ℕ) (hν : 0 < ν)
    (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)))
    (hevery : ∀ δ : Γ, ∃ j : ℤ, ∀ x, δ.val.1 x = ASDAdjoint.deckCoordinates ν j x)
    (hall : ∀ j : ℤ, ∃ δ : Γ, ∀ x, δ.val.1 x = ASDAdjoint.deckCoordinates ν j x) :
    let O := fun δ : Γ => δ.val.1.toHomeomorph
    let F := ASDGeometry.normalUniformizingCoordinates ν
    (∀ δ y, F (O δ y) = F y) ∧
    (∀ y z, F y = F z ↔ ∃ δ, O δ y = z) := by
  intro O F
  have hinteger : ∀ x y, F y = F x ↔
      ∃ j : ℤ, y = ASDAdjoint.deckCoordinates ν j x :=
    (OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν).2.2.2.1
  have hinvariant (δ : Γ) (y : Model 4) : F (O δ y) = F y := by
    obtain ⟨j,hj⟩ := hevery δ
    exact (hinteger y (O δ y)).mpr ⟨j,hj y⟩
  refine ⟨hinvariant,?_⟩
  intro y z
  constructor
  · intro heq
    obtain ⟨j,hj⟩ := (hinteger y z).mp heq.symm
    obtain ⟨δ,hδ⟩ := hall j
    exact ⟨δ,(hδ y).trans hj.symm⟩
  · rintro ⟨δ,rfl⟩
    exact (hinvariant δ y).symm

private theorem actual_source_and_cover_fibers
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (ν : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (q : Model 4 → ASDGeometry.Complement G) :
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let F := ASDGeometry.normalUniformizingCoordinates ν
    (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) →
    (∀ T : Model 4 → Model 4, (∀ y, F (T y) = F y) → MapsTo T D D) ∧
    (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ F y = F z) := by
  intro D F hpoint
  let Φ := ASDGeometry.uniformizingMap G ν C
  have hread (y : Model 4) (hy : y ∈ D) : (q y).val = Φ y :=
    congrArg Subtype.val (hpoint y hy)
  constructor
  · intro T hinv y hy
    have hsource : F y ∈ C.chart.source := hy.1
    have htarget : Φ y ∉ range (Completion.surfaceMap disk) := hy.2
    have heq : Φ (T y) = Φ y := congrArg C.chart (hinv y)
    refine ⟨?_,?_⟩
    · change F (T y) ∈ C.chart.source
      rw [hinv y]
      exact hsource
    · change Φ (T y) ∉ range (Completion.surfaceMap disk)
      rw [heq]
      exact htarget
  · intro y hy z hz
    have hys : F y ∈ C.chart.source := hy.1
    have hzs : F z ∈ C.chart.source := hz.1
    constructor
    · intro heq
      have hval : Φ y = Φ z := by
        rw [← hread y hy, ← hread z hz, heq]
      exact C.chart.injOn hys hzs hval
    · intro heq
      apply Subtype.ext
      rw [hread y hy,hread z hz]
      exact congrArg C.chart heq

private theorem same_ball_action
    (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)))
    (c : Model 4) (R : ℝ)
    (hfix : ∀ δ : Γ, δ.val.1 c = c) :
    let O := fun δ : Γ => δ.val.1.toHomeomorph
    (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
    (∀ δ, MeasurePreserving (O δ) volume volume) ∧
    (∀ δ, O δ '' Metric.ball c R = Metric.ball c R) := by
  intro O
  refine ⟨?_,?_,?_⟩
  · intro δ γ y
    rfl
  · intro δ
    exact δ.val.1.measurePreserving
  · intro δ
    calc
      O δ '' Metric.ball c R = Metric.ball (δ.val.1 c) R :=
        δ.val.1.toIsometryEquiv.image_ball c R
      _ = Metric.ball c R := by rw [hfix δ]

theorem one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Γ),
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) := by
  classical
  intro K disk ν omega S G P
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU
  have hdeck :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  have hc : ASDGeometry.normalProjection c = 0 := hdeck.2.1
  obtain ⟨hD,hρ,hpos,hW,q₀,_,hmap,hread⟩ :=
    OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport.the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c R hc hR hU
  let φ : D → P := ASDAdjoint.coverPoint ν C
  have hopen : IsOpen D := (S.atlas.charts s).offAxis_open
  have hmeas : Measurable φ := by
    obtain ⟨_,_,_,_,_,hφ,_⟩ :=
      OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
        S hG s
    exact hφ.measurable
  have hregular : ∀ᵐ y ∂μρ, ∃ hy : y ∈ D, q₀ y = φ ⟨y,hy⟩ := by
    filter_upwards [hread] with y hy
    obtain ⟨hyD,_,heq⟩ := hy
    exact ⟨hyD,heq⟩
  have hdom : ∀ᵐ y ∂μρ, y ∈ D := by
    filter_upwards [hregular] with y hy
    obtain ⟨hyD,_⟩ := hy
    exact hyD
  have hflat : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D :=
    volume_regular_of_weighted_read Ω D ρ hρ hpos hdom
  obtain ⟨q,hq,hpush,hpoint⟩ :=
    retain_map_on_the_entire_source hopen φ hmeas μρ (S.measure.restrict W)
      q₀ hmap hregular
  refine ⟨hD,hρ,hpos,hW,hflat,q,hq,hpush,hpoint,?_⟩
  obtain ⟨Γ,hfin,hevery,hall,hfix,_⟩ := hdeck.2.2.2
  let O := fun δ : Γ => δ.val.1.toHomeomorph
  have hγ (δ : Γ) : ∃ j : ℤ, ∀ x, δ.val.1 x = ASDAdjoint.deckCoordinates ν j x := by
    obtain ⟨j,hj,_⟩ := hevery δ
    exact ⟨j,hj⟩
  have hj (j : ℤ) : ∃ δ : Γ, ∀ x, δ.val.1 x = ASDAdjoint.deckCoordinates ν j x := by
    obtain ⟨δ,hδ,_⟩ := hall j
    exact ⟨δ,hδ⟩
  obtain ⟨hinv,horbit⟩ :=
    finite_orbits_of_integer_coordinates ν hν Γ hγ hj
  obtain ⟨hmul,hpres,hball⟩ :=
    same_ball_action Γ c R (fun δ => (hfix δ).1)
  obtain ⟨hstable,hfiber⟩ :=
    actual_source_and_cover_fibers G ν C q hpoint
  refine ⟨Γ,hfin,hmul,hpres,hball,?_,?_⟩
  · intro δ
    exact hstable (O δ) (hinv δ)
  · intro y hy z hz
    exact (hfiber y hy z hz).trans (horbit y z)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Γ),
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) := one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit
