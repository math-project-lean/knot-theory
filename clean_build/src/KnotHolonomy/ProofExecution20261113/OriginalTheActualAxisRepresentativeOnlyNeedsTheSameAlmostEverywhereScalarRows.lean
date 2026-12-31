import KnotHolonomy.ProofExecution20261113.OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart
import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows

universe u

private theorem transfer_along_positive_density
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {W : Set (Model 4)} {V : Set P} {ρ : Model 4 → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y)
    (q : Model 4 → P) (hq : Measurable q)
    (hmap : Measure.map q (((volume : Measure (Model 4)).restrict W).withDensity
      (fun y => ENNReal.ofReal (ρ y))) = μ.restrict V)
    {R : P → Prop} (hR : ∀ᵐ p ∂μ, R p) :
    ∀ᵐ y ∂volume.restrict W, R (q y) := by
  have hpush : ∀ᵐ p ∂Measure.map q (((volume : Measure (Model 4)).restrict W).withDensity
      (fun y => ENNReal.ofReal (ρ y))), R p := by
    rw [hmap]
    exact ae_restrict_of_ae hR
  have hw := ae_of_ae_map hq.aemeasurable hpush
  have he := (ae_withDensity_iff hρ.continuous.measurable.ennreal_ofReal).mp hw
  filter_upwards [he] with y hy
  exact hy (ne_of_gt (ENNReal.ofReal_pos.mpr (hpos y)))

theorem the_actual_axis_representative_only_needs_the_same_almost_everywhere_scalar_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    0 < ν →
    (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
        ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
          ∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ v : E,
            a x v = β (φ ⟨x,h⟩) (j ⟨x,h⟩ v)) →
    (∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
          (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) := by
  intro K disk ν omega S hG G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro c β hν haxis α heq hsmooth s C D φ j E x₀
  obtain ⟨r₁, hr₁, hsub, a, ha, hread⟩ := haxis s
  let W := Metric.ball x₀ r₁
  have hW : IsOpen W := Metric.isOpen_ball
  obtain ⟨_, hρ, hpos, _, _, q, hq, hmap, hval, _⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit.{u}
      S hG s r₁ hν hr₁ hsub
  have hphys : ∀ᵐ y ∂volume.restrict W, ∀ v, α (q y) v = β (q y) v :=
    transfer_along_positive_density hρ hpos q hq hmap
      (R := fun p => ∀ v, α p v = β p v) heq
  refine ⟨r₁, hr₁, a, ha, ?_⟩
  intro z hz
  obtain ⟨O, F, hO, hzO, hOD, hF, hrow⟩ :=
    OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart.the_actual_scalar_pullback_is_smooth_at_every_regular_point_of_the_axis_chart.{u}
      S α hsmooth hν s z
  have hopen := hO.inter hW
  have hlocal : a =ᵐ[volume.restrict (O ∩ W)] F := by
    have hsubW : O ∩ W ⊆ W := inter_subset_right
    filter_upwards [ae_restrict_mem hopen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsubW hphys,
      ae_restrict_of_ae_restrict_of_subset hsubW hread] with y hy hβ hyread
    change y ∈ O ∩ W at hy
    have hyD : y ∈ D := hOD hy.1
    let t : D := ⟨y,hyD⟩
    have hyt : q y = φ t := hval y hyD
    rw [hyt] at hβ
    apply ContinuousLinearMap.ext
    intro v
    exact (hyread hyD v).trans ((hβ (j t v)).symm.trans (hrow t hy.1 v).symm)
  have hpoint : EqOn a F (O ∩ W) :=
    Measure.eqOn_open_of_ae_eq hlocal hopen
      (ha.continuousOn.mono inter_subset_right) (hF.continuousOn.mono inter_subset_left)
  intro v
  exact (congrArg (fun A : E →L[ℝ] ℝ => A v) (hpoint (show z.val ∈ O ∩ W from ⟨hzO,hz⟩))).trans
    (hrow z hzO v)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    0 < ν →
    (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
        ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
          ∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ v : E,
            a x v = β (φ ⟨x,h⟩) (j ⟨x,h⟩ v)) →
    (∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
          (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) := the_actual_axis_representative_only_needs_the_same_almost_everywhere_scalar_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows
