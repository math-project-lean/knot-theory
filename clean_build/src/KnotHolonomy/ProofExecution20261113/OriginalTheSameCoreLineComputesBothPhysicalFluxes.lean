import KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections
import KnotHolonomy.ProofExecution20261113.OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux
import KnotHolonomy.ProofExecution20261113.OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open MeasureTheory
open scoped BigOperators
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms (LongitudeForm)
open OriginalProperSourceCurrentReferenceStokes OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux
open OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds
open OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient
open CompletionNativeEndNormalMetric (endSurface)
open CompletionOrientedNormalFrame
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
open ASDCharacteristicNumbers (sourceBasis)
open KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau
open KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections
open private Raw Coeff Plateau Moves MovesAxis from
  KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau
open private Anchored move_anchored PairRead chartU ChartRead area_eval from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes

variable {K : Representative} {d : ImmersedDisk K}
local notation "G₀" => CompletionGeometryAssembly.geometryData

private def EndZero (d : ImmersedDisk K) (k : Coeff d) : Prop :=
  ∀ (e : Bool) (q : Circle × Completion.PositiveTime),
    let t := endSurface d e q
    k t ((surfaceChart d t).symm t) = 0

section OnCore

variable (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace (Model 2) (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold

private def CoreLine (k : Coeff d) (f : PuncturedSource d → ℝ) : Prop :=
  ∀ p : PuncturedSource d,
    let t := Completion.surfaceCore d p
    let e := surfaceChart d t
    let θ := e.symm ∘ Completion.surfaceCore d
    let J := ((mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
    k t (θ p) * J = f p

private theorem area_frame (p : PuncturedSource d) :
    properSourceReferenceArea d p (sourceBasis p) ≠ 0 := by
  let v : Fin 2 → TangentSpace (𝓡∂ 2) p :=
    fun i => (properSourceInclusionEquiv d p).symm (basis2 i)
  have hv : properSourceReferenceArea d p v = 1 := by
    change physicalSourceArea (fun i => (properSourceInclusionEquiv d p)
      ((properSourceInclusionEquiv d p).symm (basis2 i))) = 1
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [physicalSourceArea_apply]
    norm_num [basis2]
  have hu : sourceBasis p = basis2 := by
    funext i
    exact EuclideanSpace.basisFun_apply (Fin 2) ℝ i
  intro h
  rw [hu] at h
  have ha := area_eval (properSourceReferenceArea d p) v
  have hz := congrArg (fun x : ℝ => x * physicalSourceArea v) h
  exact zero_ne_one ((zero_mul (physicalSourceArea v)).symm.trans
    (hz.symm.trans (ha.symm.trans hv)))

private abbrev coreD (σ : ChartedSpace (Model 2) (Completion.Surface d))
    (p : PuncturedSource d) : Model 2 →L[ℝ] Model 2 :=
  @mfderiv ℝ _ (Model 2) _ _ _ _ (𝓡∂ 2) (PuncturedSource d) _ _
    (Model 2) _ _ (Model 2) _ (𝓡 2) (Completion.Surface d) _ σ (Completion.surfaceCore d) p

private theorem core_area (p : PuncturedSource d) :
    let t := Completion.surfaceCore d p
    let e := surfaceChart d t
    let θ := e.symm ∘ Completion.surfaceCore d
    let J := ((mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
    let v := fun i => coreD d (G₀ d).surfaceCharts p (sourceBasis p i)
    physicalSourceArea (chartU d t v) / properSourceReferenceArea d p (sourceBasis p) = J := by
  intro t e θ J v
  have h : p ∈ goodCorePatch d t := (surfaceChart_spec d t).2.1
  have hi := ((surfaceChart_spec d t).2.2.2.contMDiffAt
    (e.open_target.mem_nhds (show t ∈ e.target from h))).mdifferentiableAt (by simp)
  have hf := ((G₀ d).surfaceCore_smooth p).mdifferentiableAt (by simp)
  have hu : chartU d t v = fun i => mvfderiv (𝓡∂ 2) θ p (sourceBasis p i) := by
    funext i
    change mfderiv (𝓡 2) 𝓘(ℝ,Model 2) e.symm t
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceBasis p i)) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ,Model 2) (e.symm ∘ Completion.surfaceCore d) p (sourceBasis p i)
    rewrite [mfderiv_comp p hi hf]
    rfl
  have hb : physicalSourceArea basis2 = 1 := by
    rw [physicalSourceArea_apply]
    norm_num [basis2]
  have hq := (physical_core_charts_have_their_signed_inclusion_jacobian d t p h).2.2.2.2.2.1
    physicalSourceArea
  let α := physicalSourceArea.compContinuousLinearMap (mvfderiv (𝓡∂ 2) θ p)
  have hr : properSourceFormRatio d p α = J := hq.trans (by rw [hb,one_mul])
  rw [hu,← hr]
  exact properSourceFormRatio_any_frame d p α (sourceBasis p) (area_frame d p)

private theorem core_read (G : Completion.Geometry d) (hσ : G.surfaceCharts = (G₀ d).surfaceCharts)
    (Ω : SurfaceCurvature G) (k : Coeff d) (hread : ChartRead d Ω k)
    (f : PuncturedSource d → ℝ) (hf : CoreLine d k f) (p : PuncturedSource d) :
    monopoleDensity G Ω p = f p / Real.pi := by
  let t := Completion.surfaceCore d p
  change (Ω t (fun i => coreD d G.surfaceCharts p (sourceBasis p i))).im /
      (Real.pi * properSourceReferenceArea d p (sourceBasis p)) = _
  rw [hσ]
  let v := fun i => coreD d (G₀ d).surfaceCharts p (sourceBasis p i)
  let r := properSourceReferenceArea d p (sourceBasis p)
  let c := k t ((surfaceChart d t).symm t)
  have hc : c * (physicalSourceArea (chartU d t v) / r) = f p :=
    (congrArg (fun x : ℝ => c * x) (core_area d p)).trans (hf p)
  refine (congrArg (fun x : ℝ => x / (Real.pi * r)) (hread t v)).trans ?_
  change (c * physicalSourceArea (chartU d t v)) / (Real.pi * r) = f p / Real.pi
  rw [← hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private abbrev Base (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
    (t : Completion.Surface d) (y : Model 2) :=
  (b₀ (L₀ t y)).comp ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap)

private abbrev ReadK (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ) (ω₀ : ℝ) : Coeff d :=
  fun t y => normalCurvatureRead (Base d b₀ L₀ t) y - ω₀ * normalCurvatureRead (A t) y

end OnCore

private theorem end_read (G : Completion.Geometry d) (Ω : SurfaceCurvature G) (k : Coeff d)
    (hread : ChartRead d Ω k) (hz : EndZero d k)
    (e : Bool) (z : Model 2) (h : z ∈ endParameterRegion) :
    endMonopoleDensity G Ω e z = 0 := by
  let q : Circle × Completion.PositiveTime := (Circle.exp (z 0),⟨z 1,h.2.2⟩)
  have he : surfaceEndParam d e z = endSurface d e q := by
    cases e <;> simp only [surfaceEndParam,max_eq_left h.2.2.le] <;> rfl
  have h0 (v : Fin 2 → Model 2) : (Ω (surfaceEndParam d e z) v).im = 0 := by
    rw [he]
    refine (hread (endSurface d e q) v).trans ?_
    rw [hz e q, zero_mul]
  unfold endMonopoleDensity
  simp only [h0,mul_zero,zero_div]

private theorem whole_read (G : Completion.Geometry d) (hσ : G.surfaceCharts = (G₀ d).surfaceCharts)
    (Ω : SurfaceCurvature G) (k : Coeff d) (hread : ChartRead d Ω k)
    (f : PuncturedSource d → ℝ) (hf : CoreLine d k f) (hz : EndZero d k)
    (ω₀ : ℝ) (hint : (∫ p, f p ∂properSourceAreaMeasure d) =
      -(8 * Real.pi) * ω₀ * (positiveDoublePointCount d : ℝ)) :
    fullSurfaceMonopoleIntegral G Ω = -8 * (positiveDoublePointCount d : ℝ) * ω₀ := by
  have hm : MeasurableSet endParameterRegion := by
    unfold endParameterRegion
    exact ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).measurableSet
  have he (e : Bool) : (∫ z in endParameterRegion, endMonopoleDensity G Ω e z) = 0 := by
    rw [setIntegral_congr_fun hm (show EqOn (endMonopoleDensity G Ω e)
      (fun _ => (0:ℝ)) endParameterRegion from fun z h => end_read G Ω k hread hz e z h)]
    simp
  unfold fullSurfaceMonopoleIntegral
  simp only [he,Finset.sum_const_zero,add_zero,core_read d G hσ Ω k hread f hf,integral_div,hint]
  field_simp [Real.pi_ne_zero]

private def Carries.{u} {ν : ℕ} {ω₀ : ℝ} (S : Raw.{u} d ν ω₀) : Prop :=
  S.completion.surfaceCharts = (CompletionGeometryAssembly.geometryData d).surfaceCharts ∧
  Anchored S.completion S.metricData.normalCharts ∧
  ∃ (V : Set (Completion.Ambient d)) (k : Coeff d),
    IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧
    (∀ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F → Plateau S F V k) ∧
    EndZero d k ∧ ∃ f : PuncturedSource d → ℝ,
      CoreLine d k f ∧ Integrable f (properSourceAreaMeasure d) ∧
        (∫ p, f p ∂properSourceAreaMeasure d) =
          -(8 * Real.pi) * ω₀ * (positiveDoublePointCount d : ℝ)

private def TwoReads.{u} {ν : ℕ} {ω₀ : ℝ} (S : Raw.{u} d ν ω₀) : Prop :=
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  ∃ F : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
    (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
      = 4 * (positiveDoublePointCount d : ℝ) * ω₀^2 ∧
    ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
      fullSurfaceMonopoleIntegral S.completion Ω = -8 * (positiveDoublePointCount d : ℝ) * ω₀

private theorem read_both.{u} {ν : ℕ} {ω₀ : ℝ} (S R : Raw.{u} d ν ω₀)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood)
    (hAtlas : R.completion.ambientCharts.atlas = S.completion.ambientCharts.atlas)
    (hNormal : ∀ t, (R.metricData.normalCharts t).chart = (S.metricData.normalCharts t).chart)
    (hσ : R.completion.surfaceCharts = S.completion.surfaceCharts)
    (hR : R.GeometryConditions) (hν : 0 < ν)
    (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle)
    (hm : Moves S R hF F F') (ha : MovesAxis S R hF)
    (hC : Carries S)
    (hr : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (hr' : ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F')
    (hκ : letI : MeasurableSpace (ASDGeometry.Complement R.completion) := borel _
      (∫ q, ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F' q ∂R.measure)
        = 4 * (positiveDoublePointCount d : ℝ) * ω₀^2) :
    TwoReads R := by
  refine ⟨F',hr',hκ,?_⟩
  intro Ω hΩ
  obtain ⟨hσ₀,hd,V,k,hV,hinc,hp,hz,f,hf,_,hi⟩ := hC
  have he : Anchored R.completion (fun t => (R.atlas.charts t).chart) :=
    move_anchored (fun t => (congrArg AdaptedNormalChart.chart
      (hR.atlasReduction.1 t)).trans (hNormal t)) hd
  have hp' : PairRead R F' V k :=
    first_on_regular_lift S R hF hN hAtlas hNormal hR hν F F' hm ha V k (hp F hr)
  have hv := read_from_plateau R F' V hV hinc k hp' hν (hσ.trans hσ₀) he Ω hΩ
  exact whole_read R.completion (hσ.trans hσ₀) Ω k hv f hf hz ω₀ hi

theorem supplied_read :
∀ (m : ℕ) (_hm : 2 ≤ m) (xSpec : ParameterInterval m), xSpec ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * xSpec.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ),
    0 < ρ →
    (∀ t, IsOpen (W t) ∧ (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    ∀ (β : Bool → LongitudeForm)
      (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    per true = -(xSpec.val * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    let k := fun (t : Completion.Surface d) (y : Model 2) =>
      normalCurvatureRead (fun z : Model 2 => (b₀ (L₀ t z)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)) y -
        xSpec.val * normalCurvatureRead (A t) y
    (∀ (e : Bool) (q : Circle × Completion.PositiveTime),
      let t := endSurface d e q
      k t ((surfaceChart d t).symm t) = 0) ∧
    ∃ f : PuncturedSource d → ℝ,
      (∀ p : PuncturedSource d,
        let t := Completion.surfaceCore d p
        let e := surfaceChart d t
        let θ := e.symm ∘ Completion.surfaceCore d
        let J := ((mvfderiv (𝓡∂ 2) θ p).comp
          (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
        k t (θ p) * J = f p) ∧ Integrable f (properSourceAreaMeasure d) ∧
        (∫ p, f p ∂properSourceAreaMeasure d) =
          -(8 * Real.pi) * xSpec.val * (positiveDoublePointCount d : ℝ) := by
  intro m hm xSpec hx ν ell hν hc K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro W L₀ b₀ A ρ hρ hW hL hA β Fs hβ hFs hb₀ hend period per hout hin k
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    _, Ω₀, α₀, _, _, _, _, hread, hzero, _, _, _, _, _, _, hcore⟩ :=
    spectral_disks_supply_the_actual_rims_and_every_corrected_core_flux
      m hm xSpec hx ν ell hν hc d
  have hak (a : Completion.Surface d) (y : Model 2) (hy : y ∈ W a) :
      normalCurvatureRead (A a) y =
        normalCurvatureRead (CompletionScalarNormalReadout.chartConnection d a) y := by
    have he : A a =ᶠ[𝓝 y] CompletionScalarNormalReadout.chartConnection d a :=
      (hW a).1.eventually_mem hy |>.mono (fun _ hz => hA a hz)
    unfold normalCurvatureRead
    rw [he.fderiv_eq]
  constructor
  · intro e q a
    let χ := surfaceChart d a
    let y := χ.symm a
    have hy : y ∈ W a := (hW a).2.1
    have hy' : y ∈ χ.source := (hW a).2.2 hy
    have hχ : χ y = endSurface d e q := χ.right_inv (surfaceChart_spec d a).2.1
    have hB := (the_completed_baseline_has_zero_chart_curl_on_both_open_ends
      d β ρ Fs b₀ hρ hβ hFs hb₀ hend a y hy' e q hχ).2.2
    have hz : Ω₀ (χ y) = 0 := hzero e (χ y) ⟨q,hχ.symm⟩
    have hdiff (r s : Model 2) :
        fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y r s -
          fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y s r = 0 := by
      rewrite [← hread.1 a y hy' r s,hz]
      rfl
    have hzA : normalCurvatureRead (A a) y = 0 :=
      (hak a y hy).trans (hdiff _ _)
    change normalCurvatureRead (Base d b₀ L₀ a) y -
      xSpec.val * normalCurvatureRead (A a) y = 0
    rw [hzA,mul_zero,sub_zero]
    unfold Base
    rw [hL a]
    exact hB
  · obtain ⟨_,_,_,_,_,hs⟩ := hcore Ω₀ α₀ hread
    obtain ⟨_,_,_,_,_,_,_,hi,he,_⟩ := hs β ρ Fs b₀ hρ hβ hFs hb₀ hend xSpec.val hout hin
    refine ⟨_,?_,hi,he⟩
    intro p a χ θ J
    have hp : p ∈ goodCorePatch d a := (surfaceChart_spec d a).2.1
    have hy : θ p ∈ W a := (hW a).2.1
    obtain ⟨_,hlocal,_,_,_,_,hcomp⟩ :=
      corrected_chart_curl_has_its_signed_proper_source_coefficient d b₀ hb₀
        a (W a) (A a) xSpec.val (hW a).1 (hW a).2.2 (hA a)
    have hu := ((hcomp Ω₀ α₀ hread).1 p hp hy).2.2.2.1
    rw [hlocal hy] at hu
    change (normalCurvatureRead (Base d b₀ L₀ a) (θ p) -
      xSpec.val * normalCurvatureRead (A a) (θ p)) * J = _
    rw [hak a (θ p) hy]
    unfold Base
    rw [hL a]
    exact hu

private theorem checkedExpected :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (xSpec : ParameterInterval m), xSpec ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * xSpec.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ),
    0 < ρ →
    (∀ t, IsOpen (W t) ∧ (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    ∀ (β : Bool → LongitudeForm)
      (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    per true = -(xSpec.val * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    let k := fun (t : Completion.Surface d) (y : Model 2) =>
      normalCurvatureRead (fun z : Model 2 => (b₀ (L₀ t z)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)) y -
        xSpec.val * normalCurvatureRead (A t) y
    (∀ (e : Bool) (q : Circle × Completion.PositiveTime),
      let t := endSurface d e q
      k t ((surfaceChart d t).symm t) = 0) ∧
    ∃ f : PuncturedSource d → ℝ,
      (∀ p : PuncturedSource d,
        let t := Completion.surfaceCore d p
        let e := surfaceChart d t
        let θ := e.symm ∘ Completion.surfaceCore d
        let J := ((mvfderiv (𝓡∂ 2) θ p).comp
          (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
        k t (θ p) * J = f p) ∧ Integrable f (properSourceAreaMeasure d) ∧
        (∫ p, f p ∂properSourceAreaMeasure d) =
          -(8 * Real.pi) * xSpec.val * (positiveDoublePointCount d : ℝ) := supplied_read

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
