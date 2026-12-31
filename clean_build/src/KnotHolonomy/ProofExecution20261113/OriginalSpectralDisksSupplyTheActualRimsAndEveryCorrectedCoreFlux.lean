import KnotHolonomy.ProofExecution20261113.OriginalSameHorizontalFluxReadsBothSheetAdjustedRims
import KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimPeriodsFixTheEntireCoreCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms (LongitudeForm)
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open OriginalProperSourceLogarithmicFormsAreLocallyClosed
open OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open OriginalCorrectedRimsComputeActualCoreCurvature
open OriginalTwoActualRimPeriodsFixTheEntireCoreCurvature
open OriginalTheCompositeCoreBaselineHasItsSignedRadialFlux
open KnotHolonomy.Family
open KnotHolonomy.Dots.Interface
open OriginalTwoActualRimFunctionsComputeCoreCurvature
open OriginalSameHorizontalFluxReadsBothSheetAdjustedRims

namespace KnotHolonomy.ProofExecution20261113.OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux

/-- The two readings must come from one disk and one choice of its positive
frame. Forget the boundary representative only after extracting both periods. -/
private theorem spectral_periods :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) ∧
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) ∧
        ContDiff ℝ ∞ WOut ∧ (∀ t, WOut t ≠ 0) ∧
        ContDiff ℝ ∞ WIn ∧ (∀ t, WIn t ≠ 0) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 := by
  intro m hm x hx ν ell hν hc K d Fr g U L
  obtain ⟨_B, _, _, _, _, _, _β, _r, _, _, _, _δ, _χ, _η, _bEnd, _F,
    _, _, _, _, _, _, hD⟩ :=
    the_same_horizontal_surface_has_both_sheet_adjusted_periods_and_their_signed_difference.{0}
      m hm x hx ν ell hν hc
  -- Project the pair before forgetting the longitudinal form. This keeps the
  -- inner representative in the very same frame as the outer inverse column.
  obtain ⟨_, hpair, _⟩ := hD d
  obtain ⟨Q, _p, _j, _θ, _, hQ, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilled⟩ :=
    hpair
  obtain ⟨w, _R, _, _, _, hrim, _, _, _, _, _, _, _, _, _, _, _, _, _, hadj, _⟩ :=
    hfilled
  obtain ⟨_, _, hso, hno, hsi, hni, _, _, _, _, hpo, hpi, _⟩ := hadj
  exact ⟨Q, w, hQ, hrim, hso, hno, hsi, hni, hpo, hpi⟩

private theorem count_from_curvature (c p I : ℝ)
    (hI : I = 2 * Real.pi * (4 * p - c)) :
    c / 4 + I / (8 * Real.pi) = p := by
  rw [hI]
  field_simp [Real.pi_ne_zero]
  ring

private theorem cancel_reference_period (c p I omega : ℝ)
    (hI : I = 2 * Real.pi * (4 * p - c)) :
    -(omega * (2 * Real.pi)) * c - omega * I = -(8 * Real.pi) * omega * p := by
  rw [hI]
  ring

/-- Transfer equality of the actual two-forms to the signed density, before
restricting to any measurable part of the punctured source. -/
private theorem same_density {K : Representative} (d : ImmersedDisk K)
    (Db α α' : ProperSourceTwoForm d) (omega : ℝ) (he : α' = α) :
    let f := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α p)
    let f' := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α' p)
    let μ := properSourceAreaMeasure d
    f' = f ∧ ∀ V : Set (PuncturedSource d),
      (∫ p in V, f' p ∂μ) = (∫ p in V, f p ∂μ) ∧
      (∫ p in V, |f' p| ∂μ) = (∫ p in V, |f p| ∂μ) := by
  subst α'
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem spectral_disks_supply_the_actual_rims_and_every_corrected_core_flux :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) ∧
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) ∧
        ContDiff ℝ ∞ WOut ∧ (∀ t, WOut t ≠ 0) ∧
        ContDiff ℝ ∞ WIn ∧ (∀ t, WIn t ≠ 0) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 ∧
        let W := fun e : Bool => if e then WOut else WIn
        let D := fun e => angularRate (W e)
        ∃ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
          (Ω₀ : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
          (α₀ : ProperSourceTwoForm d) (c : E2 → ℝ),
          ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
            (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
              (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
          IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
          IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
          readsActualCurvature d Ω₀ α₀ ∧
          (∀ (side : Bool) (q : Completion.Surface d),
            q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω₀ q = 0) ∧
          (∀ p : PuncturedSource d, properSourceFormRatio d p (α₀ p) = c p) ∧
          properSourceIntrinsicExteriorDerivative d A = α₀ ∧
          ProperSourceFormIntegrable d α₀ ∧
          properSourceIntrinsicIntegral d α₀ = (∫ x in (PuncturedSource d), c x) ∧
          (∫ x in (PuncturedSource d), c x) =
            2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (W e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
        ∀ (Ω : ∀ q : Completion.Surface d,
            TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
          (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        α = α₀ ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
        properSourceIntrinsicIntegral d α =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
        (correctionInteger m : ℝ) / 4 + properSourceIntrinsicIntegral d α / (8 * Real.pi) =
          (positiveDoublePointCount d : ℝ) ∧
        ∀ (β : Bool → LongitudeForm) (ρ : ℝ)
          (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
          (b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
        0 < ρ →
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
        let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
        ∀ omega : ℝ,
        P true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
        P false = 0 →
        let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
        let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv IC IA F p)
        let Db := properSourceIntrinsicExteriorDerivative d b
        let f := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α p)
        let μ := properSourceAreaMeasure d
        let γ : ProperSourceTwoForm d := fun p => Db p - omega • α p
        (∀ e, properSourceIntrinsicBoundaryCovectorDensity d b e = period e) ∧
        (∀ e, IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d b e)
          (Icc (-Real.pi) Real.pi) volume) ∧
        ProperSourceFormIntegrable d Db ∧
        properSourceIntrinsicIntegral d Db = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∀ p, properSourceFormRatio d p (γ p) = f p) ∧
        ProperSourceFormIntegrable d γ ∧
        properSourceIntrinsicIntegral d γ = (∫ p, f p ∂μ) ∧
        Integrable f μ ∧
        (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
        properSourceIntrinsicIntegral d γ =
          -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
        (∀ V : Set (PuncturedSource d),
          IntegrableOn f V μ ∧
          IntegrableOn (fun p => |f p|) V μ ∧
          (∫ p in V, properSourceFormRatio d p (γ p) ∂μ) = (∫ p in V, f p ∂μ) ∧
          (∫ p in V, |properSourceFormRatio d p (γ p)| ∂μ) = (∫ p in V, |f p| ∂μ)) ∧
        ∀ (Ω' : ∀ q : Completion.Surface d,
            TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
          (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
        let f' := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α' p)
        α' = α ∧ f' = f ∧ ∀ V : Set (PuncturedSource d),
          (∫ p in V, f' p ∂μ) = (∫ p in V, f p ∂μ) ∧
          (∫ p in V, |f' p| ∂μ) = (∫ p in V, |f p| ∂μ) := by
  intro m hm x hx ν ell hν hc K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro Fr g U L
  obtain ⟨Q, w, hQ, hw, hso, hno, hsi, hni, hpo, hpi⟩ :=
    spectral_periods m hm x hx ν ell hν hc d
  have hcurv := the_two_actual_rim_periods_fix_the_entire_core_curvature
    d m Q w hQ hw hso hno hsi hni hpo hpi
  obtain ⟨A, Ω₀, α₀, c, hsm, ho, hi, hall, hr₀, hend₀, hratio₀, hder₀, hint₀, hv₀, _, hpair⟩ :=
    the_two_actual_rim_functions_compute_core_curvature d
  obtain ⟨hperiods, _⟩ := hpair Q w hQ hw hso hno hsi hni
  have hcval := hv₀.symm.trans (hcurv Ω₀ α₀ hr₀)
  refine ⟨Q, w, hQ, hw, hso, hno, hsi, hni, hpo, hpi, ?_⟩
  intro W D
  refine ⟨A, Ω₀, α₀, c, hsm, ho, hi, hr₀, hend₀, hratio₀, hder₀, hint₀, hv₀,
    hcval, hperiods, ?_⟩
  intro Ω α hr
  obtain ⟨hder, hα, hstokes⟩ := hall Ω α hr
  have hI := hcurv Ω α hr
  refine ⟨hder.symm.trans hder₀, hα, hstokes, hI, count_from_curvature _ _ _ hI, ?_⟩
  intro β ρ Fs b₀ hρ hβ hFs hb₀ hend period P omega hout hin F b Db f μ γ
  obtain ⟨_, _, _, _, hdensity, hper, hDb, hv, hratio, hγ, hmatch, hf, heval, hlocal, _⟩ :=
    the_composite_core_baseline_has_its_signed_radial_flux
      d β ρ Fs b₀ hρ hβ hFs hb₀ hend m omega α hout hin hα
  have hflux := heval.trans (cancel_reference_period _ _ _ omega hI)
  refine ⟨hdensity, hper, hDb, hv, hratio, hγ, hmatch, hf, hflux, hmatch.trans hflux, hlocal, ?_⟩
  intro Ω' α' hr' f'
  have he := (hall Ω' α' hr').1.symm.trans hder
  exact ⟨he, same_density d Db α α' omega he⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) ∧
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) ∧
        ContDiff ℝ ∞ WOut ∧ (∀ t, WOut t ≠ 0) ∧
        ContDiff ℝ ∞ WIn ∧ (∀ t, WIn t ≠ 0) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 ∧
        let W := fun e : Bool => if e then WOut else WIn
        let D := fun e => angularRate (W e)
        ∃ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
          (Ω₀ : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
          (α₀ : ProperSourceTwoForm d) (c : E2 → ℝ),
          ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
            (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
              (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
          IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
          IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
          readsActualCurvature d Ω₀ α₀ ∧
          (∀ (side : Bool) (q : Completion.Surface d),
            q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω₀ q = 0) ∧
          (∀ p : PuncturedSource d, properSourceFormRatio d p (α₀ p) = c p) ∧
          properSourceIntrinsicExteriorDerivative d A = α₀ ∧
          ProperSourceFormIntegrable d α₀ ∧
          properSourceIntrinsicIntegral d α₀ = (∫ x in (PuncturedSource d), c x) ∧
          (∫ x in (PuncturedSource d), c x) =
            2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (W e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
        ∀ (Ω : ∀ q : Completion.Surface d,
            TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
          (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        α = α₀ ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
        properSourceIntrinsicIntegral d α =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
        (correctionInteger m : ℝ) / 4 + properSourceIntrinsicIntegral d α / (8 * Real.pi) =
          (positiveDoublePointCount d : ℝ) ∧
        ∀ (β : Bool → LongitudeForm) (ρ : ℝ)
          (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
          (b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
        0 < ρ →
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
        let P := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
        ∀ omega : ℝ,
        P true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
        P false = 0 →
        let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
        let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv IC IA F p)
        let Db := properSourceIntrinsicExteriorDerivative d b
        let f := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α p)
        let μ := properSourceAreaMeasure d
        let γ : ProperSourceTwoForm d := fun p => Db p - omega • α p
        (∀ e, properSourceIntrinsicBoundaryCovectorDensity d b e = period e) ∧
        (∀ e, IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d b e)
          (Icc (-Real.pi) Real.pi) volume) ∧
        ProperSourceFormIntegrable d Db ∧
        properSourceIntrinsicIntegral d Db = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∀ p, properSourceFormRatio d p (γ p) = f p) ∧
        ProperSourceFormIntegrable d γ ∧
        properSourceIntrinsicIntegral d γ = (∫ p, f p ∂μ) ∧
        Integrable f μ ∧
        (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
        properSourceIntrinsicIntegral d γ =
          -(8 * Real.pi) * omega * (positiveDoublePointCount d : ℝ) ∧
        (∀ V : Set (PuncturedSource d),
          IntegrableOn f V μ ∧
          IntegrableOn (fun p => |f p|) V μ ∧
          (∫ p in V, properSourceFormRatio d p (γ p) ∂μ) = (∫ p in V, f p ∂μ) ∧
          (∫ p in V, |properSourceFormRatio d p (γ p)| ∂μ) = (∫ p in V, |f p| ∂μ)) ∧
        ∀ (Ω' : ∀ q : Completion.Surface d,
            TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
          (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
        let f' := fun p => properSourceFormRatio d p (Db p) - omega * properSourceFormRatio d p (α' p)
        α' = α ∧ f' = f ∧ ∀ V : Set (PuncturedSource d),
          (∫ p in V, f' p ∂μ) = (∫ p in V, f p ∂μ) ∧
          (∫ p in V, |f' p| ∂μ) = (∫ p in V, |f p| ∂μ) := spectral_disks_supply_the_actual_rims_and_every_corrected_core_flux

end KnotHolonomy.ProofExecution20261113.OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux
