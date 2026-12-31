import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedPhysicalFramesPreserveTheActualKappaDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalASDTransportedPhysicalFramesPreserveTheActualKappaDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredChartsKeepTheActualKappaAndItsRestrictedTests

universe u

open private represented_kappa_tests from
  KnotHolonomy.ProofExecution20261113.OriginalASDTransportedPhysicalFramesPreserveTheActualKappaDensity
open private original_reference_has_its_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

-- The representatives are obtained once, before the pointwise transports
-- are chosen. In particular neither D nor L needs to be measurable.
private theorem configurations_agree
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (hF' : ASDClosedGraph.CurvatureRepresents E' A'.val.val F')
    (h : ∀ q : ASDGeometry.Complement G',
      ∃ (D : Model 4 ≃L[ℝ] Model 4)
        (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
        (∀ v : Fin 4 → Model 4,
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => D (v i))) ∧
        (∀ v w : Model 4,
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
            (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
            (ASDGeometry.complementCharts G) g q (D v) (D w)) ∧
        ∀ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
          ASDClosedGraph.CurvatureRepresents E A.val.val F →
          ASDClosedGraph.CurvatureRepresents E' A'.val.val F' →
          ∀ (v w : Model 4) (z : E'.Fiber q),
            L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z)) :
    ∀ q : ASDGeometry.Complement G',
      ASDConfiguration.kappaDensity E' g' A' q =
        ASDConfiguration.kappaDensity E g A q := by
  intro q
  obtain ⟨D, L, ho, hg, hcurv⟩ := h q
  have hact : ∀ (v w : Model 4) (z : E'.Fiber q),
      L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z) :=
    hcurv F F' hF hF'
  exact transported_physical_frames_preserve_the_actual_kappa_density
    G G' g g' E E' A A' F F' q D L hF hF' ho hg hact

-- Equality of the functions also identifies integrability. This distinction
-- matters when the totalized integral vanishes for a nonintegrable function.
private theorem all_volume_measures
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (h : ∀ q : ASDGeometry.Complement G',
      ASDConfiguration.kappaDensity E' g' A' q =
        ASDConfiguration.kappaDensity E g A q) :
    ∀ ν : ASDGeometry.VolumeMeasure G',
      (ASDConfiguration.KappaIntegrable E' g' ν A' ↔
        ASDConfiguration.KappaIntegrable E g ν A) ∧
      ASDConfiguration.kappa E' g' ν A' = ASDConfiguration.kappa E g ν A := by
  let P := ASDGeometry.Complement G'
  let _ : MeasurableSpace P := borel P
  let f' : P → ℝ := ASDConfiguration.kappaDensity E' g' A'
  let f : P → ℝ := ASDConfiguration.kappaDensity (G := G) E g A
  have he : f' = f := funext h
  intro ν
  constructor
  · change Integrable f' ν ↔ Integrable f ν
    rw [he]
  · change (∫ q, f' q ∂ν) = ∫ q, f q ∂ν
    rw [he]

private theorem restricted_volumes
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (μ : ASDGeometry.VolumeMeasure G')
    (h : ∀ ν : ASDGeometry.VolumeMeasure G',
      (ASDConfiguration.KappaIntegrable E' g' ν A' ↔
        ASDConfiguration.KappaIntegrable E g ν A) ∧
      ASDConfiguration.kappa E' g' ν A' = ASDConfiguration.kappa E g ν A) :
    let P := ASDGeometry.Complement G'
    letI : MeasurableSpace P := borel P
    let f' : P → ℝ := ASDConfiguration.kappaDensity E' g' A'
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := G) E g A
    (∀ s : Set P,
      (ASDConfiguration.KappaIntegrable E' g' (μ.restrict s) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.restrict s) A) ∧
      ASDConfiguration.kappa E' g' (μ.restrict s) A' =
        ASDConfiguration.kappa E g (μ.restrict s) A ∧
      (∫ q in s, f' q ∂μ) = ∫ q in s, f q ∂μ) ∧
    (∀ ρ : P → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable E' g' (μ.withDensity ρ) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.withDensity ρ) A) ∧
      ASDConfiguration.kappa E' g' (μ.withDensity ρ) A' =
        ASDConfiguration.kappa E g (μ.withDensity ρ) A) := by
  intro P
  let _ : MeasurableSpace P := borel P
  intro f' f
  constructor
  · intro s
    obtain ⟨hi, he⟩ := h (μ.restrict s)
    have hset : (∫ q in s, f' q ∂μ) = ∫ q in s, f q ∂μ := he
    exact ⟨hi, he, hset⟩
  · intro ρ
    exact h (μ.withDensity ρ)

private theorem restricted_real_tests
    {P : Type} [MeasurableSpace P] (μ : Measure P)
    (f' f : P → ℝ) (h : ∀ q, f' q = f q) :
    (∀ w : P → ℝ,
      (Integrable (fun q => w q * f' q) μ ↔
        Integrable (fun q => w q * f q) μ) ∧
      (∫ q, w q * f' q ∂μ) = (∫ q, w q * f q ∂μ) ∧
      ∀ s : Set P,
        (IntegrableOn (fun q => w q * f' q) s μ ↔
          IntegrableOn (fun q => w q * f q) s μ) ∧
        (∫ q in s, w q * f' q ∂μ) = (∫ q in s, w q * f q ∂μ) ∧
        (∫ q in s, |w q * f' q| ∂μ) = (∫ q in s, |w q * f q| ∂μ)) := by
  intro w
  have hw : (fun q => w q * f' q) = (fun q => w q * f q) := by
    funext q
    exact congrArg (fun x => w q * x) (h q)
  have hν (ν : Measure P) :
      (Integrable (fun q => w q * f' q) ν ↔
        Integrable (fun q => w q * f q) ν) ∧
      (∫ q, w q * f' q ∂ν) = ∫ q, w q * f q ∂ν := by
    rw [hw]
    exact ⟨Iff.rfl, rfl⟩
  refine ⟨(hν μ).1, (hν μ).2, ?_⟩
  intro s
  obtain ⟨hi, he⟩ := hν (μ.restrict s)
  refine ⟨hi, he, ?_⟩
  exact integral_congr_ae (Eventually.of_forall fun q =>
    congrArg (fun t : ℝ => |t|) (congrFun hw q))

-- Keep the representatives available to the closed-graph consumer,
-- including the signed integral value and the integrability premise.
private theorem representative_tests
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (hF' : ASDClosedGraph.CurvatureRepresents E' A'.val.val F')
    (h : ∀ q : ASDGeometry.Complement G',
      ASDConfiguration.kappaDensity E' g' A' q =
        ASDConfiguration.kappaDensity E g A q) :
    let P := ASDGeometry.Complement G'
    letI : MeasurableSpace P := borel P
    (∃ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
      ASDClosedGraph.CurvatureRepresents E A.val.val F ∧
      ASDClosedGraph.CurvatureRepresents E' A'.val.val F' ∧
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) E g F
      let c' : P → ℝ := ASDClosedGraph.curvatureKappaDensity E' g' F'
      (∀ q : P, c' q = c q) ∧
      ∀ ν : ASDGeometry.VolumeMeasure G',
        (Integrable c' ν ↔ Integrable c ν) ∧
        (∫ q, c' q ∂ν) = ASDConfiguration.kappa E g ν A ∧
        (∫ q, c q ∂ν) = ASDConfiguration.kappa E' g' ν A' ∧
        ∀ w : P → ℝ,
          (Integrable (fun q => w q * c' q) ν ↔
            Integrable (fun q => w q * c q) ν) ∧
          (∫ q, w q * c' q ∂ν) = (∫ q, w q * c q ∂ν) ∧
          ∀ (s : Set P) (p : ℝ≥0∞),
            (MemLp (fun q => w q * c' q) p (ν.restrict s) ↔
              MemLp (fun q => w q * c q) p (ν.restrict s)) ∧
            eLpNorm (fun q => w q * c' q) p (ν.restrict s) =
              eLpNorm (fun q => w q * c q) p (ν.restrict s)) := by
  intro P
  let _ : MeasurableSpace P := borel P
  let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) E g F
  let c' : P → ℝ := ASDClosedGraph.curvatureKappaDensity E' g' F'
  let f : P → ℝ := ASDConfiguration.kappaDensity (G := G) E g A
  let f' : P → ℝ := ASDConfiguration.kappaDensity E' g' A'
  obtain ⟨hc, ht⟩ := represented_kappa_tests g E A F hF
  obtain ⟨hc', ht'⟩ := represented_kappa_tests g' E' A' F' hF'
  have hf : f' = f := funext h
  have hcc : c' = c := hc'.trans (hf.trans hc.symm)
  refine ⟨F, F', hF, hF', fun q => congrFun hcc q, ?_⟩
  intro ν
  obtain ⟨hi, he⟩ := all_volume_measures G G' g g' E E' A A' h ν
  obtain ⟨hi₀, he₀, hw₀, hnorm₀⟩ := ht ν
  obtain ⟨hi₁, he₁, hw₁, hnorm₁⟩ := ht' ν
  refine ⟨hi₁.trans (hi.trans hi₀.symm), he₁.trans he, he₀.trans he.symm, ?_⟩
  intro w
  obtain ⟨hwi, hwe, _⟩ := restricted_real_tests ν f' f h w
  refine ⟨(hw₁ w).1.trans (hwi.trans (hw₀ w).1.symm),
    (hw₁ w).2.trans (hwe.trans (hw₀ w).2.symm), ?_⟩
  intro s p
  have hmid :
      (MemLp (fun q => w q * f' q) p (ν.restrict s) ↔
        MemLp (fun q => w q * f q) p (ν.restrict s)) ∧
      eLpNorm (fun q => w q * f' q) p (ν.restrict s) =
        eLpNorm (fun q => w q * f q) p (ν.restrict s) := by
    rw [hf]
    exact ⟨Iff.rfl, rfl⟩
  obtain ⟨hl₀, hn₀⟩ := hnorm₀ w s p
  obtain ⟨hl₁, hn₁⟩ := hnorm₁ w s p
  exact ⟨hl₁.trans (hmid.1.trans hl₀.symm),
    hn₁.trans (hmid.2.trans hn₀.symm)⟩

/-- Curvature transport identifies the pointwise Chern density, its integral
on the common complement, and every restricted or weighted test. -/
theorem measured_charts_keep_the_actual_kappa_and_its_restricted_tests :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (μ : ASDGeometry.VolumeMeasure G'),
    (∀ q : ASDGeometry.Complement G',
      ∃ (D : Model 4 ≃L[ℝ] Model 4)
        (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
        (∀ v : Fin 4 → Model 4,
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => D (v i))) ∧
        (∀ v w : Model 4,
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
            (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
            (ASDGeometry.complementCharts G) g q (D v) (D w)) ∧
        ∀ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
          ASDClosedGraph.CurvatureRepresents E A.val.val F →
          ASDClosedGraph.CurvatureRepresents E' A'.val.val F' →
          ∀ (v w : Model 4) (z : E'.Fiber q),
            L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z)) →
    let P := ASDGeometry.Complement G'
    letI : MeasurableSpace P := borel P
    let f' : P → ℝ := ASDConfiguration.kappaDensity E' g' A'
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := G) E g A
    (∀ q : P, f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable E' g' μ A' ↔
      ASDConfiguration.KappaIntegrable E g μ A) ∧
    ASDConfiguration.kappa E' g' μ A' = ASDConfiguration.kappa E g μ A ∧
    (∀ s : Set P,
      (ASDConfiguration.KappaIntegrable E' g' (μ.restrict s) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.restrict s) A) ∧
      ASDConfiguration.kappa E' g' (μ.restrict s) A' =
        ASDConfiguration.kappa E g (μ.restrict s) A ∧
      (∫ q in s, f' q ∂μ) = ∫ q in s, f q ∂μ) ∧
    (∀ ρ : P → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable E' g' (μ.withDensity ρ) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.withDensity ρ) A) ∧
      ASDConfiguration.kappa E' g' (μ.withDensity ρ) A' =
        ASDConfiguration.kappa E g (μ.withDensity ρ) A) ∧
    (∀ w : P → ℝ,
      (Integrable (fun q => w q * f' q) μ ↔
        Integrable (fun q => w q * f q) μ) ∧
      (∫ q, w q * f' q ∂μ) = (∫ q, w q * f q ∂μ) ∧
      ∀ s : Set P,
        (IntegrableOn (fun q => w q * f' q) s μ ↔
          IntegrableOn (fun q => w q * f q) s μ) ∧
        (∫ q in s, w q * f' q ∂μ) = (∫ q in s, w q * f q ∂μ) ∧
        (∫ q in s, |w q * f' q| ∂μ) = (∫ q in s, |w q * f q| ∂μ)) ∧
    (∃ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
      ASDClosedGraph.CurvatureRepresents E A.val.val F ∧
      ASDClosedGraph.CurvatureRepresents E' A'.val.val F' ∧
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) E g F
      let c' : P → ℝ := ASDClosedGraph.curvatureKappaDensity E' g' F'
      (∀ q : P, c' q = c q) ∧
      ∀ ν : ASDGeometry.VolumeMeasure G',
        (Integrable c' ν ↔ Integrable c ν) ∧
        (∫ q, c' q ∂ν) = ASDConfiguration.kappa E g ν A ∧
        (∫ q, c q ∂ν) = ASDConfiguration.kappa E' g' ν A' ∧
        ∀ w : P → ℝ,
          (Integrable (fun q => w q * c' q) ν ↔
            Integrable (fun q => w q * c q) ν) ∧
          (∫ q, w q * c' q ∂ν) = (∫ q, w q * c q ∂ν) ∧
          ∀ (s : Set P) (p : ℝ≥0∞),
            (MemLp (fun q => w q * c' q) p (ν.restrict s) ↔
              MemLp (fun q => w q * c q) p (ν.restrict s)) ∧
            eLpNorm (fun q => w q * c' q) p (ν.restrict s) =
              eLpNorm (fun q => w q * c q) p (ν.restrict s)) := by
  intro K d G G' g g' E E' A A' μ h P
  let _ : MeasurableSpace P := borel P
  intro f' f
  obtain ⟨F, hF⟩ := original_reference_has_its_curvature E A
  obtain ⟨F', hF'⟩ := original_reference_has_its_curvature E' A'
  have hpoint : ∀ q : P, f' q = f q :=
    configurations_agree G G' g g' E E' A A' F F' hF hF' h
  have hvol := all_volume_measures G G' g g' E E' A A' hpoint
  obtain ⟨hi, he⟩ := hvol μ
  obtain ⟨hs, hρ⟩ :=
    restricted_volumes G G' g g' E E' A A' μ hvol
  exact ⟨hpoint, hi, he, hs, hρ, restricted_real_tests μ f' f hpoint,
    representative_tests G G' g g' E E' A A' F F' hF hF' hpoint⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (μ : ASDGeometry.VolumeMeasure G'),
    (∀ q : ASDGeometry.Complement G',
      ∃ (D : Model 4 ≃L[ℝ] Model 4)
        (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
        (∀ v : Fin 4 → Model 4,
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => D (v i))) ∧
        (∀ v w : Model 4,
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
            (ASDGeometry.complementCharts G') g' q v w =
          @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
            (ASDGeometry.complementCharts G) g q (D v) (D w)) ∧
        ∀ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
          ASDClosedGraph.CurvatureRepresents E A.val.val F →
          ASDClosedGraph.CurvatureRepresents E' A'.val.val F' →
          ∀ (v w : Model 4) (z : E'.Fiber q),
            L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z)) →
    let P := ASDGeometry.Complement G'
    letI : MeasurableSpace P := borel P
    let f' : P → ℝ := ASDConfiguration.kappaDensity E' g' A'
    let f : P → ℝ := ASDConfiguration.kappaDensity (G := G) E g A
    (∀ q : P, f' q = f q) ∧
    (ASDConfiguration.KappaIntegrable E' g' μ A' ↔
      ASDConfiguration.KappaIntegrable E g μ A) ∧
    ASDConfiguration.kappa E' g' μ A' = ASDConfiguration.kappa E g μ A ∧
    (∀ s : Set P,
      (ASDConfiguration.KappaIntegrable E' g' (μ.restrict s) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.restrict s) A) ∧
      ASDConfiguration.kappa E' g' (μ.restrict s) A' =
        ASDConfiguration.kappa E g (μ.restrict s) A ∧
      (∫ q in s, f' q ∂μ) = ∫ q in s, f q ∂μ) ∧
    (∀ ρ : P → ℝ≥0∞,
      (ASDConfiguration.KappaIntegrable E' g' (μ.withDensity ρ) A' ↔
        ASDConfiguration.KappaIntegrable E g (μ.withDensity ρ) A) ∧
      ASDConfiguration.kappa E' g' (μ.withDensity ρ) A' =
        ASDConfiguration.kappa E g (μ.withDensity ρ) A) ∧
    (∀ w : P → ℝ,
      (Integrable (fun q => w q * f' q) μ ↔
        Integrable (fun q => w q * f q) μ) ∧
      (∫ q, w q * f' q ∂μ) = (∫ q, w q * f q ∂μ) ∧
      ∀ s : Set P,
        (IntegrableOn (fun q => w q * f' q) s μ ↔
          IntegrableOn (fun q => w q * f q) s μ) ∧
        (∫ q in s, w q * f' q ∂μ) = (∫ q in s, w q * f q ∂μ) ∧
        (∫ q in s, |w q * f' q| ∂μ) = (∫ q in s, |w q * f q| ∂μ)) ∧
    (∃ (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E'),
      ASDClosedGraph.CurvatureRepresents E A.val.val F ∧
      ASDClosedGraph.CurvatureRepresents E' A'.val.val F' ∧
      let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity (G := G) E g F
      let c' : P → ℝ := ASDClosedGraph.curvatureKappaDensity E' g' F'
      (∀ q : P, c' q = c q) ∧
      ∀ ν : ASDGeometry.VolumeMeasure G',
        (Integrable c' ν ↔ Integrable c ν) ∧
        (∫ q, c' q ∂ν) = ASDConfiguration.kappa E g ν A ∧
        (∫ q, c q ∂ν) = ASDConfiguration.kappa E' g' ν A' ∧
        ∀ w : P → ℝ,
          (Integrable (fun q => w q * c' q) ν ↔
            Integrable (fun q => w q * c q) ν) ∧
          (∫ q, w q * c' q ∂ν) = (∫ q, w q * c q ∂ν) ∧
          ∀ (s : Set P) (p : ℝ≥0∞),
            (MemLp (fun q => w q * c' q) p (ν.restrict s) ↔
              MemLp (fun q => w q * c q) p (ν.restrict s)) ∧
            eLpNorm (fun q => w q * c' q) p (ν.restrict s) =
              eLpNorm (fun q => w q * c q) p (ν.restrict s)) := measured_charts_keep_the_actual_kappa_and_its_restricted_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredChartsKeepTheActualKappaAndItsRestrictedTests
