import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Restrict

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
universe u v

/-- The exact endRegion and readTime already present in the V003 telescope,
with their actual end map, retain the literal product measure and every
coefficient Lp norm. No new region or time profile is substituted. -/
theorem same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let Cyl := fun e : Bool => E e × Time
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    S.GeometryConditions →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ (cyl : ∀ e, Cyl e ≃ₜ ↥(endRegion e)),
      (∀ e (p : Cyl e), ((cyl e p).val).val =
        endMap e (p.1.val, ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
      (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
      ∀ e,
        let j : Cyl e → P := fun p => (cyl e p).val
        MeasurableEmbedding j ∧
        Measure.map j (μCyl e) = S.measure.restrict (endRegion e) ∧
        Measure.comap j S.measure = μCyl e ∧
        ∀ (N : Type v) [NormedAddCommGroup N] (r : ℝ≥0∞) (f : P → N),
          (MemLp f r (S.measure.restrict (endRegion e)) ↔
            MemLp (fun p => f (j p)) r (μCyl e)) ∧
          eLpNorm f r (S.measure.restrict (endRegion e)) =
            eLpNorm (fun p => f (j p)) r (μCyl e) := by
  intro G P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Time E Cyl μCyl endMap hGeom endRegion readTime hOpen hMembership hTimeRead
  obtain ⟨cyl, hCylinder, hTime, hMeasure, _hSlabs, _hUniform⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom endRegion readTime hOpen hMembership hTimeRead
  refine ⟨cyl, hCylinder, hTime, ?_⟩
  intro e j
  have hEmbedding : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe (hOpen e).measurableSet).comp
      (cyl e).toMeasurableEquiv.measurableEmbedding
  have hRange : Set.range j = endRegion e := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact (cyl e p).property
    · intro hq
      refine ⟨(cyl e).symm ⟨q, hq⟩, ?_⟩
      change ((cyl e) ((cyl e).symm ⟨q, hq⟩)).val = q
      rw [Homeomorph.apply_symm_apply]
  have hPullback : Measure.comap j S.measure = μCyl e := by
    apply hEmbedding.map_injective
    rw [hEmbedding.map_comap, hRange, hMeasure e]
  have hPush : Measure.map j (μCyl e) = S.measure.restrict (endRegion e) := hMeasure e
  refine ⟨hEmbedding, hPush, hPullback, ?_⟩
  intro N _ r f
  constructor
  · simpa only [hPush, Function.comp_def] using
      (hEmbedding.memLp_map_measure_iff (μ := μCyl e) (g := f) (p := r))
  · simpa only [hPush, Function.comp_def] using
      (hEmbedding.eLpNorm_map_measure (μ := μCyl e) (g := f) (p := r))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
