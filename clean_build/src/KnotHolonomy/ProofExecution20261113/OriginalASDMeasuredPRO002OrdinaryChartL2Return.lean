import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryChartL2Return
universe u v

/-- Zero extension from the actual restricted measure is an isometry and
retains the literal indicator value. This is an L2 statement, independent
of any assertion about weak derivatives. -/
theorem same_restricted_L2_vector_has_its_literal_bounded_zero_extension
    {P F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Set P) (hV : MeasurableSet V) :
    ∃ E : Lp F 2 (mu.restrict V) →L[ℝ] Lp F 2 mu,
      (∀ u, (fun q => E u q) =ᵐ[mu] V.indicator (fun q => u q)) ∧
      ∀ u, ‖E u‖ = ‖u‖ := by
  classical
  let extend (u : Lp F 2 (mu.restrict V)) : Lp F 2 mu :=
    ((memLp_indicator_iff_restrict hV).mpr (Lp.memLp u)).toLp (V.indicator (fun q => u q))
  have hRead (u : Lp F 2 (mu.restrict V)) :
      (fun q => extend u q) =ᵐ[mu] V.indicator (fun q => u q) :=
    ((memLp_indicator_iff_restrict hV).mpr (Lp.memLp u)).coeFn_toLp
  have hNorm (u : Lp F 2 (mu.restrict V)) : ‖extend u‖ = ‖u‖ := by
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hRead u),
      eLpNorm_indicator_eq_eLpNorm_restrict hV]
  have hAdd (u w : Lp F 2 (mu.restrict V)) : extend (u+w) = extend u + extend w := by
    apply Lp.ext
    filter_upwards [hRead (u+w),hRead u,hRead w,Lp.coeFn_add (extend u) (extend w),
      (ae_restrict_iff' hV).mp (Lp.coeFn_add u w)] with q huw hu hw hsum hlocal
    rw [huw,hsum]
    change V.indicator (fun q => (u+w) q) q = extend u q+extend w q
    rw [hu,hw]
    by_cases hq : q ∈ V
    · simp only [Set.indicator_of_mem hq]
      exact hlocal hq
    · simp only [Set.indicator_of_notMem hq,add_zero]
  have hSmul (a : ℝ) (u : Lp F 2 (mu.restrict V)) : extend (a • u) = a • extend u := by
    apply Lp.ext
    filter_upwards [hRead (a • u),hRead u,Lp.coeFn_smul a (extend u),
      (ae_restrict_iff' hV).mp (Lp.coeFn_smul a u)] with q hau hu hsmul hlocal
    rw [hau,hsmul]
    change V.indicator (fun q => (a • u) q) q = a • extend u q
    rw [hu]
    by_cases hq : q ∈ V
    · simp only [Set.indicator_of_mem hq]
      exact hlocal hq
    · simp only [Set.indicator_of_notMem hq,smul_zero]
  let E : Lp F 2 (mu.restrict V) →ₗ[ℝ] Lp F 2 mu :=
    { toFun := extend
      map_add' := hAdd
      map_smul' := hSmul }
  let result := E.mkContinuous 1 (fun u => by
    change ‖extend u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact (hNorm u).le)
  exact ⟨result,hRead,hNorm⟩

/-- The same compact original ordinary chart returns its flat L2 rows to
the original native measure, with zero extension outside that exact chart
window. The bound follows from the original metric-volume density. -/
theorem same_compact_original_ordinary_chart_has_its_literal_bounded_L2_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ (extChartAt (𝓡 4) anchor).target →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∃ R : Lp F 2 flat →L[ℝ] Lp F 2 S.measure,
        ∀ u, (fun q => R u q) =ᵐ[S.measure] V.indicator (fun q => u (e q)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro anchor Q hQ hQt e V flat F _ _
  obtain ⟨hV,eLocal,hLocalEq,hLocal,hNonsing⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ hQt
  let weighted := Measure.map eLocal (S.measure.restrict V)
  have hMap : weighted = PhysicalChartL2Comparison.chartWeighted
      S.completion S.metricData.metric anchor Q := by
    rw [show weighted = Measure.map eLocal (S.measure.restrict V) from rfl,
      Measure.map_congr hLocalEq]
    exact PhysicalChartL2Comparison.metricVolume_map_restrict_compact
      S.metricData.metric anchor S.measure hGeom.volume Q hQ hQt
  obtain ⟨lo,hi,_hlo,_hhi,_hDensity,_hLower,hUpper⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds S.metricData.metric anchor Q hQ hQt
  have hBound : weighted ≤ ENNReal.ofReal hi • flat := by
    rw [hMap]
    exact hUpper
  let changeMeasure : Lp F 2 flat →L[ℝ] Lp F 2 weighted :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hBound
  have hMP : MeasurePreserving eLocal (S.measure.restrict V) weighted := ⟨hLocal,rfl⟩
  let pull : Lp F 2 weighted →ₗᵢ[ℝ] Lp F 2 (S.measure.restrict V) :=
    Lp.compMeasurePreservingₗᵢ ℝ eLocal hMP
  obtain ⟨extend,hExtend,_hExtendNorm⟩ :=
    same_restricted_L2_vector_has_its_literal_bounded_zero_extension (F := F)
      S.measure V hV.measurableSet
  let R := extend.comp (pull.toContinuousLinearMap.comp changeMeasure)
  refine ⟨R,?_⟩
  intro u
  have hChanged : (fun z => changeMeasure u z) =ᵐ[weighted] fun z => u z :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hBound u
  have hPulled : (fun q => pull (changeMeasure u) q) =ᵐ[S.measure.restrict V]
      fun q => u (e q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (changeMeasure u) hMP,
      hMP.quasiMeasurePreserving.ae_eq_comp hChanged,hLocalEq] with q hp hc he
    change pull (changeMeasure u) q = changeMeasure u (eLocal q) at hp
    change changeMeasure u (eLocal q) = u (eLocal q) at hc
    rw [hp,hc,he]
  filter_upwards [hExtend (pull (changeMeasure u)),
    (ae_restrict_iff' hV.measurableSet).mp hPulled] with q he hp
  change extend (pull (changeMeasure u)) q = _
  rw [he]
  by_cases hq : q ∈ V
  · simp only [Set.indicator_of_mem hq]
    exact hp hq
  · simp only [Set.indicator_of_notMem hq]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryChartL2Return
end
