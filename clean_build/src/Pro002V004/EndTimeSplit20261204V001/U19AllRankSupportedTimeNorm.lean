import Pro002V004.EndTimeSplit20261204V001.U17AllRankCompletedTimeChart
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 3758--3869; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002AllRankCompletedTimeChart
open scoped Topology ContDiff Manifold ENNReal

open private restrictLp restrictLp_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankSupportedTimeNorm

universe u

private theorem same_actual_restriction_preserves_a_supported_L2_norm
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : Measure P) (U : Set P) (hU : MeasurableSet U) (x : Lp E 2 mu)
    (hOutside : ∀ᵐ q ∂mu, q ∉ U → x q = 0) :
    ‖restrictLp mu U x‖ = ‖x‖ := by
  classical
  have hIndicator : U.indicator (fun q => x q) =ᵐ[mu] fun q => x q := by
    filter_upwards [hOutside] with q hq
    by_cases h : q ∈ U
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h,hq h]
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (restrictLp_read U x),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hU,eLpNorm_congr_ae hIndicator]

/-- If the original native slots match in norm under the actual metric
time map, and their actual supports stay inside the corresponding open
pieces, their full original Sobolev norms agree. The proof keeps the
original metric measure and every original jet slot. -/
theorem same_actual_time_matching_supported_native_jets_have_the_same_full_native_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (f : OpenPartialHomeomorph P P),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
    ∀ (p k : ℕ) (U : Set P), IsOpen U → U ⊆ f.source →
    ∀ (x y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      (∀ j : Fin (k+1), (fun q => ‖x.val j q‖) =ᵐ[S.measure.restrict U]
        fun q => ‖y.val j (f q)‖) →
      (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ U → x.val j q = 0) →
      (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ f '' U → y.val j q = 0) →
      ‖x.val‖ = ‖y.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P f hf hMetric p k U hU hSource x y hNorm hOutsideX hOutsideY
  obtain ⟨g,hMeasure,hG⟩ :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric U hU hSource
  have hImage : IsOpen (f '' U) := f.isOpen_image_of_subset_source hU hSource
  have hSlots (j : Fin (k+1)) : ‖x.val j‖ = ‖y.val j‖ := by
    let xr := restrictLp S.measure U (x.val j)
    let yr := restrictLp S.measure (f '' U) (y.val j)
    let pulled := Lp.compMeasurePreserving g hMeasure yr
    have hPullRead : (fun q => pulled q) =ᵐ[S.measure.restrict U]
        fun q => y.val j (f q) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving yr hMeasure,
        hMeasure.quasiMeasurePreserving.ae (restrictLp_read (f '' U) (y.val j)),hG]
        with q hComp hRestrict hGq
      exact hComp.trans (hRestrict.trans (congrArg _ hGq))
    have hNormRead : (fun q => ‖xr q‖) =ᵐ[S.measure.restrict U]
        fun q => ‖pulled q‖ := by
      filter_upwards [restrictLp_read U (x.val j),hPullRead,hNorm j]
        with q hX hY hq
      rw [hX,hY]
      exact hq
    have hNormEq : ‖xr‖ = ‖pulled‖ := by
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable xr) (Lp.aestronglyMeasurable pulled) hNormRead)
    calc
      ‖x.val j‖ = ‖xr‖ :=
        (same_actual_restriction_preserves_a_supported_L2_norm S.measure U hU.measurableSet
          (x.val j) (hOutsideX j)).symm
      _ = ‖pulled‖ := hNormEq
      _ = ‖yr‖ := Lp.norm_compMeasurePreserving yr hMeasure
      _ = ‖y.val j‖ :=
        same_actual_restriction_preserves_a_supported_L2_norm S.measure (f '' U)
          hImage.measurableSet (y.val j) (hOutsideY j)
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℝ => z^2) (hSlots j))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankSupportedTimeNorm
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
