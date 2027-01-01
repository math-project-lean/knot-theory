import P053N12RawDensityTimeScalar
import P053N12RawDensityCutoffSupport
import KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
import KnotHolonomy.ContractRevision20261021.AmbientScalarCompactBounds
import KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail

/-! The fixed actual time cutoffs are smooth on the whole original native
atlas. The normal-axis step uses the original weak parallel time equation,
not smoothness of the ramified projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261021.AmbientScalarCompactBounds
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

private theorem nativeOpen_has_offaxis (U : Set (Model 4))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ASDGeometry.normalProjection z ≠ 0 := by
  by_contra! hn
  have hnull : volume U = 0 := measure_mono_null
    (fun z hz => by simpa using hn z hz)
    (ae_iff.mp actualNormalProjection_ne_zero_ae)
  exact (hU.measure_pos volume hne).ne' hnull

private theorem physicalTail_mem_physicalEndOpen (side : Bool)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    q ∈ physicalEndOpen S.completion side := by
  obtain ⟨p,hp,rfl⟩ := hq
  change (nativeProductEndPoint S.completion side p).val ∈ actualEndOpen S.completion side
  exact ⟨⟨p.1.val,p.2⟩,rfl⟩

/-- Literal time is full-native smooth at every point of either true
product tail, including every normal-axis point. -/
theorem actualNativeAttachedTime_contDiffAt_of_gt_one
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (ht : 1 < actualNativeAttachedTime S s z) :
    ContDiffAt ℝ ∞ (actualNativeAttachedTime S s) z := by
  let proj := ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart
  let dom := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hdom : IsOpen dom :=
    (S.atlas.charts s).chart.chart.open_source.preimage
      (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  have hproj : ContinuousOn proj dom :=
    (S.atlas.charts s).chart.chart.continuousOn.comp
      (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn (fun w hw => hw)
  obtain ⟨side,p,hp,hpmap⟩ : ∃ side p, 1 < p.2.val ∧ ASDGeometry.openEndMap side p = proj z := by
    rcases nativeCompletion_middle_or_exact_tail d (proj z) with h | h
    · exact False.elim (not_le_of_gt ht h)
    · exact h
  have hzt : proj z ∈ actualAmbientEndTail S.completion side := ⟨p,hp,hpmap⟩
  have hN : dom ∩ proj ⁻¹' actualAmbientEndTail S.completion side ∈ 𝓝 z :=
    inter_mem (hdom.mem_nhds hz)
      ((hproj.continuousAt (hdom.mem_nhds hz)).preimage_mem_nhds
        ((actualAmbientEndTail_isOpen S.completion side).mem_nhds hzt))
  obtain ⟨U,hUsub,hU,hzU⟩ := mem_nhds_iff.mp hN
  have hUc : U ⊆ dom := fun w hw => (hUsub hw).1
  have hUtail : ∀ w : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
      w.val ∈ U → ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w ∈ actualPhysicalTailSet S side := by
    intro w hw
    apply (mem_actualAmbientEndTail_iff S side _).mp
    exact (hUsub hw).2
  obtain ⟨w,hw,hn⟩ := nativeOpen_has_offaxis U hU ⟨z,hzU⟩
  let wo : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart :=
    ⟨w,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart w (hUc hw) hn⟩
  let anchor : ↥(physicalEndOpen S.completion side) :=
    ⟨ASDAdjoint.coverPoint nu (S.atlas.charts s).chart wo,
      physicalTail_mem_physicalEndOpen S side _ (hUtail wo hw)⟩
  exact (actualNativeAttachedTime_full_smooth S hS s 1 side anchor U hU hUc hUtail z hzU).contDiffAt
    (hU.mem_nhds hzU)

/-- The fixed family uses one literal profile and one cutoff formula on
the complete original native atlas; no finite derivative template is assumed. -/
theorem originalTimeCutoff_full_smooth (hS : S.GeometryConditions)
    (R : ℝ) (hR : 2 ≤ R) :
    AmbientOrbifoldSmooth S.bundle S.atlas (originalTimeCutoff S R) := by
  refine ⟨originalTimeCutoff_smooth S R,?_⟩
  intro s z hz
  let proj := ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart
  let dom := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hdom : IsOpen dom :=
    (S.atlas.charts s).chart.chart.open_source.preimage
      (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  have htcont : ContinuousAt (actualNativeAttachedTime S s) z :=
    (actualNativeAttachedTime_continuous S s).continuousAt (hdom.mem_nhds hz)
  by_cases ht : actualNativeAttachedTime S s z < R
  · have heq : (fun w => originalTimeCutoff S R (proj w)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      filter_upwards [htcont.eventually (gt_mem_nhds ht)] with w hw
      exact originalTimeCutoff_one_of_time_le S R (proj w) (le_of_lt hw)
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · have hgt : 1 < actualNativeAttachedTime S s z := by linarith
    have hs := actualNativeAttachedTime_contDiffAt_of_gt_one S hS s z hz hgt
    have heq : (fun w => originalTimeCutoff S R (proj w)) =ᶠ[𝓝 z]
        (fun w => 1 - Real.smoothTransition (actualNativeAttachedTime S s w - R)) := by
      filter_upwards [htcont.eventually (lt_mem_nhds hgt)] with w hw
      simp only [originalTimeCutoff, originalTimeProfile_eq_time S (proj w) hw]
      rfl
    have hs' : ContDiffAt ℝ ∞
        (fun w => 1 - Real.smoothTransition (actualNativeAttachedTime S s w - R)) z :=
      contDiffAt_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z
        (hs.sub contDiffAt_const))
    exact (hs'.congr_of_eventuallyEq heq).contDiffWithinAt

theorem originalTimeCutoffScalar_full_smooth (hS : S.GeometryConditions)
    (R : ℝ) (hR : 2 ≤ R) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar S.bundle S.atlas
      (originalTimeCutoffScalar S R) :=
  AmbientOrbifoldSmooth.to_original S.bundle S.atlas
    (originalTimeCutoff_full_smooth S hS R hR)

/-- Each finite jet of the fixed baseline cutoff is bounded on every
actual compact ambient set, with the singular axes included by full-native
smoothness. This is the original scalar norm and original metric. -/
theorem originalTimeCutoffScalar_baseline_jet_bound (hS : S.GeometryConditions)
    (j : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
      actualAttachedTime d q.val ≤ 3 →
      KnotHolonomy.ContractRevision20261021.ScalarNativeJets.scalarJetNorm S.metricData.metric
        (originalTimeCutoffScalar S 2) (originalTimeCutoffScalar_smooth S 2) j q ≤ B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualOrbifoldScalar_ambientCompact_allOrders_bound S hS (originalTimeCutoffScalar S 2)
    (originalTimeCutoffScalar_full_smooth S hS 2 (by norm_num))
    {p | actualAttachedTime d p ≤ 3} (nativeAttachedTime_sublevel_isCompact d 3)
    (originalTimeCutoffScalar_smooth S 2) j

#print axioms actualNativeAttachedTime_contDiffAt_of_gt_one
#print axioms originalTimeCutoff_full_smooth
#print axioms originalTimeCutoffScalar_full_smooth
#print axioms originalTimeCutoffScalar_baseline_jet_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
