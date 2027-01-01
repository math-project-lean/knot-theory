import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphRestriction
import KnotHolonomy.ContractRevision20261030.ActualNormalAxisGreenPatch
import KnotHolonomy.ContractRevision20261029.ActualNormalPatchRellich

set_option maxHeartbeats 8000000

/-! Full-cover Rellich descends to the SAME original physical suspension
on the ORIGINAL maximal graph.  Finite reconstruction retains the entire
actual normal tensor.  The original metric lower/volume upper bounds and
the already proved all-sheet ambient patch selector supply the physical
compactness, including neighborhoods of the removed surface.
SOURCE ONLY until a matching kernel-on verification receipt is available. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryNormalGraphCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeCanonicalNormalTensor NativeNormalComplementChart
open NativeNormalCoverAEPullback NativeNormalCoverMetricBounds NativeNormalCoverMetricRegularity
open NativeReferenceCoverEnergy NativeNormalCoverPhysicalIntegration NativeNormalCoverUpperLp
open NativeModelScalarCoordinates NativeRellich NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev IntrinsicTensorPullbackBound
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualCanonicalCoverTensorRellich
open ActualPhysicalJetRestriction ActualNormalPatchRellich
open KnotHolonomy.ContractRevision20261030
open ActualBoundarySuspensionL2Map ActualBoundaryLocalGraphRellich ActualBoundaryGraphRestriction
open ActualNormalAxisGreenPatch

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : NormedAddCommGroup (CoverTensor 1) := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ (CoverTensor 1) := ContinuousMultilinearMap.normedSpace

theorem actualBoundaryNormalTensor_compact_map
    (s : Completion.Surface disk) (chi : ℝ → ℝ)
    (P : Set (Model 4))
    (hlocal : ∀ R : CoverTensor 1 →L[ℝ] ℝ,
      ∃ J : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
          Lp ℂ 2 (nativeCompactSubsetVolume P), IsCompactOperator J ∧
        ∀ x, (J x : P → ℂ) =ᵐ[nativeCompactSubsetVolume P] (fun z =>
          (R (nativeNormalTensorPullback S s
            (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
            z.val) : ℂ))) :
    ∃ L : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
        Lp (CoverTensor 1) 2 (nativeCompactSubsetVolume P), IsCompactOperator L ∧
      ∀ x, (L x : P → CoverTensor 1) =ᵐ[nativeCompactSubsetVolume P] (fun z =>
        nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
          z.val) := by
  classical
  obtain ⟨A,hA⟩ := actualCoverTensor_finite_reconstruction 1
  choose L hLc hLa using (fun i : CoverTensorIndex 1 =>
    hlocal (nativeModelScalarTensorProjection ASDDomains.coefficientBasis i.1 i.2))
  let R (i : CoverTensorIndex 1) : ℂ →L[ℝ] CoverTensor 1 :=
    Complex.reCLM.smulRight (A (Pi.single i 1))
  let M (i : CoverTensorIndex 1) : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
      Lp (CoverTensor 1) 2 (nativeCompactSubsetVolume P) :=
    (R i).compLpL 2 (nativeCompactSubsetVolume P) ∘L L i
  have hMc (i : CoverTensorIndex 1) : IsCompactOperator (M i) :=
    (hLc i).clm_comp ((R i).compLpL 2 (nativeCompactSubsetVolume P))
  refine ⟨∑ i, M i,?_,?_⟩
  · exact (compactOperator (RingHom.id ℝ) (ActualBoundaryMaximalGraph S hS circle0 side)
      (Lp (CoverTensor 1) 2 (nativeCompactSubsetVolume P))).sum_mem (fun i _ => hMc i)
  · intro x
    let F := nativeNormalTensorPullback S s
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
    have hM (i : CoverTensorIndex 1) :
        (M i x : P → CoverTensor 1) =ᵐ[nativeCompactSubsetVolume P]
          (fun z => actualCoverTensorCoordinates 1 (F z.val) i • A (Pi.single i 1)) := by
      filter_upwards [(R i).coeFn_compLpL (L i x),hLa i x] with z hz hzi
      change ((R i).compLpL 2 (nativeCompactSubsetVolume P) (L i x) : P → CoverTensor 1) z = _
      rw [hz,hzi]
      change Complex.re ((nativeModelScalarTensorProjection ASDDomains.coefficientBasis
        i.1 i.2 (F z.val) : ℝ) : ℂ) • A (Pi.single i 1) = _
      rw [Complex.ofReal_re]
      rfl
    have hall := (ae_all_iff).mpr hM
    have hsum := Lp.coeFn_finsetSum Finset.univ (fun i : CoverTensorIndex 1 => M i x)
    filter_upwards [hall,hsum] with z hz hsumz
    change ((∑ i : CoverTensorIndex 1, M i) x : P → CoverTensor 1) z = _
    rw [sum_apply,hsumz]
    simp only [Finset.sum_apply]
    simp_rw [hz]
    exact hA (F z.val)

include hS in
theorem actualBoundaryNormalTensor_reverse_norm_bound
    (s : Completion.Surface disk) (P : Set (Model 4)) (hP : IsCompact P) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
        (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ P →
        ‖actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi
          (coverPoint nu (S.atlas.charts s).chart z)‖ ≤
        B * ‖nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
          z.val‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨c,hc,hmetric⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  let B : ℝ := ((4 : ℝ)^1+1) * (1+c⁻¹)^1
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro u chi z hz
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let f := nativeNormalTensorPullback S s T
  have hp := actualTensor_norm_bound_of_pullback AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis T (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    ((S.atlas.charts s).fiberIsometry z) (f z.val)
    (nativeNormalTensorPullback_offAxis S s T z) c hc (by
      intro b
      exact (hmetric z.val hz b).trans_eq (actualAtlasCover_metric S hS s z b b).symm)
    ‖f z.val‖ le_rfl
  simpa only [actualBoundarySuspensionL2Coefficient,T,f,B,mul_assoc,mul_left_comm,mul_comm] using hp

include hS in
theorem actualBoundaryNormalPatch_eLpNorm_bound
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val).source)
    (hpre : normalUniformizingCoordinates nu ⁻¹' W ⊆ P) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val '' W)) ≤
      C * eLpNorm (nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi))
        2 (volume.restrict P) := by
  obtain ⟨B,hB,hpoint⟩ := actualBoundaryNormalTensor_reverse_norm_bound S hS circle0 side anchor s P hP
  obtain ⟨rho,hrho,hupper⟩ := actualNormalCover_physical_eLpNorm_le_fullCover
    (W := ActualBoundaryCoefficient) (V := CoverTensor 1)
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1 S.measure hS.volume anchor.val s Q hQ
  rw [←hS.atlasReduction.1 s] at hupper
  let R : ℝ≥0∞ := ENNReal.ofReal rho ^ (1/(2 : ℝ≥0∞).toReal)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr hrho).ne' ENNReal.ofReal_ne_top
  refine ⟨R * ‖B‖ₑ,ENNReal.mul_ne_top hR enorm_ne_top,?_⟩
  intro u
  let f := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hfm : MemLp (P.indicator f) 2 (volume : Measure (Model 4)) :=
    (memLp_indicator_iff_restrict hP.measurableSet).mpr
      (actualSignedBoundarySuspension_normal_compact_memLp S hS s (if side then 1 else -1)
        hsign circle0 side anchor u chi hchi hcchi P hP hPU)
  have hu := hupper W hW hWQ hWsource 2 (by norm_num) (by norm_num)
    (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi)
    (actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hcchi).aestronglyMeasurable.restrict
    (B • P.indicator f) (hfm.const_smul B).aestronglyMeasurable (by
      intro z hz
      have hzsource : z ∈ normalUniformizingCoordinates nu ⁻¹'
          (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val).source := hWsource hz
      rw [actualNormalCover_source_preimage] at hzsource
      let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzsource⟩
      rw [Pi.smul_apply,Set.indicator_of_mem (hpre hz),norm_smul,Real.norm_of_nonneg hB]
      change ‖actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi
        (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val
          (normalUniformizingCoordinates nu zz.val))‖ ≤ B * ‖f zz.val‖
      rw [actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart anchor.val zz]
      exact hpoint u chi zz (hpre hz))
  rw [eLpNorm_const_smul,eLpNorm_indicator_eq_eLpNorm_restrict hP.measurableSet] at hu
  simpa only [R,mul_assoc] using hu

theorem actualBoundaryGraph_normalPatch_isCompact
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ))
    (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val).source)
    (hpre : normalUniformizingCoordinates nu ⁻¹' W ⊆ P)
    (hlocal : ∀ R : CoverTensor 1 →L[ℝ] ℝ,
      ∃ J : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
          Lp ℂ 2 (nativeCompactSubsetVolume P), IsCompactOperator J ∧
        ∀ x, (J x : P → ℂ) =ᵐ[nativeCompactSubsetVolume P] (fun z =>
          (R (nativeNormalTensorPullback S s
            (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
            z.val) : ℂ))) :
    IsCompactOperator (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor
      chi hchi hcchi hschi
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart anchor.val '' W)) := by
  obtain ⟨L,hLc,hLa⟩ := actualBoundaryNormalTensor_compact_map S hS circle0 side anchor s chi P hlocal
  obtain ⟨C,hC,hbound⟩ := actualBoundaryNormalPatch_eLpNorm_bound S hS circle0 side anchor
    chi hchi hcchi s P hP hPU Q hQ W hW hWQ hWsource hpre
  apply isCompactOperator_of_norm_le_compact L _ hLc C.toReal ENNReal.toReal_nonneg
  intro x
  let f := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hfm : MemLp f 2 (volume.restrict P) :=
    actualSignedBoundarySuspension_normal_compact_memLp S hS s (if side then 1 else -1)
      hsign circle0 side anchor x.val.1 chi hchi hcchi P hP hPU
  have hLn : ‖L x‖ = (eLpNorm f 2 (volume.restrict P)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hLa x)]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2)
      hfm.aestronglyMeasurable (nativeSubsetVolumePreserving P hP.measurableSet))
  rw [actualBoundaryGraphSuspensionRestrict_norm,hLn]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hfm.ne) (hbound x.val.1)
  simpa only [ENNReal.toReal_mul] using hr

/-- A genuine ambient neighborhood at the original axis.  The full
inverse image, on every sheet, lies in a compact subset of the actual
H1 neighborhood.  Geometry is chosen before fields or time cutoffs. -/
theorem exists_actualBoundaryGraph_compact_normal_neighborhood
    (s : Completion.Surface disk) :
    ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧
      ∀ (chi chiTime : ℝ → ℝ) (hdchi : ∀ t, HasDerivAt chi (chiTime t) t)
        (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
        (hschi : tsupport chi ⊆ Ioi (1 : ℝ)),
        IsCompactOperator (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi
          (continuous_iff_continuousAt.mpr (fun t => (hdchi t).continuousAt)) hcchi hschi
          (Subtype.val ⁻¹' V)) := by
  let C := (S.atlas.charts s).chart
  let p := Completion.surfaceMap disk s
  have hpC : p ∈ C.chart.target := by
    dsimp only [C,p]
    rw [hS.atlasReduction.1 s]
    exact hS.metric.2.1.1 s
  let z0 := C.chart.symm p
  have hzC : z0 ∈ C.chart.source := C.chart.map_target hpC
  have hcz : C.chart z0 = p := C.chart.right_inv hpC
  have haxis : normalProjection z0 = 0 := by
    apply (normalProjection_eq_zero_iff z0).mpr
    apply (C.surface_iff z0 hzC).mp
    rw [hcz]
    exact ⟨s,rfl⟩
  have hfix := normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis
  have hzU : z0 ∈ uniformizingSource S.completion nu C := by
    change normalUniformizingCoordinates nu z0 ∈ C.chart.source
    rwa [hfix]
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := exists_actualBoundaryNormalGraph_localRellich
    S hS circle0 side anchor s z0 (uniformizingSource S.completion nu C)
    (uniformizingSource_isOpen S.completion nu C) Subset.rfl hzU
  obtain ⟨P,hP,hzP,hPQ⟩ := exists_compact_subset hQ hzQ
  obtain ⟨A,hA,hzA,hAC,hAP⟩ := exists_actualNormalAxisAmbientPatch
    S.completion nu C z0 hzU haxis (interior P) isOpen_interior hzP
  have hpA : p ∈ A := by
    change C.chart (normalUniformizingCoordinates nu z0) ∈ A at hzA
    simpa only [hfix,hcz] using hzA
  let O := C.chart.source ∩ C.chart ⁻¹' A
  have hO : IsOpen O := C.chart.isOpen_inter_preimage hA
  have hzO : z0 ∈ O := ⟨hzC,by change C.chart z0 ∈ A; rwa [hcz]⟩
  obtain ⟨B,hB,hzB,hBO⟩ := exists_compact_subset hO hzO
  have hBsource : B ⊆ C.chart.source := hBO.trans inter_subset_left
  let e := actualNormalComplementChart S.completion C anchor.val
  let V := C.chart '' interior B
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans hBsource)
  have hpV : p ∈ V := ⟨z0,hzB,hcz⟩
  have hVe : (Subtype.val : Complement S.completion → Completion.Ambient disk) ⁻¹' V =
      e '' (interior B ∩ e.source) := by
    ext q
    constructor
    · rintro ⟨w,hw,he⟩
      have hws : w ∈ e.source := by
        rw [actualNormalComplementChart_source]
        refine ⟨hBsource (interior_subset hw),?_⟩
        change C.chart w ∉ range (Completion.surfaceMap disk)
        rw [he]
        exact q.property
      refine ⟨w,⟨hw,hws⟩,?_⟩
      apply Subtype.ext
      exact (actualNormalComplementChart_val S.completion C anchor.val w hws).trans he
    · rintro ⟨w,⟨hw,hws⟩,rfl⟩
      exact ⟨w,hw,(actualNormalComplementChart_val S.completion C anchor.val w hws).symm⟩
  have hpre : normalUniformizingCoordinates nu ⁻¹' (interior B ∩ e.source) ⊆ P := by
    intro z hz
    have hzsource : z ∈ normalUniformizingCoordinates nu ⁻¹' e.source := hz.2
    rw [actualNormalCover_source_preimage] at hzsource
    apply interior_subset
    apply hAP z hzsource.1
    exact (hBO (interior_subset hz.1)).2
  refine ⟨V,hV,hpV,?_⟩
  intro chi chiTime hdchi hchiTime hcchi hschi
  rw [hVe]
  apply actualBoundaryGraph_normalPatch_isCompact S hS circle0 side anchor chi _ hcchi hschi
    s P hP (hPQ.trans hQU) B hB (interior B ∩ e.source)
    (isOpen_interior.inter e.open_source).measurableSet
    (fun _ hz => interior_subset hz.1) inter_subset_right hpre
  intro R
  exact hgain chi chiTime hdchi hchiTime hcchi hschi R P hP hPQ

#print axioms actualBoundaryNormalTensor_compact_map
#print axioms actualBoundaryNormalTensor_reverse_norm_bound
#print axioms exists_actualBoundaryGraph_compact_normal_neighborhood
end KnotHolonomy.ContractRevision20261030.ActualBoundaryNormalGraphCompact
end
