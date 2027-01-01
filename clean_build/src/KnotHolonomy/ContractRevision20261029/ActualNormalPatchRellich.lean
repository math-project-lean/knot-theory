import KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
import KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverUpperLp
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPatchCutoff
import KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor

/-! Actual Rellich on a physical normal patch, including neighborhoods of
the removed surface. Reverse metric/volume estimates descend the proved
full-cover compact map to the SAME original E21 jet restriction. All
patches, bounds and compactness are conclusions of the original geometry. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPatchRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCanonicalNormalTensor NativeNormalComplementChart NativeNormalCoverAEPullback
open NativeNormalCoverMetricBounds NativeNormalCoverMetricRegularity
open NativeReferenceCoverEnergy NativeNormalCoverPhysicalIntegration
open NativeNormalCoverUpperLp NativeNormalCoverPatchCutoff NativeOriginalComplementAnchor
open NativeRellich
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance coverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (CoverTensor p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (CoverTensor p) :=
  ContinuousMultilinearMap.normedSpace

include hS

theorem actualCanonicalCoverTensor_reverse_norm_bound
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P)
    (degree k : ℕ) (j : Fin (k+1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ActualSobolev S degree k,
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → ‖v.val j (coverPoint nu (S.atlas.charts s).chart z)‖ ≤
        B * ‖canonicalCoverTensor S hS s degree k v j z.val‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨c,hc,hmetric⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  let p := tensorRank degree j.val
  let B : ℝ := ((4 : ℝ)^p+1) * (1+c⁻¹)^p
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro v z hz
  let T := actualCanonicalTensor S hS degree k j v
  let f := canonicalCoverTensor S hS s degree k v j
  have hp := actualTensor_norm_bound_of_pullback AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis T
    (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    ((S.atlas.charts s).fiberIsometry z) (f z.val)
    (nativeNormalTensorPullback_offAxis S s T z) c hc (by
      intro b
      exact (hmetric z.val hz b).trans_eq (actualAtlasCover_metric S hS s z b b).symm)
    ‖f z.val‖ le_rfl
  rw [actualCanonicalTensor_weighted S hS degree k j v] at hp
  convert hp using 1
  dsimp [B]
  ring

theorem actualCanonicalNormalPatch_eLpNorm_bound
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ) (j : Fin (k+1))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source)
    (hpre : ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W ⊆ P) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : ActualSobolev S degree k,
      eLpNorm (v.val j) 2
          (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ '' W)) ≤
        C * eLpNorm (canonicalCoverTensor S hS s degree k v j) 2 (volume.restrict P) := by
  obtain ⟨B,hB,hpoint⟩ := actualCanonicalCoverTensor_reverse_norm_bound S hS s P hP degree k j
  obtain ⟨rho,hrho,hupper⟩ := actualNormalCover_physical_eLpNorm_le_fullCover
    (W := ActualJetValue degree k j) (V := CoverTensor (tensorRank degree j.val))
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1 S.measure hS.volume q₀ s Q hQ
  rw [←hS.atlasReduction.1 s] at hupper
  let R : ℝ≥0∞ := ENNReal.ofReal rho ^ (1/(2 : ℝ≥0∞).toReal)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr hrho).ne' ENNReal.ofReal_ne_top
  refine ⟨R * ‖B‖ₑ,ENNReal.mul_ne_top hR enorm_ne_top,?_⟩
  intro v
  let f := canonicalCoverTensor S hS s degree k v j
  have hfm : MemLp (P.indicator f) 2 (volume : Measure (Model 4)) :=
    (memLp_indicator_iff_restrict hP.measurableSet).mpr
      (canonicalCoverTensor_memLp S hS q₀ s P hP hPU degree k v j)
  have hu := hupper W hW hWQ hWsource 2 (by norm_num) (by norm_num)
    (v.val j) (Lp.memLp (v.val j)).aestronglyMeasurable.restrict
    (B • P.indicator f) (hfm.const_smul B).aestronglyMeasurable (by
      intro z hz
      have hzsource : z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
          (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source := hWsource hz
      rw [actualNormalCover_source_preimage] at hzsource
      let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzsource⟩
      rw [Pi.smul_apply,Set.indicator_of_mem (hpre hz),norm_smul,Real.norm_of_nonneg hB]
      change ‖v.val j (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
        (ASDGeometry.normalUniformizingCoordinates nu zz.val))‖ ≤ B * ‖f zz.val‖
      rw [actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ zz]
      exact hpoint v zz (hpre hz))
  rw [eLpNorm_const_smul,eLpNorm_indicator_eq_eLpNorm_restrict hP.measurableSet] at hu
  simpa only [R,mul_assoc] using hu

theorem actualPhysicalJet_normalPatch_isCompact
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source)
    (hpre : ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W ⊆ P) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ '' W)) := by
  obtain ⟨L,hLc,hLa⟩ := actualCanonicalCoverTensor_compact_map S hS q₀ s degree k j hj P hP hPU
  obtain ⟨C,hC,hbound⟩ := actualCanonicalNormalPatch_eLpNorm_bound S hS q₀ s degree k j
    P hP hPU Q hQ W hW hWQ hWsource hpre
  apply isCompactOperator_of_norm_le_compact L _ hLc C.toReal ENNReal.toReal_nonneg
  intro v
  have hLnorm : ‖L v‖ =
      (eLpNorm (canonicalCoverTensor S hS s degree k v j) 2 (volume.restrict P)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hLa v)]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2)
      (canonicalCoverTensor_memLp S hS q₀ s P hP hPU degree k v j).aestronglyMeasurable
      (nativeSubsetVolumePreserving P hP.measurableSet))
  rw [actualPhysicalJetRestrict_norm,hLnorm]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
    (canonicalCoverTensor_memLp S hS q₀ s P hP hPU degree k v j).ne) (hbound v)
  simpa only [ENNReal.toReal_mul] using hr

/-- The physical patch itself is constructed around every original
surface point; its compact restriction is a conclusion, including the
axis in its ambient closure. -/
theorem actualPhysicalJet_exists_compact_normal_neighborhood
    (s : Completion.Surface d) (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k) :
    ∃ V : Set (Completion.Ambient d), IsOpen V ∧ Completion.surfaceMap d s ∈ V ∧
      IsCompactOperator (actualPhysicalJetRestrict S degree k j (Subtype.val ⁻¹' V)) := by
  let q₀ := nativeOriginalComplementAnchor S.completion
  have hpchart : Completion.surfaceMap d s ∈ (S.atlas.charts s).chart.chart.target := by
    rw [hS.atlasReduction.1 s]
    exact hS.metric.2.1.1 s
  obtain ⟨Q,hQ,hQsource,psi,hpsi,hcompact,hsub,houter,V,hV,hpV,hVe,hpsiOne⟩ :=
    actualNormalCover_ambient_patch_cutoff S.completion nu (S.atlas.charts s).chart q₀
      (Completion.surfaceMap d s) hpchart univ isOpen_univ (mem_univ _)
  refine ⟨V,hV,hpV,?_⟩
  rw [hVe]
  apply actualPhysicalJet_normalPatch_isCompact S hS q₀ s degree k j hj
    (tsupport psi) hcompact hsub Q hQ
    (interior Q ∩ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source)
    (isOpen_interior.inter (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).open_source).measurableSet
    (fun _ hz => interior_subset hz.1) inter_subset_right
  intro z hz
  apply subset_tsupport psi
  change psi z ≠ 0
  rw [hpsiOne z hz]
  exact one_ne_zero

#print axioms actualCanonicalCoverTensor_reverse_norm_bound
#print axioms actualPhysicalJet_normalPatch_isCompact
#print axioms actualPhysicalJet_exists_compact_normal_neighborhood

end KnotHolonomy.ContractRevision20261029.ActualNormalPatchRellich
end
