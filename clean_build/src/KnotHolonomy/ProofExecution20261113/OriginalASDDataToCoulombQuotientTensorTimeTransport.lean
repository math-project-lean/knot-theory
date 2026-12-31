import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry


noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalActualPositiveTimePartialDiffeomorphism

set_option maxHeartbeats 400000 in
theorem original_positive_time_shift_isOpenEmbedding (a : ℝ) (ha : 0 ≤ a) :
    Topology.IsOpenEmbedding (originalPositiveTimeShift a ha) := by
  have hi : Topology.IsOpenEmbedding (Subtype.val : Completion.PositiveTime → ℝ) :=
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal
  have hplus : Topology.IsOpenEmbedding
      ((Subtype.val : Completion.PositiveTime → ℝ) ∘ originalPositiveTimeShift a ha) :=
    (Homeomorph.addRight a).isOpenEmbedding.comp hi
  exact (Topology.IsOpenEmbedding.of_comp_iff (originalPositiveTimeShift a ha) hi).mp hplus

theorem original_positive_time_shift_range (a : ℝ) (ha : 0 ≤ a) :
    Set.range (originalPositiveTimeShift a ha) = {t : Completion.PositiveTime | a < t.val} := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    change a < s.val+a
    have hs : 0 < s.val := s.property
    linarith
  · intro ht
    let s : Completion.PositiveTime := ⟨t.val-a,by
      change 0 < t.val-a
      exact sub_pos.mpr ht⟩
    refine ⟨s,Subtype.ext ?_⟩
    change (t.val-a)+a = t.val
    ring

set_option maxHeartbeats 1000000 in
/-- The actual positive-time translation is a smooth partial diffeomorphism
onto its literal translated positive ray. Its inverse is the actual t-a. -/
theorem original_positive_time_shift_has_actual_smooth_partial_inverse (a : ℝ) (ha : 0 ≤ a) :
    ∃ e : OpenPartialHomeomorph Completion.PositiveTime Completion.PositiveTime,
      (∀ t, e t = originalPositiveTimeShift a ha t) ∧ e.source = Set.univ ∧
      e.target = {t : Completion.PositiveTime | a < t.val} ∧
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ e.symm e.target := by
  letI : Nonempty Completion.PositiveTime := ⟨⟨1,by change 0 < (1 : ℝ); norm_num⟩⟩
  let hEmb := original_positive_time_shift_isOpenEmbedding a ha
  let e := hEmb.toOpenPartialHomeomorph (originalPositiveTimeShift a ha)
  have htarget : e.target = {t : Completion.PositiveTime | a < t.val} := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact original_positive_time_shift_range a ha
  refine ⟨e,fun _ => rfl,rfl,htarget,?_,?_⟩
  · exact (original_positive_time_shift_smooth a ha).contMDiffOn
  · intro t ht
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen e.symm t).mp
    have hsub : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
        (fun u : Completion.PositiveTime => u.val-a) t :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).sub contMDiff_const).contMDiffAt
    apply hsub.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with s hs
    have h := congrArg (fun u : Completion.PositiveTime => u.val) (e.right_inv hs)
    change (e.symm s).val+a = s.val at h
    change (e.symm s).val = s.val-a
    linarith

#print axioms original_positive_time_shift_has_actual_smooth_partial_inverse
run_cmd Lean.logInfo "AGY30:ACTUAL_POSITIVE_TIME_TRANSLATION_HAS_LITERAL_SMOOTH_PARTIAL_INVERSE_T_MINUS_A_WITH_EXACT_TRANSLATED_RAY_NO_UNIMPLEMENTED_MANIFOLD_IFT_ASSUMPTION_NOT_NATIVE_FULL_END_DIIFFEOMORPHISM_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualPositiveTimePartialDiffeomorphism

section OriginalActualNativeEndPartialDiffeomorphism

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2200000 in
/-- The original end region has actual smooth cylinder coordinates in both
directions, retaining precisely the original off-surface values and time. -/
theorem original_actual_end_region_has_smooth_partial_coordinates
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)),
      ∃ e : OpenPartialHomeomorph (ASDGeometry.Complement G) (UnitS3 × Completion.PositiveTime),
        e.source = region ∧
        e.target = {z | 1 < z.2.val ∧
          ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)} ∧
        (∀ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          e (ASDGeometry.endPoint G side z hz) = z) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          e.symm z = ASDGeometry.endPoint G side z hz) ∧
        ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ e e.source ∧
        ContMDiffOn Completion.ambientEndModel (𝓡 4) ∞ e.symm e.target := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p0 hp0
  obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates G side p0
  let q0 := ASDGeometry.endPoint G side p0 hp0
  let ι : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G := fun z =>
    if hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)
      then ASDGeometry.endPoint G side z hz else q0
  let target : Set (UnitS3 × Completion.PositiveTime) :=
    {z | 1 < z.2.val ∧ ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)}
  have hτs : ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ τ region := by
    intro q hq
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
    rw [← hzq]
    exact (hτ z hz).2.1.contMDiffWithinAt
  have hιs : ContMDiffOn Completion.ambientEndModel (𝓡 4) ∞ ι target := by
    intro z hz
    obtain ⟨U,f,hU,hzU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side z hz.2
    apply ContMDiffAt.contMDiffWithinAt
    apply (hf z hzU).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hpw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← hval w hw]
      exact (f w).property
    change (if h : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk)
      then ASDGeometry.endPoint G side w h else q0) = f w
    rw [dif_pos hpw]
    exact Subtype.ext (hval w hw).symm
  have hEnd : Continuous (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_openEmbedding.continuous
    · exact G.outerOpenEnd_openEmbedding.continuous
  have hOff : IsOpen {z : UnitS3 × Completion.PositiveTime |
      ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)} :=
    G.complementOpen.isOpen.preimage hEnd
  have htarget : IsOpen target :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter hOff
  let e : OpenPartialHomeomorph (ASDGeometry.Complement G) (UnitS3 × Completion.PositiveTime) := {
    toFun := τ
    invFun := ι
    source := region
    target := target
    map_source' := by
      intro q hq
      obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
      change 1 < (τ q).2.val ∧ ASDGeometry.openEndMap (d := disk) side (τ q) ∉ Set.range (Completion.surfaceMap disk)
      rw [← hzq,(hτ z hz).1]
      exact ⟨htz,hz⟩
    map_target' := by
      intro z hz
      change ι z ∈ region
      simp only [ι,dif_pos hz.2]
      exact (hread _).mpr ⟨z,hz.2,hz.1,rfl⟩
    left_inv' := by
      intro q hq
      obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
      change ι (τ q) = q
      rw [← hzq,(hτ z hz).1]
      simp only [ι,dif_pos hz]
    right_inv' := by
      intro z hz
      change τ (ι z) = z
      simp only [ι,dif_pos hz.2]
      exact (hτ z hz.2).1
    open_source := hregion
    open_target := htarget
    continuousOn_toFun := hτs.continuousOn
    continuousOn_invFun := hιs.continuousOn }
  refine ⟨e,rfl,rfl,?_,?_,hτs,hιs⟩
  · intro z hz
    exact (hτ z hz).1
  · intro z hz
    change ι z = ASDGeometry.endPoint G side z hz
    simp only [ι,dif_pos hz]

#print axioms original_actual_end_region_has_smooth_partial_coordinates
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_END_REGION_HAS_GENUINE_SMOOTH_PARTIAL_HOMEOMORPHISM_TO_LITERAL_OFF_SURFACE_CYLINDER_WITH_EXACT_FORWARD_AND_INVERSE_NATIVE_VALUES_NOT_UNPROVED_MANIFOLD_IFT_NOT_ALL_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeEndPartialDiffeomorphism

section OriginalActualCylinderTimePartialDiffeomorphism

set_option maxHeartbeats 1400000 in
theorem original_cylinder_time_shift_has_actual_smooth_partial_inverse (a : ℝ) (ha : 0 ≤ a) :
    ∃ e : OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (UnitS3 × Completion.PositiveTime),
      (∀ p, e p = originalCylinderTimeShift a ha p) ∧ e.source = Set.univ ∧
      e.target = {p : UnitS3 × Completion.PositiveTime | a < p.2.val} ∧
      ContMDiffOn Completion.ambientEndModel Completion.ambientEndModel ∞ e e.source ∧
      ContMDiffOn Completion.ambientEndModel Completion.ambientEndModel ∞ e.symm e.target := by
  obtain ⟨et,het,hts,htt,hft,hit⟩ := original_positive_time_shift_has_actual_smooth_partial_inverse a ha
  let e := (OpenPartialHomeomorph.refl UnitS3).prod et
  have hsource : e.source = Set.univ := by
    change Set.univ ×ˢ et.source = Set.univ
    rw [hts]
    exact Set.univ_prod_univ
  have htarget : e.target = {p : UnitS3 × Completion.PositiveTime | a < p.2.val} := by
    ext p
    change (p.1 ∈ (Set.univ : Set UnitS3) ∧ p.2 ∈ et.target) ↔ a < p.2.val
    rw [htt]
    simp only [Set.mem_univ,true_and,Set.mem_setOf_eq]
  have hvalue (p : UnitS3 × Completion.PositiveTime) : e p = originalCylinderTimeShift a ha p :=
    Prod.ext rfl (het p.2)
  refine ⟨e,hvalue,hsource,htarget,?_,?_⟩
  · apply (original_cylinder_time_shift_smooth a ha).contMDiffOn.congr
    intro p hp
    exact hvalue p
  · intro p hp
    have hpti : p.2 ∈ et.target := hp.2
    have hti : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ et.symm p.2 :=
      (hit p.2 hpti).contMDiffAt (et.open_target.mem_nhds hpti)
    change ContMDiffWithinAt Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun z : UnitS3 × Completion.PositiveTime => (z.1,et.symm z.2)) e.target p
    exact (contMDiffAt_fst.prodMk (hti.comp p contMDiffAt_snd)).contMDiffWithinAt

#print axioms original_cylinder_time_shift_has_actual_smooth_partial_inverse
run_cmd Lean.logInfo "AGY30:LITERAL_ORIGINAL_PRODUCT_CYLINDER_TIME_TRANSLATION_HAS_GENUINE_SMOOTH_PARTIAL_INVERSE_AND_EXACT_TRANSLATED_POSITIVE_TIME_TARGET_NOT_UNIMPLEMENTED_MANIFOLD_IFT_NOT_ALL_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualCylinderTimePartialDiffeomorphism

section OriginalActualNativeTimePartialDiffeomorphism

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
/-- Time translation on the whole original end region has a genuine smooth
partial inverse in the original native complement, with literal end values. -/
theorem original_actual_end_region_has_smooth_partial_time_translation
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G),
        f.source = region ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz) =
            ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G side z hz a ha)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f.symm (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) =
              ASDGeometry.endPoint G side z hz) ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p0 hp0 a ha
  obtain ⟨e,hes,het,heval,heival,he,hei⟩ :=
    original_actual_end_region_has_smooth_partial_coordinates G side region hregion hread p0 hp0
  obtain ⟨c,hcval,hcs,hct,hc,hci⟩ := original_cylinder_time_shift_has_actual_smooth_partial_inverse a ha
  let b := e.trans c
  let f := b.trans e.symm
  have hb : ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ b b.source := by
    change ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ (c ∘ e) (e.source ∩ e ⁻¹' c.source)
    exact hc.comp (he.mono inter_subset_left) (fun q hq => hq.2)
  have hbi : ContMDiffOn Completion.ambientEndModel (𝓡 4) ∞ b.symm b.target := by
    change ContMDiffOn Completion.ambientEndModel (𝓡 4) ∞ (e.symm ∘ c.symm) (c.target ∩ c.symm ⁻¹' e.target)
    exact hei.comp (hci.mono inter_subset_left) (fun q hq => hq.2)
  have hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e.symm ∘ b) (b.source ∩ b ⁻¹' e.target)
    exact hei.comp (hb.mono inter_subset_left) (fun q hq => hq.2)
  have hfi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (b.symm ∘ e) (e.source ∩ e ⁻¹' b.target)
    exact hbi.comp (he.mono inter_subset_left) (fun q hq => hq.2)
  have hsource : f.source = region := by
    ext q
    change ((q ∈ e.source ∧ e q ∈ c.source) ∧ c (e q) ∈ e.target) ↔ q ∈ region
    constructor
    · intro hq
      rw [hes] at hq
      exact hq.1.1
    · intro hq
      obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
      have hqE : q ∈ e.source := by rw [hes]; exact hq
      have hqC : e q ∈ c.source := by rw [hcs]; trivial
      have hshiftE : c (e q) ∈ e.target := by
        rw [← hzq,heval z hz,hcval z,het]
        exact ⟨lt_of_lt_of_le htz (le_add_of_nonneg_right ha),
          original_actual_end_time_shift_preserves_complement G side z hz a ha⟩
      exact ⟨⟨hqE,hqC⟩,hshiftE⟩
  have hvalues (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)) :
      f (ASDGeometry.endPoint G side z hz) =
        ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hz a ha) := by
    change e.symm (c (e (ASDGeometry.endPoint G side z hz))) = _
    rw [heval z hz,hcval z]
    exact heival _ _
  refine ⟨f,hsource,hvalues,?_,hf,hfi⟩
  intro z ht hz
  have hzsource : ASDGeometry.endPoint G side z hz ∈ f.source := by
    rw [hsource]
    exact (hread _).mpr ⟨z,hz,ht,rfl⟩
  have hleft := f.left_inv hzsource
  rw [hvalues z ht hz] at hleft
  exact hleft

#print axioms original_actual_end_region_has_smooth_partial_time_translation
run_cmd Lean.logInfo "AGY30:WHOLE_ORIGINAL_NATIVE_END_REGION_HAS_ACTUAL_SMOOTH_PARTIAL_TIME_TRANSLATION_AND_GENUINE_SMOOTH_INVERSE_WITH_LITERAL_ORIGINAL_END_VALUES_NO_EXTRA_MANIFOLD_IFT_ASSUMPTION_NOT_ALL_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeTimePartialDiffeomorphism

section OriginalActualSmoothNativeTangentTransport

set_option maxHeartbeats 1000000 in
/-- A genuine smooth partial inverse makes the original native differential
invertible. The partial inverse was constructed from the actual end values. -/
theorem original_native_smooth_partial_inverse_has_invertible_differential
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      ∀ q ∈ f.source, (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hfi q hq
  have hlocal : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f q := by
    exact ⟨{ toPartialEquiv := f.toPartialEquiv
             open_source := f.open_source
             open_target := f.open_target
             contMDiffOn_toFun := hf
             contMDiffOn_invFun := hfi }, hq, fun _ _ => rfl⟩
  exact hlocal.isInvertible_mfderiv (by simp)

set_option maxHeartbeats 1200000 in
/-- Smooth native vector fields push forward smoothly through the actual
smooth partial inverse, using the original manifold tangent bundle. -/
theorem original_native_smooth_partial_inverse_transports_tangent_fields
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X q⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) f.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hfi X hX q hq
  have hi := original_native_smooth_partial_inverse_has_invertible_differential G f.symm hfi hf q hq
  have hs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f.symm q :=
    (hfi q hq).contMDiffAt (f.open_target.mem_nhds hq)
  exact (ContMDiffAt.mpullback_vectorField_preimage (hX (f.symm q)) hs hi (by simp)).contMDiffWithinAt

#print axioms original_native_smooth_partial_inverse_transports_tangent_fields
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SMOOTH_PARTIAL_INVERSE_GIVES_INVERTIBLE_NATIVE_DIFFERENTIAL_AND_SMOOTH_PUSHFORWARD_TANGENT_FIELDS_NOT_ALL_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothNativeTangentTransport

section OriginalActualLocalNativeTransportValues

set_option maxHeartbeats 1400000 in
theorem original_native_smooth_partial_inverse_tangent_transport_value
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q)
      (q : ASDGeometry.Complement G), q ∈ f.source →
      VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X (f q) =
        mfderiv (𝓡 4) (𝓡 4) f q (X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hfi X q hq
  have hqf : f q ∈ f.target := f.map_source hq
  have hs := (hf q hq).contMDiffAt (f.open_source.mem_nhds hq)
  have hsi := (hfi (f q) hqf).contMDiffAt (f.open_target.mem_nhds hqf)
  have hInv := original_native_smooth_partial_inverse_has_invertible_differential G f.symm hfi hf (f q) hqf
  have hgerm : (f.symm ∘ f) =ᶠ[𝓝 q] id := by
    filter_upwards [f.open_source.mem_nhds hq] with y hy
    exact f.left_inv hy
  have hder := hgerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp q (hsi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), mfderiv_id] at hder
  have hvalue := congrArg (fun L => L (X q)) hder
  change mfderiv (𝓡 4) (𝓡 4) f.symm (f q) (mfderiv (𝓡 4) (𝓡 4) f q (X q)) = X q at hvalue
  change (mfderiv (𝓡 4) (𝓡 4) f.symm (f q)).inverse (X (f.symm (f q))) = _
  rw [f.left_inv hq]
  exact hInv.inverse_apply_eq.mpr hvalue.symm

set_option maxHeartbeats 1400000 in
theorem original_native_smooth_partial_inverse_transports_local_tangent_fields
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U →
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X q⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) (f.target ∩ f.symm ⁻¹' U) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hfi X U hU hX q hq
  have hi := original_native_smooth_partial_inverse_has_invertible_differential G f.symm hfi hf q hq.1
  have hs := (hfi q hq.1).contMDiffAt (f.open_target.mem_nhds hq.1)
  have hXs := (hX (f.symm q) hq.2).contMDiffAt (hU.mem_nhds hq.2)
  exact (ContMDiffAt.mpullback_vectorField_preimage hXs hs hi (by simp)).contMDiffWithinAt

set_option maxHeartbeats 1400000 in
/-- Local smoothness of an original native adjoint section suffices for the
actual prescribed end coefficient; no globally smooth substitute is assumed. -/
theorem original_actual_local_smooth_adjoint_end_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (T : ASDAdjoint.Section E) (q : ASDGeometry.Complement G),
      q.val ∈ (if side then E.outer else E.inner).baseSet →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y,T y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun y => originalActualAdjointEndCoefficient E side y (T y)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side T q hbase hT
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  let c := fun y => e.continuousLinearMapAt ℝ y (T y)
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ c q := by
    apply ((e.contMDiffAt_section_iff hq).mp hT).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (T y)
  have hL := original_actual_adjoint_end_transition_smooth E J side q q hq hbase
  apply (hL.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
  rw [original_actual_adjoint_end_transition_full_value]
  change originalActualAdjointEndCoefficient E side y (T y) =
    originalActualAdjointEndCoefficient E side y (e.symmL ℝ y (e.continuousLinearMapAt ℝ y (T y)))
  rw [e.symmL_continuousLinearMapAt hy]

#print axioms original_native_smooth_partial_inverse_tangent_transport_value
#print axioms original_actual_local_smooth_adjoint_end_coefficient
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_PUSHFORWARD_HAS_EXACT_DIFFERENTIAL_VALUE_AND_LOCAL_ADJOINT_END_COEFFICIENT_SMOOTHNESS_NOT_GLOBAL_TENSOR_CORE_TRANSPORT_OR_H4_NOT_PASS"
end OriginalActualLocalNativeTransportValues

section OriginalActualNativeTensorPullback

/-- The literal pullback tensor in the original adjoint bundle. Its fiber map
is the inverse of the same actual end coefficient, never a replacement norm. -/
def originalActualAdjointTensorPullback
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    Bool → (ASDGeometry.Complement G → ASDGeometry.Complement G) →
      {p : ℕ} → CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p →
        CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T q
  exact (((originalActualAdjointEndCoefficientLinear E side q).inverse).comp
    (originalActualAdjointEndCoefficientLinear E side (f q))).compContinuousMultilinearMap
      ((T (f q)).compContinuousLinearMap (fun _ => mfderiv (𝓡 4) (𝓡 4) f q))

theorem original_actual_adjoint_tensor_pullback_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G) (v : Fin p → TangentSpace (𝓡 4) q),
      originalActualAdjointTensorPullback E J side f T q v =
        (originalActualAdjointEndCoefficientLinear E side q).inverse
          (originalActualAdjointEndCoefficient E side (f q)
            (T (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T q v
  rfl

theorem original_actual_adjoint_tensor_pullback_end_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk))
      (v : Fin p → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z hz)),
      originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side z hz)
        (originalActualAdjointTensorPullback E J side f T (ASDGeometry.endPoint G side z hz) v) =
      originalActualAdjointEndCoefficient E side (f (ASDGeometry.endPoint G side z hz))
        (T (f (ASDGeometry.endPoint G side z hz))
          (fun i => mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G side z hz) (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T z hz v
  rw [← original_actual_adjoint_end_coefficient_linear_full_value,
    original_actual_adjoint_tensor_pullback_full_value]
  exact (original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz).self_apply_inverse _

set_option maxHeartbeats 1200000 in
theorem original_actual_inverse_end_coefficient_applied_local_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      (∀ᶠ q in 𝓝 (ASDGeometry.endPoint G side p hp),
        (originalActualAdjointEndCoefficientLinear E side q).IsInvertible) →
    ∀ (F : ASDGeometry.Complement G → ASDAdjoint.AdjointModel),
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ F (ASDGeometry.endPoint G side p hp) →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,(originalActualAdjointEndCoefficientLinear E side q).inverse (F q)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (ASDGeometry.endPoint G side p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side p hp hnear F hF
  obtain ⟨T,hT,hvalue⟩ := original_actual_smooth_end_coefficient_has_native_local_section E J side p hp F hF
  apply hT.congr_of_eventuallyEq
  filter_upwards [hnear,hvalue] with q hq hv
  apply congrArg (fun v : ASDAdjoint.Fiber E q =>
    (⟨q,v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
  apply hq.inverse_apply_eq.mpr
  exact hv.symm

#print axioms original_actual_adjoint_tensor_pullback_end_coefficient
#print axioms original_actual_inverse_end_coefficient_applied_local_smooth
run_cmd Lean.logInfo "AGY30:ALL_FINITE_RANK_LITERAL_NATIVE_ADJOINT_TENSOR_PULLBACK_DEFINED_WITH_EXACT_END_COEFFICIENT_VALUE_AND_SMOOTH_INVERSE_FIBER_APPLICATION_NOT_YET_GLOBAL_CORE_TRANSPORT_OR_H4_NOT_PASS"
end OriginalActualNativeTensorPullback

section OriginalActualLocalSmoothTensorPullback

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- On the genuine original end region, every finite-rank pullback has smooth
evaluation on arbitrary locally smooth native fields. All fiber maps and
differentials in the assertion are the literal original ones. -/
theorem original_actual_tensor_pullback_has_local_smooth_evaluations
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      f.source = region → Set.MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
    ∀ (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,originalActualAdjointTensorPullback E J side f T q (fun i => Y i q)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (region ∩ U) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side region hregion hread f hsource hmap hf hfi p T hT U hU Y hY q hq
  let P : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => VectorField.mpullback (𝓡 4) (𝓡 4) f.symm (Y i)
  let W := f.target ∩ f.symm ⁻¹' U
  have hW : IsOpen W := f.isOpen_inter_preimage_symm hU
  have hP : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,P i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) W :=
    fun i => original_native_smooth_partial_inverse_transports_local_tangent_fields G f hf hfi (Y i) U hU (hY i)
  let S : ASDAdjoint.Section E := fun y => T y (fun i => P i y)
  have hS := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT W hW P hP
  have hqsource : q ∈ f.source := by rw [hsource]; exact hq.1
  have hqW : f q ∈ W := by
    refine ⟨f.map_source hqsource,?_⟩
    change f.symm (f q) ∈ U
    rw [f.left_inv hqsource]
    exact hq.2
  have hSAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y,S y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (f q) :=
    (hS (f q) hqW).contMDiffAt (hW.mem_nhds hqW)
  have hfqbase : (f q).val ∈ (if side then E.outer else E.inner).baseSet := by
    obtain ⟨z,hz,htz,hzq⟩ := (hread (f q)).mp (hmap hq.1)
    rw [← hzq]
    let ep : UnitS3 × Completion.EndTime := (z.1,Completion.positiveTimeToEndTime z.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  let F : ASDGeometry.Complement G → ASDAdjoint.AdjointModel :=
    fun y => originalActualAdjointEndCoefficient E side (f y) (S (f y))
  have hF : ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ F q :=
    (original_actual_local_smooth_adjoint_end_coefficient E J side S (f q) hfqbase hSAt).comp q
      ((hf q hqsource).contMDiffAt (f.open_source.mem_nhds hqsource))
  have hnear : ∀ᶠ y in 𝓝 q, (originalActualAdjointEndCoefficientLinear E side y).IsInvertible := by
    filter_upwards [hregion.mem_nhds hq.1] with y hy
    obtain ⟨z,hz,htz,hzy⟩ := (hread y).mp hy
    rw [← hzy]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz
  obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq.1
  have hInv := original_actual_inverse_end_coefficient_applied_local_smooth E J side z hz
    (by simpa only [hzq] using hnear) F (by simpa only [hzq] using hF)
  rw [hzq] at hInv
  apply ContMDiffAt.contMDiffWithinAt
  apply hInv.congr_of_eventuallyEq
  filter_upwards [f.open_source.mem_nhds hqsource] with y hy
  apply congrArg (fun v : ASDAdjoint.Fiber E y =>
    (⟨y,v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
  rw [original_actual_adjoint_tensor_pullback_full_value]
  apply congrArg (originalActualAdjointEndCoefficientLinear E side y).inverse
  apply congrArg (originalActualAdjointEndCoefficient E side (f y))
  apply congrArg (T (f y))
  funext i
  exact (original_native_smooth_partial_inverse_tangent_transport_value G f hf hfi (Y i) y hy).symm

#print axioms original_actual_tensor_pullback_has_local_smooth_evaluations
run_cmd Lean.logInfo "AGY30:ALL_FINITE_RANK_LITERAL_NATIVE_TENSOR_PULLBACK_HAS_SMOOTH_EVALUATIONS_ON_EVERY_LOCAL_NATIVE_FIELD_IN_ORIGINAL_END_REGION_NOT_YET_GLOBAL_FULL_AXIS_CORE_JET_TRANSPORT_OR_H4_NOT_PASS"
end OriginalActualLocalSmoothTensorPullback

section OriginalActualGlobalSmoothCutoffTensorPullback

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- A genuine smooth cutoff supported inside the original end turns the
literal local pullback into a globally smooth original native tensor. -/
theorem original_actual_cutoff_tensor_pullback_is_globally_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      f.source = region → Set.MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (χ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ →
      tsupport χ ⊆ region →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => χ q • originalActualAdjointTensorPullback E J side f T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side region hregion hread f hsource hmap hf hfi χ hχ hsupp p T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  change ContMDiffWithinAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun y => (⟨y,χ y • originalActualAdjointTensorPullback E J side f T y (fun i => Y i y)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U q
  by_cases hqr : q ∈ region
  · have hlocal := original_actual_tensor_pullback_has_local_smooth_evaluations E J side region
      hregion hread f hsource hmap hf hfi T hT U hU Y hY
    have hAt := (hlocal q ⟨hqr,hq⟩).contMDiffAt ((hregion.inter hU).mem_nhds ⟨hqr,hq⟩)
    exact ((hχ q).smul_section hAt).contMDiffWithinAt
  · have hqt : q ∉ tsupport χ := fun h => hqr (hsupp h)
    have heχ : χ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hqt
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y,(0 : ASDAdjoint.Fiber E y)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
      (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber E)).contMDiffAt
    apply ContMDiffAt.contMDiffWithinAt
    apply hz.congr_of_eventuallyEq
    filter_upwards [heχ] with y hy
    change χ y = (0 : ℝ) at hy
    rw [hy,zero_smul]

#print axioms original_actual_cutoff_tensor_pullback_is_globally_smooth
run_cmd Lean.logInfo "AGY30:ALL_FINITE_RANK_LITERAL_CUTOFF_TIME_PULLBACK_IS_GLOBALLY_SMOOTH_IN_ORIGINAL_NATIVE_ADJOINT_TENSOR_BUNDLE_NOT_YET_ORBIFOLD_CORE_FINITE_L2_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualGlobalSmoothCutoffTensorPullback

section OriginalActualWholeEndTimeIsometry

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- The genuine smooth partial time map on the whole original end preserves
the same original metric. The metric statement is obtained from the already
proved native local isometries by their identical actual end germs. -/
theorem original_actual_whole_end_has_smooth_partial_time_isometry
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G),
        f.source = region ∧ Set.MapsTo f region region ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
        (∀ q ∈ region, ∀ u v : TangentSpace (𝓡 4) q,
          D.metric.tensor q u v = D.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz) =
            ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G side z hz a ha)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f.symm (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) =
              ASDGeometry.endPoint G side z hz) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p0 hp0 a ha
  obtain ⟨f,hsource,hvalue,hinv,hf,hfi⟩ :=
    original_actual_end_region_has_smooth_partial_time_translation G side region hregion hread p0 hp0 a ha
  have hmap : Set.MapsTo f region region := by
    intro q hq
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
    rw [← hzq,hvalue z htz hz]
    exact (hread _).mpr ⟨originalCylinderTimeShift a ha z,
      original_actual_end_time_shift_preserves_complement G side z hz a ha,
      lt_of_lt_of_le htz (le_add_of_nonneg_right ha),rfl⟩
  refine ⟨f,hsource,hmap,hf,hfi,?_,hvalue,hinv⟩
  intro q hq u v
  obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
  obtain ⟨F,U,hU,hzU,hUregion,hF,hFinv,hmetric,hFvalue⟩ :=
    original_actual_end_has_native_local_time_translation_isometry G ν D hD side region
      hregion hread z htz hz a ha
  have hqU : q ∈ U := by rw [← hzq]; exact hzU
  have hgerm : (f : ASDGeometry.Complement G → ASDGeometry.Complement G) =ᶠ[𝓝 q] F := by
    filter_upwards [hU.mem_nhds hqU] with y hy
    obtain ⟨w,hw,htw,hwy⟩ := (hread y).mp (hUregion hy)
    have hwU : ASDGeometry.endPoint G side w hw ∈ U := by rw [hwy]; exact hy
    rw [← hwy,hvalue w htw hw,hFvalue w hw hwU]
  have hpoint : f q = F q := hgerm.eq_of_nhds
  have hdf : (mfderiv (𝓡 4) (𝓡 4) f q : Model 4 →L[ℝ] Model 4) =
      mfderiv (𝓡 4) (𝓡 4) F q := by
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun L => L w) (hgerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4))
  rw [hdf,hpoint]
  exact hmetric q hqU u v

#print axioms original_actual_whole_end_has_smooth_partial_time_isometry
run_cmd Lean.logInfo "AGY30:GENUINE_WHOLE_ORIGINAL_END_SMOOTH_PARTIAL_TIME_MAP_PRESERVES_SAME_NATIVE_METRIC_AND_REGION_WITH_LITERAL_FORWARD_INVERSE_VALUES_NOT_YET_ALL_JET_NATURALITY_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualWholeEndTimeIsometry

section OriginalActualNativeLeviCivitaGerms

set_option maxHeartbeats 1400000 in
theorem original_native_levi_civita_eq_of_field_germs
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
      (X₀ X₁ Y₀ Y₁ : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      X₀ =ᶠ[𝓝 q] X₁ → Y₀ =ᶠ[𝓝 q] Y₁ →
      CovariantSobolev.leviCivitaFormula g Y₀ X₀ q =
        CovariantSobolev.leviCivitaFormula g Y₁ X₁ q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g q X₀ X₁ Y₀ Y₁ hX hY
  have hchart (V₀ V₁ : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (hV : V₀ =ᶠ[𝓝 q] V₁) :
      CovariantSobolev.chartVector q V₀ =ᶠ[𝓝 (extChartAt (𝓡 4) q q)]
        CovariantSobolev.chartVector q V₁ := by
    have hi : Tendsto (extChartAt (𝓡 4) q).symm
        (𝓝 (extChartAt (𝓡 4) q q)) (𝓝 q) := by
      simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓡 4) q).tendsto
    filter_upwards [hV.comp_tendsto hi] with z hz
    dsimp only [Function.comp_apply] at hz
    unfold CovariantSobolev.chartVector
    dsimp only
    rw [hz]
  have hx := hchart X₀ X₁ hX
  have hy := hchart Y₀ Y₁ hY
  unfold CovariantSobolev.leviCivitaFormula
  dsimp only
  apply Finset.sum_congr rfl
  intro out hout
  congr 1
  rw [hx.eq_of_nhds,hy.eq_of_nhds,hy.fderiv_eq]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_native_smooth_partial_isometry_pushforward_levi_civita
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G)
      (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ q ∈ f.source,
      CovariantSobolev.leviCivitaFormula g
        (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm Y)
        (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X) (f q) =
      mfderiv (𝓡 4) (𝓡 4) f q (CovariantSobolev.leviCivitaFormula g Y X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g f hf hfi hmetric X Y hX hY q hq
  let PX := VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X
  let PY := VectorField.mpullback (𝓡 4) (𝓡 4) f.symm Y
  have hqf : f q ∈ f.target := f.map_source hq
  have hPX := original_native_smooth_partial_inverse_transports_tangent_fields G f hf hfi X hX
  have hPY := original_native_smooth_partial_inverse_transports_tangent_fields G f hf hfi Y hY
  have hi := original_native_smooth_partial_inverse_has_invertible_differential G f hf hfi
  have hback (V : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)) :
      VectorField.mpullback (𝓡 4) (𝓡 4) f
        (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm V) =ᶠ[𝓝 q] V := by
    filter_upwards [f.open_source.mem_nhds hq] with y hy
    change (mfderiv (𝓡 4) (𝓡 4) f y).inverse
      (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm V (f y)) = V y
    apply (hi y hy).inverse_apply_eq.mpr
    exact original_native_smooth_partial_inverse_tangent_transport_value G f hf hfi V y hy
  have hLC := original_native_levi_civita_pullback g g f f.source f.open_source q hq
    ((hf q hq).contMDiffAt (f.open_source.mem_nhds hq)) hi hmetric PX PY
    (((hPX (f q) hqf).contMDiffAt (f.open_target.mem_nhds hqf)).mdifferentiableAt (by simp))
    (((hPY (f q) hqf).contMDiffAt (f.open_target.mem_nhds hqf)).mdifferentiableAt (by simp))
  rw [original_native_levi_civita_eq_of_field_germs G g q _ X _ Y (hback X) (hback Y)] at hLC
  have hvalue := congrArg (fun v => mfderiv (𝓡 4) (𝓡 4) f q v) hLC
  rw [original_mfderiv_applied_to_pullback f q (hi q hq)] at hvalue
  exact hvalue.symm

#print axioms original_native_smooth_partial_isometry_pushforward_levi_civita
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_LEVI_CIVITA_IS_LOCAL_AND_GENUINE_SMOOTH_PARTIAL_ISOMETRY_PUSHES_LC_TO_EXACT_DIFFERENTIAL_VALUE_NOT_ALL_ADJOINT_TENSOR_JET_TRANSPORT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeLeviCivitaGerms

section OriginalActualNativeEndRegionReadout

set_option maxHeartbeats 900000 in
theorem original_actual_end_region_membership_reads_exact_time
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)),
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side z hz ∈ region ↔ 1 < z.2.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hread z hz
  constructor
  · intro hq
    obtain ⟨w,hw,htw,hwz⟩ := (hread _).mp hq
    obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates G side z
    have hweq : w = z :=
      ((hτ w hw).1.symm.trans (congrArg τ hwz)).trans (hτ z hz).1
    rw [← hweq]
    exact htw
  · intro ht
    exact (hread _).mpr ⟨z,hz,ht,rfl⟩

end OriginalActualNativeEndRegionReadout

section OriginalActualNativeAdjointCoefficientNaturality

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- The original native adjoint derivative respects the actual time map and
its actual differential whenever the same literal end coefficients agree
as a native germ. No transported connection is added as an input. -/
theorem original_actual_native_adjoint_time_map_coefficient_naturality
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (a : ℝ) (ha : 0 ≤ a)
      (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q) →
      (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ U →
        f (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ (T0 T1 : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J T0 → ASDAdjoint.SmoothSection E J T1 →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side p hp ∈ U →
      (fun q => originalActualAdjointEndCoefficient E side (f q) (T1 (f q))) =ᶠ[𝓝 (ASDGeometry.endPoint G side p hp)]
        (fun q => originalActualAdjointEndCoefficient E side q (T0 q)) →
    ∀ v : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp),
      originalActualAdjointEndCoefficient E side (f (ASDGeometry.endPoint G side p hp))
        (D.val T1 (f (ASDGeometry.endPoint G side p hp))
          (mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G side p hp) v)) =
      originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp)
        (D.val T0 (ASDGeometry.endPoint G side p hp) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side a ha f U hU hf hvalues T0 T1 hT0 hT1 p ht hp hpU hcoeff v
  obtain ⟨V,g,hV,hpV,hgval,hg,hgd⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hgp : g p = ASDGeometry.endPoint G side p hp := Subtype.ext (hgval p hpV)
  have hgTend : Tendsto g (𝓝 p) (𝓝 (ASDGeometry.endPoint G side p hp)) := by
    rw [← hgp]
    exact (hg p hpV).continuousAt.tendsto
  have hnearU : g ⁻¹' U ∈ 𝓝 p := hgTend.eventually (hU.mem_nhds hpU)
  have hM : originalActualAdjointEndSection E side T1 ∘ originalCylinderTimeShift a ha =ᶠ[𝓝 p]
      originalActualAdjointEndSection E side T0 := by
    filter_upwards [hV.mem_nhds hpV,hnearU,hcoeff.comp_tendsto hgTend] with z hz hzU hcz
    dsimp only [Function.comp_apply] at hcz
    have hzo : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← hgval z hz]
      exact (g z).property
    have hgz : g z = ASDGeometry.endPoint G side z hzo := Subtype.ext (hgval z hz)
    have hzU' : ASDGeometry.endPoint G side z hzo ∈ U := by rw [← hgz]; exact hzU
    rw [hgz,hvalues z hzo hzU'] at hcz
    have he := congrArg (ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model) hcz
    rw [original_actual_end_adjoint_coefficient_recovers_endSection E side T1,
      original_actual_end_adjoint_coefficient_recovers_endSection E side T0] at he
    exact he
  obtain ⟨e,he⟩ := original_actual_endVector_is_continuous_linear_equivalence G side p hp
  let w := e.symm v
  have hv : ASDGeometry.endVector G side p hp w = v :=
    (he w).symm.trans (e.apply_symm_apply v)
  have hpoint := hvalues p hp hpU
  have hdf := original_actual_native_end_translation_differential G side a ha f U hU hf hvalues p hp hpU w
  rw [hv] at hdf
  have hD := original_actual_native_adjoint_end_time_naturality E J B A hA D
    side T0 T1 hT0 hT1 p ht hp a ha hM
  dsimp only at hD
  have hDadj := congrArg
    (fun L : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model =>
      originalModelAdjointCoefficientRetraction (L.restrictScalars ℝ)) (hD w)
  change originalActualAdjointEndCoefficient E side
    (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p)
      (original_actual_end_time_shift_preserves_complement G side p hp a ha))
      (D.val T1 _ (ASDGeometry.endVector G side (originalCylinderTimeShift a ha p)
        (original_actual_end_time_shift_preserves_complement G side p hp a ha) w)) =
    originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp)
      (D.val T0 _ (ASDGeometry.endVector G side p hp w)) at hDadj
  have hleft := congrArg₂ (fun (q : ASDGeometry.Complement G) (t : Model 4) =>
    originalActualAdjointEndCoefficient E side q (D.val T1 q t)) hpoint hdf
  have hright := congrArg (fun t : Model 4 =>
    originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp)
      (D.val T0 (ASDGeometry.endPoint G side p hp) t)) hv
  exact hleft.trans (hDadj.trans hright)

#print axioms original_actual_native_adjoint_time_map_coefficient_naturality
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_ADJOINT_CONNECTION_RESPECTS_LITERAL_NATIVE_TIME_MAP_COEFFICIENT_GERM_AND_ACTUAL_DIFFERENTIAL_NO_TRANSPORTED_CONNECTION_INPUT_NOT_ALL_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeAdjointCoefficientNaturality

section OriginalActualGlobalTangentTransportGerm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- A pushed native tangent field has a genuine globally smooth original
test field with the same target germ and exact differential pullback germ. -/
theorem original_native_partial_inverse_pushforward_has_global_smooth_germ
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ q ∈ f.source,
      ∃ Z : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun y => (⟨y,Z y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) ∧
        Z =ᶠ[𝓝 (f q)] VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X ∧
        (fun y => Z (f y)) =ᶠ[𝓝 q] (fun y => mfderiv (𝓡 4) (𝓡 4) f y (X y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hfi X hX q hq
  have hP := original_native_smooth_partial_inverse_transports_tangent_fields G f hf hfi X hX
  obtain ⟨Z,hZ,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := Model 4) (V := TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))
    f.target f.open_target (f q) (f.map_source hq)
    (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X) hP
  refine ⟨Z,hZ,hgerm,?_⟩
  have hfs := ((hf q hq).contMDiffAt (f.open_source.mem_nhds hq)).continuousAt.tendsto
  have hgerm' : (fun y : ASDGeometry.Complement G => (show Model 4 from Z y)) =ᶠ[𝓝 (f q)]
      (fun y => (show Model 4 from VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X y)) := hgerm
  change (fun y => (show Model 4 from Z (f y))) =ᶠ[𝓝 q]
    (fun y => (show Model 4 from mfderiv (𝓡 4) (𝓡 4) f y (X y)))
  filter_upwards [hgerm'.comp_tendsto hfs,f.open_source.mem_nhds hq] with y hy hys
  change (show Model 4 from Z (f y)) = VectorField.mpullback (𝓡 4) (𝓡 4) f.symm X (f y) at hy
  exact hy.trans (original_native_smooth_partial_inverse_tangent_transport_value G f hf hfi X y hys)

#print axioms original_native_partial_inverse_pushforward_has_global_smooth_germ
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_PUSHFORWARD_HAS_GENUINE_GLOBALLY_SMOOTH_ORIGINAL_TANGENT_TEST_WITH_IDENTICAL_TARGET_AND_DIFFERENTIAL_PULLBACK_GERMS_NOT_ALL_JET_NATURALITY_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualGlobalTangentTransportGerm

section OriginalActualTensorTransportCoefficientGerms

set_option maxHeartbeats 1000000 in
theorem original_actual_tensor_pullback_coefficient_at_vectors
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G),
      (originalActualAdjointEndCoefficientLinear E side q).IsInvertible →
      T0 q = originalActualAdjointTensorPullback E J side f T1 q →
    ∀ (v0 : Fin p → TangentSpace (𝓡 4) q) (v1 : Fin p → TangentSpace (𝓡 4) (f q)),
      (∀ i, v1 i = mfderiv (𝓡 4) (𝓡 4) f q (v0 i)) →
      originalActualAdjointEndCoefficient E side (f q) (T1 (f q) v1) =
        originalActualAdjointEndCoefficient E side q (T0 q v0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T0 T1 q hi hT v0 v1 hv
  rw [hT,original_actual_adjoint_tensor_pullback_full_value]
  change originalActualAdjointEndCoefficient E side (f q) (T1 (f q) v1) =
    (originalActualAdjointEndCoefficientLinear E side q)
      ((originalActualAdjointEndCoefficientLinear E side q).inverse
        (originalActualAdjointEndCoefficient E side (f q)
          (T1 (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v0 i)))))
  rw [hi.self_apply_inverse]
  apply congrArg (originalActualAdjointEndCoefficient E side (f q))
  apply congrArg (T1 (f q))
  exact funext hv

set_option maxHeartbeats 1000000 in
theorem original_actual_tensor_pullback_evaluation_coefficient_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G),
      (∀ᶠ y in 𝓝 q, (originalActualAdjointEndCoefficientLinear E side y).IsInvertible) →
      (∀ᶠ y in 𝓝 q, T0 y = originalActualAdjointTensorPullback E J side f T1 y) →
    ∀ (Y0 Y1 : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, ∀ᶠ y in 𝓝 q, Y1 i (f y) = mfderiv (𝓡 4) (𝓡 4) f y (Y0 i y)) →
      (fun y => originalActualAdjointEndCoefficient E side (f y)
        (T1 (f y) (fun i => Y1 i (f y)))) =ᶠ[𝓝 q]
      (fun y => originalActualAdjointEndCoefficient E side y (T0 y (fun i => Y0 i y))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T0 T1 q hi hT Y0 Y1 hY
  filter_upwards [hi,hT,Filter.eventually_all.mpr hY] with y hiy hTy hYy
  exact original_actual_tensor_pullback_coefficient_at_vectors E J side f T0 T1 y hiy hTy
    (fun i => Y0 i y) (fun i => Y1 i (f y)) hYy

#print axioms original_actual_tensor_pullback_evaluation_coefficient_germ
run_cmd Lean.logInfo "AGY30:LITERAL_ALL_RANK_TENSOR_PULLBACK_GERM_SUPPLIES_SAME_ORIGINAL_ADJOINT_SECTION_EVALUATION_COEFFICIENT_GERM_ON_ACTUAL_TRANSPORTED_FIELDS_NOT_FIRST_STEP_OR_ALL_JET_NATURALITY_NOT_PASS"
end OriginalActualTensorTransportCoefficientGerms

section OriginalActualTensorFirstStepTimeNaturality

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
/-- Literal first covariant tensor naturality, retaining the original native
connection and every LC slot correction. The tangent germs and LC values
in this finite calculus lemma are supplied by the genuine time isometry. -/
theorem original_actual_tensor_first_step_time_naturality_on_global_fields
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (side : Bool) (a : ℝ) (ha : 0 ≤ a)
      (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q) →
      (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ U →
        f (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0)
      (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1)
      (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side z hz ∈ U →
      (∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side z hz),
        (originalActualAdjointEndCoefficientLinear E side y).IsInvertible) →
      (∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side z hz),
        T0 y = originalActualAdjointTensorPullback E J side f T1 y) →
    ∀ (X0 X1 : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (Y0 Y1 : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X0 q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X1 q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y0 i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y1 i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G side z hz) (X0 (ASDGeometry.endPoint G side z hz)) =
        X1 (f (ASDGeometry.endPoint G side z hz)) →
      (∀ i, ∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side z hz),
        Y1 i (f y) = mfderiv (𝓡 4) (𝓡 4) f y (Y0 i y)) →
      (∀ i, mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G side z hz)
        (CovariantSobolev.leviCivitaFormula g (Y0 i) X0 (ASDGeometry.endPoint G side z hz)) =
        CovariantSobolev.leviCivitaFormula g (Y1 i) X1 (f (ASDGeometry.endPoint G side z hz))) →
      originalActualAdjointEndCoefficient E side (f (ASDGeometry.endPoint G side z hz))
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T1 hT1 (f (ASDGeometry.endPoint G side z hz))
          (Fin.cons (X1 (f (ASDGeometry.endPoint G side z hz))) (fun i => Y1 i (f (ASDGeometry.endPoint G side z hz))))) =
      originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side z hz)
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T0 hT0 (ASDGeometry.endPoint G side z hz)
          (Fin.cons (X0 (ASDGeometry.endPoint G side z hz)) (fun i => Y0 i (ASDGeometry.endPoint G side z hz)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  classical
  intro g side a ha f U hU hf hvalues p T0 T1 hT0 hT1 z ht hz hzU hi hT X0 X1 Y0 Y1 hX0 hX1 hY0 hY1 hXvalue hYvalue hLC
  let q := ASDGeometry.endPoint G side z hz
  let S0 : ASDAdjoint.Section E := fun y => T0 y (fun i => Y0 i y)
  let S1 : ASDAdjoint.Section E := fun y => T1 y (fun i => Y1 i y)
  have hS0 := original_smooth_tensor_evaluated_on_global_fields E J T0 hT0 Y0 hY0
  have hS1 := original_smooth_tensor_evaluated_on_global_fields E J T1 hT1 Y1 hY1
  have hSvalue := original_actual_tensor_pullback_evaluation_coefficient_germ E J side f T0 T1 q hi hT Y0 Y1 hYvalue
  have hDvalue := original_actual_native_adjoint_time_map_coefficient_naturality E J B A hA D
    side a ha f U hU hf hvalues S0 S1 hS0 hS1 z ht hz hzU hSvalue (X0 q)
  rw [hXvalue] at hDvalue
  have hiq := Filter.Eventually.self_of_nhds (x := q) hi
  have hTq := Filter.Eventually.self_of_nhds (x := q) hT
  have hYq (i : Fin p) := Filter.Eventually.self_of_nhds (x := q) (hYvalue i)
  have hcorrection (i : Fin p) :
      originalActualAdjointEndCoefficient E side (f q)
        (T1 (f q) (fun j => Function.update Y1 i (CovariantSobolev.leviCivitaFormula g (Y1 i) X1) j (f q))) =
      originalActualAdjointEndCoefficient E side q
        (T0 q (fun j => Function.update Y0 i (CovariantSobolev.leviCivitaFormula g (Y0 i) X0) j q)) := by
    apply original_actual_tensor_pullback_coefficient_at_vectors E J side f T0 T1 q hiq hTq
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact (hLC i).symm
    · simp only [Function.update_of_ne hj]
      exact hYq j
  change (originalActualAdjointEndCoefficientLinear E side (f q))
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T1 hT1 (f q)
        (Fin.cons (X1 (f q)) (fun i => Y1 i (f q)))) =
    (originalActualAdjointEndCoefficientLinear E side q)
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T0 hT0 q
        (Fin.cons (X0 q) (fun i => Y0 i q)))
  rw [original_native_tensor_derivative_evaluation E J g D.val T1 hT1 (f q) X1 Y1
      ((hX1 (f q)).mdifferentiableAt (by simp))
      (fun i => (hY1 i (f q)).mdifferentiableAt (by simp)),
    original_native_tensor_derivative_evaluation E J g D.val T0 hT0 q X0 Y0
      ((hX0 q).mdifferentiableAt (by simp))
      (fun i => (hY0 i q).mdifferentiableAt (by simp))]
  simp only [map_sub,map_sum]
  change originalActualAdjointEndCoefficient E side (f q) (D.val S1 (f q) (X1 (f q))) - _ =
    originalActualAdjointEndCoefficient E side q (D.val S0 q (X0 q)) - _
  rw [hDvalue]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => hcorrection i)

#print axioms original_actual_tensor_first_step_time_naturality_on_global_fields
run_cmd Lean.logInfo "AGY30:ALL_FINITE_RANK_NATIVE_FIRST_COVARIANT_TENSOR_TIME_NATURALITY_WITH_LITERAL_CONNECTION_AND_EVERY_LC_CORRECTION_ON_GENUINE_GLOBAL_TEST_FIELDS_NOT_ALL_JET_OR_CORE_TRANSPORT_NOT_PASS"
end OriginalActualTensorFirstStepTimeNaturality

section OriginalActualGlobalFiniteTangentTests

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_native_partial_isometry_has_global_finite_tangent_tests
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G)
      (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ {r : ℕ} (V : Fin r → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,V i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
    ∀ q ∈ f.source,
      ∃ Z : Fin r → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G),
        (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun y => (⟨y,Z i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) ∧
        (∀ i, Z i =ᶠ[𝓝 (f q)] VectorField.mpullback (𝓡 4) (𝓡 4) f.symm (V i)) ∧
        (∀ i, ∀ᶠ y in 𝓝 q, Z i (f y) = mfderiv (𝓡 4) (𝓡 4) f y (V i y)) ∧
        (∀ i j, CovariantSobolev.leviCivitaFormula g (Z i) (Z j) (f q) =
          mfderiv (𝓡 4) (𝓡 4) f q (CovariantSobolev.leviCivitaFormula g (V i) (V j) q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  intro g f hf hfi hmetric r V hV q hq
  choose Z hZ hZg hZv using fun i =>
    original_native_partial_inverse_pushforward_has_global_smooth_germ G f hf hfi (V i) (hV i) q hq
  refine ⟨Z,hZ,hZg,hZv,?_⟩
  intro i j
  exact (original_native_levi_civita_eq_of_field_germs G g (f q)
    (Z j) (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm (V j))
    (Z i) (VectorField.mpullback (𝓡 4) (𝓡 4) f.symm (V i)) (hZg j) (hZg i)).trans
      (original_native_smooth_partial_isometry_pushforward_levi_civita G g f hf hfi hmetric
        (V j) (V i) (hV j) (hV i) q hq)

#print axioms original_native_partial_isometry_has_global_finite_tangent_tests
run_cmd Lean.logInfo "AGY30:GENUINE_SMOOTH_PARTIAL_ISOMETRY_SUPPLIES_EVERY_FINITE_FAMILY_OF_ORIGINAL_GLOBAL_TANGENT_TESTS_WITH_EXACT_VALUE_GERMS_AND_ALL_PAIRWISE_LC_TRANSPORT_NOT_ASSUMED_TANGENT_SUPPLIER_NOT_ALL_JET_TRANSPORT_NOT_PASS"
end OriginalActualGlobalFiniteTangentTests

section OriginalActualTensorFirstStepAtNativeVectors

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
/-- Every tangent test needed for first covariant tensor naturality is
constructed from the actual smooth partial isometry. The conclusion is
an equality on arbitrary original native tangent vectors in every rank. -/
theorem original_actual_tensor_first_step_time_naturality_at_native_vectors
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (side : Bool) (a : ℝ) (ha : 0 ≤ a)
      (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
      (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ f.source →
        f (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0)
      (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1)
      (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side z hz ∈ f.source →
      (∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side z hz),
        (originalActualAdjointEndCoefficientLinear E side y).IsInvertible) →
      (∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side z hz),
        T0 y = originalActualAdjointTensorPullback E J side f T1 y) →
    ∀ v : Fin (p+1) → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z hz),
      originalActualAdjointEndCoefficient E side (f (ASDGeometry.endPoint G side z hz))
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T1 hT1 (f (ASDGeometry.endPoint G side z hz))
          (fun i => mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G side z hz) (v i))) =
      originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side z hz)
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T0 hT0 (ASDGeometry.endPoint G side z hz) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  classical
  intro g side a ha f hf hfi hmetric hvalues p T0 T1 hT0 hT1 z ht hz hzsource hi hT v
  let q := ASDGeometry.endPoint G side z hz
  choose V hV hVvalue using fun i : Fin (p+1) => original_global_smooth_vector_field_with_value q (v i)
  obtain ⟨Z,hZ,hZg,hZv,hZLC⟩ :=
    original_native_partial_isometry_has_global_finite_tangent_tests G g f hf hfi hmetric V hV q hzsource
  have hZvAt (i : Fin (p+1)) := Filter.Eventually.self_of_nhds (x := q) (hZv i)
  have hXvalue : mfderiv (𝓡 4) (𝓡 4) f q (V 0 q) = Z 0 (f q) :=
    (hZvAt 0).symm
  have hnat := original_actual_tensor_first_step_time_naturality_on_global_fields E J B A hA D
    g side a ha f f.source f.open_source
    (fun y hy => (hf y hy).contMDiffAt (f.open_source.mem_nhds hy)) hvalues
    T0 T1 hT0 hT1 z ht hz hzsource hi hT
    (V 0) (Z 0) (fun i => V i.succ) (fun i => Z i.succ)
    (hV 0) (hZ 0) (fun i => hV i.succ) (fun i => hZ i.succ)
    hXvalue (fun i => hZv i.succ) (fun i => (hZLC i.succ 0).symm)
  have hZvalue (i : Fin (p+1)) : Z i (f q) = mfderiv (𝓡 4) (𝓡 4) f q (v i) :=
    (hZvAt i).trans (congrArg (mfderiv (𝓡 4) (𝓡 4) f q) (hVvalue i))
  have hsourcevec : Fin.cons (V 0 q) (fun i => V i.succ q) = v := by
    funext i
    exact Fin.cases (hVvalue 0) (fun j => hVvalue j.succ) i
  have htargetvec : Fin.cons (Z 0 (f q)) (fun i => Z i.succ (f q)) =
      (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) := by
    funext i
    exact Fin.cases (hZvalue 0) (fun j => hZvalue j.succ) i
  change originalActualAdjointEndCoefficient E side (f q)
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T1 hT1 (f q) _) =
    originalActualAdjointEndCoefficient E side q
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T0 hT0 q _) at hnat
  rw [hsourcevec,htargetvec] at hnat
  exact hnat

#print axioms original_actual_tensor_first_step_time_naturality_at_native_vectors
run_cmd Lean.logInfo "AGY30:ALL_FINITE_RANK_NATIVE_FIRST_COVARIANT_TENSOR_TIME_NATURALITY_AT_ARBITRARY_NATIVE_VECTORS_WITH_ALL_GLOBAL_TESTS_AND_LC_RELATIONS_SUPPLIED_NOT_ALL_ITERATED_JETS_OR_FULL_AXIS_CORE_TRANSPORT_NOT_PASS"
end OriginalActualTensorFirstStepAtNativeVectors

section OriginalActualAllIteratedNativeTensorTimeTransport

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
/-- Actual first-tensor naturality propagates through the existing original
smoothJetTensor recursion, in every finite order, as an equality of native
tensor germs. No higher-jet transport is supplied as an assumption. -/
theorem original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (side : Bool) (region : Set (ASDGeometry.Complement G)),
      IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (a : ℝ) (ha : 0 ≤ a)
      (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      f.source = region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0)
      (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1)
      (q : ASDGeometry.Complement G), q ∈ region →
      (∀ᶠ y in 𝓝 q, T0 y = originalActualAdjointTensorPullback E J side f T1 y) →
    ∀ k : ℕ, ∀ᶠ y in 𝓝 q,
      AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T0 hT0 k y =
        originalActualAdjointTensorPullback E J side f
          (AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T1 hT1 k) y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g side region hregion hread a ha f hsource hf hfi hmetric hforward p T0 T1 hT0 hT1 q hq hT k
  have hvalues (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk))
      (hzsource : ASDGeometry.endPoint G side z hz ∈ f.source) :=
    hforward z ((original_actual_end_region_membership_reads_exact_time G side region hread z hz).mp
      (by rw [← hsource]; exact hzsource)) hz
  have hiNear (y : ASDGeometry.Complement G) (hy : y ∈ region) :
      ∀ᶠ x in 𝓝 y, (originalActualAdjointEndCoefficientLinear E side x).IsInvertible := by
    filter_upwards [hregion.mem_nhds hy] with x hx
    obtain ⟨z,hz,htz,hzx⟩ := (hread x).mp hx
    rw [← hzx]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz
  induction k with
  | zero => simpa only [AdjointHigherCovariantJets.smoothJetTensor_zero] using hT
  | succ k ih =>
    let U0 := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T0 hT0 k
    let U1 := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T1 hT1 k
    have hU0 := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A.val.val D T0 hT0 k
    have hU1 := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A.val.val D T1 hT1 k
    have hNested := Filter.Eventually.eventually_nhds ih
    filter_upwards [hNested,hregion.mem_nhds hq] with y hy hyregion
    obtain ⟨z,hz,htz,hzy⟩ := (hread y).mp hyregion
    have hzsource : ASDGeometry.endPoint G side z hz ∈ f.source := by
      rw [hsource,hzy]
      exact hyregion
    have hfirst := original_actual_tensor_first_step_time_naturality_at_native_vectors E J B A hA D
      g side a ha f hf hfi hmetric hvalues U0 U1 hU0 hU1 z htz hz hzsource
      (by simpa only [hzy] using hiNear y hyregion) (by simpa only [hzy] using hy)
    rw [hzy] at hfirst
    have hiy := Filter.Eventually.self_of_nhds (x := y) (hiNear y hyregion)
    apply ContinuousMultilinearMap.ext
    intro v
    change AdjointFirstCovariantTensor.firstTensor E J g D.val U0 hU0 y v =
      originalActualAdjointTensorPullback E J side f
        (fun x => AdjointFirstCovariantTensor.firstTensor E J g D.val U1 hU1 x) y v
    rw [original_actual_adjoint_tensor_pullback_full_value]
    exact (hiy.inverse_apply_eq.mpr (hfirst v)).symm

#print axioms original_actual_end_time_map_preserves_all_native_tensor_jet_germs
run_cmd Lean.logInfo "AGY30:EVERY_FINITE_ORIGINAL_NATIVE_SMOOTHJETTENSOR_ORDER_IS_ACTUALLY_TIME_TRANSPORTED_BY_PROVED_FIRST_STEP_INDUCTION_NOT_AN_ASSUMED_HIGHER_JET_SUPPLIER_NOT_ORBIFOLD_CORE_L2_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualAllIteratedNativeTensorTimeTransport

section SameOriginalRawAllNativeTensorTimePullbackSupplier

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
/-- The same original Raw supplies the genuine time isometry and, for every
smooth native tensor and original end point, an actual globally smooth
pullback with every finite original jet value transported exactly. -/
theorem same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
        f.source = region ∧ Set.MapsTo f region region ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
        (∀ q ∈ region, ∀ u v : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint S.completion side z hz) =
            ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) ∧
        ∀ {p : ℕ} (T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
          (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1)
          (q : ASDGeometry.Complement S.completion), q ∈ region →
        ∃ (T0 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
          (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0),
          (∀ k : ℕ, ∀ᶠ y in 𝓝 q,
            AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T0 hT0 k y =
            originalActualAdjointTensorPullback S.bundle S.adjoint side f
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint T1 hT1 k) y) ∧
          ∀ (k : ℕ) (v : Fin (CovariantSobolev.tensorRank p k) → TangentSpace (𝓡 4) q),
            originalActualAdjointEndCoefficient S.bundle side (f q)
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T1 k (f q)
                (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) =
            originalActualAdjointEndCoefficient S.bundle side q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T0 k q v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  classical
  intro side region hregion hread p0 hp0 a ha
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hback⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry S.completion ν S.metricData hS.metric
      side region hregion hread p0 hp0 a ha
  have hmetric' (q : ASDGeometry.Complement S.completion) (hq : q ∈ f.source) :=
    hmetric q (by rw [← hsource]; exact hq)
  refine ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,?_⟩
  intro p T1 hT1 q hq
  obtain ⟨b,hb,hbregion⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hregion.mem_nhds hq)
  let T0 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p :=
    fun y => b y • originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y
  have hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0 :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle S.adjoint side region hregion hread
      f hsource hmap hf hfi b b.contMDiff hbregion T1 hT1
  have hnear : ∀ᶠ y in 𝓝 q, T0 y = originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y := by
    filter_upwards [b.eventuallyEq_one] with y hy
    change b y = (1 : ℝ) at hy
    change b y • _ = _
    rw [hy]
    exact one_smul ℝ (originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y)
  have hGerms := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
    side region hregion hread a ha f hsource hf hfi hmetric' hforward T0 T1 hT0 hT1 q hq hnear
  refine ⟨T0,hT0,hGerms,?_⟩
  intro k v
  have hTJet := Filter.Eventually.self_of_nhds (x := q) (hGerms k)
  have hiq : (originalActualAdjointEndCoefficientLinear S.bundle side q).IsInvertible := by
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hq
    rw [← hzq]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle side z hz
  have hvalue := original_actual_tensor_pullback_coefficient_at_vectors S.bundle S.adjoint side f
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T0 hT0 k)
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T1 hT1 k) q hiq hTJet v
      (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) (fun _ => rfl)
  have hzero := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T0 hT0 k q) v
  have hone := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T1 hT1 k (f q))
      (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))
  exact (congrArg (originalActualAdjointEndCoefficient S.bundle side (f q)) hone).symm.trans
    (hvalue.trans (congrArg (originalActualAdjointEndCoefficient S.bundle side q) hzero))

#print axioms same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_ACTUALLY_SUPPLIES_TIME_ISOMETRY_AND_GLOBAL_SMOOTH_TENSOR_PULLBACK_WITH_EVERY_FINITE_ORIGINAL_JETAT_VALUE_NOT_HIGHER_JET_SUPPLIER_ASSUMPTION_NOT_ORBIFOLD_CORE_L2_OR_GLOBAL_H4_NOT_PASS"
end SameOriginalRawAllNativeTensorTimePullbackSupplier

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
