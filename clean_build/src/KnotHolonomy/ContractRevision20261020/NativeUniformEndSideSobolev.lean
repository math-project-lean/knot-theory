import KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalAmbientSobolev
import KnotHolonomy.ContractRevision20261020.NativeTranslatedOrdinaryAmbientSobolev
import KnotHolonomy.ContractRevision20261020.NativeTranslatedSlabGluing

/-! One actual side has a uniform L4 energy constant on every tail slab.
The constant is selected from a finite cover of its original ambient
[2,3] slab. The exact original translations carry that fixed cover to
all n≥2, with support energy inside the original enlarged n slab. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeUniformEndSideSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeCovariantCalculus NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTimeSlabCover NativeEndTranslationSlabs NativeTranslatedSlabGluing
open NativeTranslatedNormalAmbientSobolev NativeTranslatedOrdinaryAmbientSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeUniformEndSideMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeUniformEndSideBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem nativeActualEndSide_slab_energy_uniform_with_anchor
    (side : Bool) (anchor : endSource (G := S.completion) side) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (n : ℕ), 2 ≤ n →
      (∫⁻ q in {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ C *
      (∫⁻ q in actualExpandedTimeSlab S.completion n,
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let α := Σ r : ℕ, {T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r //
    SmoothTensor ASDAdjoint.AdjointModel T}
  let I := {n : ℕ // 2 ≤ n}
  let translate (n : I) := nativePhysicalEndTranslation S.completion side anchor
    ((n.val : ℝ)-2) (nativeTailTranslationAmount_nonneg n.val n.property)
  let f (a : α) (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) a.2.val q‖ₑ ^ (4 : ℕ)
  let energy (n : I) (a : α) : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n.val,
    (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) a.2.val q‖ₑ ^ (2 : ℕ) +
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a.2.val a.2.property) q‖ₑ ^ (2 : ℕ)) ∂S.measure
  let A : Set (Completion.Ambient d) :=
    actualEndOpen S.completion side ∩ actualAttachedTime d ⁻¹' Ioo (1 : ℝ) 4
  have hA : IsOpen A := (actualEndOpen S.completion side).isOpen.inter
    (isOpen_Ioo.preimage (actualAttachedTime_continuous d))
  have hAend : A ⊆ actualEndOpen S.completion side := inter_subset_left
  have hAtime : ∀ y ∈ A, 1 < actualAttachedTime d y := fun _ hy => hy.2.1
  have houter (n : I) : translate n ''
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A) ⊆
        actualExpandedTimeSlab S.completion n.val := by
    have hsub : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A ⊆
        nativePhysicalEndTimeSlab S.completion side 1 4 := by
      intro q hq
      exact ⟨hq.1,hq.2.1.le,hq.2.2.le⟩
    exact (image_mono hsub).trans (nativePhysicalEndTranslation_baseline_expanded_image_subset
      S.completion side anchor n.val n.property)
  have hlocal : ∀ p ∈ nativeAmbientEndTimeSlab S.completion side 2 3,
      ∃ (V : Set (Completion.Ambient d)) (C : ℝ≥0∞),
        IsOpen V ∧ p ∈ V ∧ C < ⊤ ∧ ∀ (n : I) (a : α),
          (∫⁻ q in translate n ''
            ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V),
            f a q ∂S.measure) ≤ C * (energy n a) ^ (2 : ℕ) := by
    intro p hp
    have hpA : p ∈ A := by
      refine ⟨hp.1,?_,?_⟩ <;> linarith [hp.2.1,hp.2.2]
    by_cases hsurface : p ∈ range (Completion.surfaceMap d)
    · obtain ⟨s,rfl⟩ := hsurface
      have hpchart : Completion.surfaceMap d s ∈ (S.atlas.charts s).chart.chart.target := by
        rw [hS.atlasReduction.1 s]
        exact hS.metric.2.1.1 s
      obtain ⟨V,C,hV,hpV,hC,hbound⟩ := nativeTranslatedNormalTensor_ambient_patch S hS
        side anchor (endSourcePoint (G := S.completion) side anchor) s
        (Completion.surfaceMap d s) hpchart A hA hpA hAend hAtime
      refine ⟨V,C,hV,hpV,hC,?_⟩
      intro n a
      exact (hbound a.1 a.2.val a.2.property ((n.val : ℝ)-2)
        (nativeTailTranslationAmount_nonneg n.val n.property)).trans
          (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left (lintegral_mono_set (houter n))) C)
    · let q : ASDGeometry.Complement S.completion := ⟨p,hsurface⟩
      obtain ⟨V,C,hV,hpV,hC,hbound⟩ := nativeTranslatedOrdinaryTensor_ambient_patch S hS
        side anchor q A hA hpA hAend hAtime
      refine ⟨V,C,hV,hpV,hC,?_⟩
      intro n a
      exact (hbound a.1 a.2.val a.2.property ((n.val : ℝ)-2)
        (nativeTailTranslationAmount_nonneg n.val n.property)).trans
          (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left (lintegral_mono_set (houter n))) C)
  obtain ⟨C,hC,hbound⟩ := nativeCompact_translated_patch_integral_bound S.measure
    (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d)
    (nativeAmbientEndTimeSlab S.completion side 2 3)
    (nativeAmbientEndTimeSlab_isCompact S.completion side 2 3 (by norm_num))
    (nativePhysicalEndTimeSlab S.completion side 2 3)
    (nativePhysicalEndTimeSlab_val_image_subset S.completion side 2 3)
    (fun n : I => (translate n : ASDGeometry.Complement S.completion →
      ASDGeometry.Complement S.completion)) f energy hlocal
  refine ⟨C,hC,?_⟩
  intro r T hT n hn
  have h := hbound ⟨n,hn⟩ ⟨r,⟨T,hT⟩⟩
  dsimp only [translate,f,energy] at h
  rwa [nativePhysicalEndTranslation_baseline_slab_image] at h

include hS in
/-- A possibly empty original end needs no nonemptiness premise. If it
contains a physical point, one anchor is chosen once before all slabs. -/
theorem nativeActualEndSide_slab_energy_uniform (side : Bool) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (n : ℕ), 2 ≤ n →
      (∫⁻ q in {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ C *
      (∫⁻ q in actualExpandedTimeSlab S.completion n,
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  by_cases hn : Nonempty (endSource (G := S.completion) side)
  · obtain ⟨anchor⟩ := hn
    exact nativeActualEndSide_slab_energy_uniform_with_anchor S hS side anchor
  · have hempty (n : ℕ) : {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨p,hp⟩ := hq.1
      have hoff : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
        rw [hp]
        exact q.property
      exact hn ⟨⟨p,hoff⟩⟩
    refine ⟨0,by simp,?_⟩
    intro r T hT n hnat
    rw [hempty n]
    simp

end KnotHolonomy.ContractRevision20261020.NativeUniformEndSideSobolev
