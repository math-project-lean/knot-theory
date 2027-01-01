import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAmbientSobolev
import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover

/-! Actual surface points of the original time slab have uniform normal
patch energy bounds with the entire right-hand energy inside the same
expanded slab. The original orbifold core supplies the exact smooth
tensor and its single actual covering witness; no analytic input is
added to that core. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalSlabPatch
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeNormalCoverAmbientSobolev NativeTimeSlabCover PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualOrbifoldTensor_normal_slab_patch (s : Completion.Surface d) (r n : ℕ)
    (ht : actualAttachedTime d (Completion.surfaceMap d s) ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ (V : Set (Completion.Ambient d)) (L : ℝ≥0∞),
      IsOpen V ∧ Completion.surfaceMap d s ∈ V ∧ L < ⊤ ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle r) (hT : SmoothTensor ASDAdjoint.AdjointModel T),
        ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) r T →
        (∫⁻ q in Subtype.val ⁻¹' V ∩ actualTimeSlab S.completion n,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ^4 ∂S.measure) ≤ L *
        (∫⁻ q in actualExpandedTimeSlab S.completion n,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ^2 +
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  by_cases hnonempty : Nonempty (ASDGeometry.Complement S.completion)
  · obtain ⟨q₀⟩ := hnonempty
    let A : Set (Completion.Ambient d) :=
      actualAttachedTime d ⁻¹' Ioo ((n : ℝ)-1) ((n : ℝ)+2)
    have hA : IsOpen A := isOpen_Ioo.preimage (actualAttachedTime_continuous d)
    have hpA : Completion.surfaceMap d s ∈ A := by
      change (n : ℝ)-1 < actualAttachedTime d (Completion.surfaceMap d s) ∧
        actualAttachedTime d (Completion.surfaceMap d s) < (n : ℝ)+2
      constructor <;> linarith [ht.1,ht.2]
    have hAx : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A ⊆
        actualExpandedTimeSlab S.completion n := fun _ h => ⟨h.1.le,h.2.le⟩
    have hpchart : Completion.surfaceMap d s ∈ (S.atlas.charts s).chart.chart.target := by
      rw [hS.atlasReduction.1 s]
      exact hS.metric.2.1.1 s
    obtain ⟨V,hV,hpV,L,hL,hbound⟩ := actualOrbifoldTensor_ambient_normal_energy S hS q₀ s
      (Completion.surfaceMap d s) hpchart A hA hpA
    refine ⟨V,L,hV,hpV,hL,?_⟩
    intro T hT hOrb
    exact ((lintegral_mono_set inter_subset_left).trans (hbound r T hT hOrb)).trans
      (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left (lintegral_mono_set hAx)) L)
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hnonempty
    refine ⟨univ,0,isOpen_univ,mem_univ _,by simp,?_⟩
    intro T hT hOrb
    simp only [lintegral_of_isEmpty,zero_mul,le_refl]

include hS in
/-- The exact original OrbifoldCore is admitted without new smoothness,
cover-extension, norm-measurability, or first-derivative assumptions. -/
theorem originalOrbifoldCore_normal_slab_patch (s : Completion.Surface d) (r k n : ℕ)
    (ht : actualAttachedTime d (Completion.surfaceMap d s) ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ (V : Set (Completion.Ambient d)) (L : ℝ≥0∞),
      IsOpen V ∧ Completion.surfaceMap d s ∈ V ∧ L < ⊤ ∧
      ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k,
        (∫⁻ q in Subtype.val ⁻¹' V ∩ actualTimeSlab S.completion n,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) a.val.val q‖ₑ^4 ∂S.measure) ≤ L *
        (∫⁻ q in actualExpandedTimeSlab S.completion n,
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) a.val.val q‖ₑ^2 +
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val a.val.val a.val.property.1) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨V,L,hV,hpV,hL,hbound⟩ := actualOrbifoldTensor_normal_slab_patch S hS s r n ht
  exact ⟨V,L,hV,hpV,hL,fun a => hbound a.val.val a.val.property.1 (a.property s)⟩

#print axioms actualOrbifoldTensor_normal_slab_patch
#print axioms originalOrbifoldCore_normal_slab_patch

end KnotHolonomy.ContractRevision20261020.NativeNormalSlabPatch
