import KnotHolonomy.ContractRevision20261020.NativeUniformTailSobolev
import KnotHolonomy.ContractRevision20261020.NativeNormalSlabPatch
import KnotHolonomy.ContractRevision20261020.NativeOrdinarySlabPatch

/-! The global H1-to-L4 estimate in every original tensor rank. The
tensor has its unchanged original orbifold lift; its actual zero and
first coefficient functions are the ones required by the original core.
No norm bound, weak derivative, or extra extension is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorGlobalSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeCovariantCalculus NativeTimeSlabCover NativeUniformTailSobolev
open NativeNormalSlabPatch NativeCompactSlabGluing NativeOriginalSlabSobolev NativeGlobalSobolevNormBound

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOrbifoldGlobalMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalOrbifoldTensor_fixed_slab_energy_bound (r n : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) S.measure →
      (∫⁻ q in actualTimeSlab S.completion n,
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ C *
      (∫⁻ q in actualExpandedTimeSlab S.completion n,
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let α := {a : {T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r //
      SmoothTensor ASDAdjoint.AdjointModel T} //
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r a.val ∧
    AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) a.val) S.measure ∧
    AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val a.val a.property))
      S.measure}
  let f (a : α) (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) a.val.val q‖ₑ ^ (4 : ℕ)
  let energy (a : α) : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n,
    (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) a.val.val q‖ₑ ^ (2 : ℕ) +
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a.val.val a.val.property) q‖ₑ ^ (2 : ℕ)) ∂S.measure
  have hlocal : ∀ p ∈ nativeTimeSlab (actualAttachedTime d) n,
      ∃ (V : Set (Completion.Ambient d)) (C : ℝ≥0∞), IsOpen V ∧ p ∈ V ∧ C < ⊤ ∧
        ∀ a : α, (∫⁻ q in Subtype.val ⁻¹' V ∩ actualTimeSlab S.completion n, f a q ∂S.measure) ≤
          C * (energy a) ^ (2 : ℕ) := by
    intro p hp
    by_cases hsurface : p ∈ range (Completion.surfaceMap d)
    · obtain ⟨s,rfl⟩ := hsurface
      obtain ⟨V,C,hV,hpV,hC,hbound⟩ := actualOrbifoldTensor_normal_slab_patch S hS s r n hp
      exact ⟨V,C,hV,hpV,hC,fun a => hbound a.val.val a.val.property (a.property.1 s)⟩
    · let q : ASDGeometry.Complement S.completion := ⟨p,hsurface⟩
      obtain ⟨V,C,hV,hpV,hC,hbound⟩ := nativeAdjointTensor_ordinary_slab_patch
        S.completion S.metricData.metric S.measure S.bundle S.adjoint ASDDomains.coefficientBasis
        hS.volume S.nativeAdjoint.val S.nativeAdjoint.property.1 q r n hp
      exact ⟨V,C,hV,hpV,hC,fun a => hbound a.val.val a.val.property a.property.2.1 a.property.2.2⟩
  obtain ⟨C,hC,hbound⟩ := actualTimeSlab_uniform_integral_bound S.completion S.measure n f energy hlocal
  refine ⟨C,hC,?_⟩
  intro T hT hOrb hzero hfirst
  exact hbound ⟨⟨T,hT⟩,hOrb,hzero,hfirst⟩

include hS in
theorem originalOrbifoldTensor_uniform_slab_energy_bound (r : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) S.measure →
      ∀ n : ℕ, (∫⁻ q in actualTimeSlab S.completion n,
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ C *
      (∫⁻ q in actualExpandedTimeSlab S.completion n,
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C0,hC0,h0⟩ := originalOrbifoldTensor_fixed_slab_energy_bound S hS r 0
  obtain ⟨C1,hC1,h1⟩ := originalOrbifoldTensor_fixed_slab_energy_bound S hS r 1
  obtain ⟨Ct,hCt,ht⟩ := nativeActualTail_slab_energy_uniform S hS
  refine ⟨C0+C1+Ct,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hC0,hC1⟩,hCt⟩,?_⟩
  intro T hT hOrb hzero hfirst n
  rcases n with _ | _ | n
  · exact (h0 T hT hOrb hzero hfirst).trans (_root_.mul_le_mul_left
      ((show C0 ≤ C0+C1 from le_self_add).trans le_self_add) _)
  · exact (h1 T hT hOrb hzero hfirst).trans (_root_.mul_le_mul_left
      ((show C1 ≤ C0+C1 from le_add_self).trans le_self_add) _)
  · exact (ht r T hT (n+2) (by omega)).trans (_root_.mul_le_mul_left
      (show Ct ≤ C0+C1+Ct from le_add_self) _)

include hS in
theorem originalOrbifoldTensor_global_L4_norm_bound (r : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) S.measure →
      AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) S.measure →
      eLpNorm (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T) 4 S.measure ≤ L *
      (eLpNorm (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T) 2 S.measure +
        eLpNorm (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalOrbifoldTensor_uniform_slab_energy_bound S hS r
  refine ⟨1+C+4,nativeGlobalSobolevConstant_lt_top C 4 hC (by norm_num),?_⟩
  intro T hT hOrb hzero hfirst
  exact nativeActualL4_norm_bound_of_slab_energy S.completion S.measure _ _ hzero hfirst C
    (hbound T hT hOrb hzero hfirst)

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorGlobalSobolev
