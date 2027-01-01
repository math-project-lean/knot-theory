import KnotHolonomy.ContractRevision20261021.CompletedBracket

/-! SOURCE-ONLY E21 DRAFT. Every actual rough background yields a bounded
linear commutator from the same higher-order E21 whole-jet completion to the
same lower-order E21 completion. Its value is the actual fiber commutator for
all representatives. This is the lower-order term, not the full Fredholm proof. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CompletedBracket
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.CoreSubmodules

private theorem actualProduct_add_right {T W : Type*}
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b c : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    actualBilinearTensorProduct B a (b+c) =
      actualBilinearTensorProduct B a b + actualBilinearTensorProduct B a c := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [actualBilinearTensorProduct_apply,
    ContinuousMultilinearMap.add_apply,map_add]

private theorem actualProduct_smul_right {T W : Type*}
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) (c : ℝ) :
    actualBilinearTensorProduct B a (c • b) =
      c • actualBilinearTensorProduct B a b := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [actualBilinearTensorProduct_apply,
    ContinuousMultilinearMap.smul_apply,map_smul]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalBracketLinearMapMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- The carrier equals `KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev` by reduction. Only its already
proved original submodule structure is exposed here. -/
abbrev OriginalTensorSobolevModule (p k : ℕ) :=
  ↥(revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k)

theorem originalTensorBracket_add_right {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (b c : ASDAdjoint.CovariantTensor S.bundle r) :
    nativeTensorCommutator S.bundle a (fun q => b q+c q) =
      fun q => nativeTensorCommutator S.bundle a b q +
        nativeTensorCommutator S.bundle a c q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  exact actualProduct_add_right _ (a q) (b q) (c q)

theorem originalTensorBracket_smul_right {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (b : ASDAdjoint.CovariantTensor S.bundle r) (c : ℝ) :
    nativeTensorCommutator S.bundle a (fun q => c • b q) =
      fun q => c • nativeTensorCommutator S.bundle a b q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  exact actualProduct_smul_right _ (a q) (b q) c

include hS in
/-- One uniform bilinear norm constant supplies a bounded linear map for
each original rough background. Its physical output is the literal fiber
commutator for every actual representative of the same second input. -/
theorem originalCompletedBracket_boundedLinear_right (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : OriginalTensorSobolevModule S p k)
        (a : ASDAdjoint.CovariantTensor S.bundle p),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a →
        ∃ L : OriginalTensorSobolevModule S r (k+1) →L[ℝ]
            OriginalTensorSobolevModule S (p+r) k,
          (∀ (v : OriginalTensorSobolevModule S r (k+1))
            (b : ASDAdjoint.CovariantTensor S.bundle r),
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b →
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) (L v)
                (nativeTensorCommutator S.bundle a b)) ∧
          ∀ v, ‖L v‖ ≤ C*‖u‖*‖v‖ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,h⟩ := originalCompletedBracket_exists_bound S hS p r k hk
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro u a ha
  let B : OriginalTensorSobolevModule S r (k+1) → ASDAdjoint.CovariantTensor S.bundle r :=
    fun v => (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v).val 0
  have hB (v : OriginalTensorSobolevModule S r (k+1)) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v (B v) :=
    originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v
  have hex (v : OriginalTensorSobolevModule S r (k+1)) :
      ∃ w : OriginalTensorSobolevModule S (p+r) k,
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
            (nativeTensorCommutator S.bundle a (B v)) ∧
        ‖w.val‖ₑ ≤ C*‖u.val‖ₑ*‖v.val‖ₑ := h u v a (B v) ha (hB v)
  choose W hW hnorm using hex
  have hWphysical (v : OriginalTensorSobolevModule S r (k+1))
      (b : ASDAdjoint.CovariantTensor S.bundle r)
      (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b) :
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) (W v)
          (nativeTensorCommutator S.bundle a b) := by
    apply originalPhysical_congr S (p+r) k (fun _ => 1) (W v) _ _ (hW v)
    have hbc := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      r (k+1) v b hb
    filter_upwards [hbc] with q hq
    change actualBilinearTensorProduct _ (a q) (B v q) =
      actualBilinearTensorProduct _ (a q) (b q)
    change b q = B v q at hq
    rw [hq]
  have hadd (v v' : OriginalTensorSobolevModule S r (k+1)) :
      W (v+v') = W v+W v' := by
    have hi := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1)
      v v' (B v) (B v') (hB v) (hB v')
    have ho := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1)
      (W v) (W v') (nativeTensorCommutator S.bundle a (B v))
      (nativeTensorCommutator S.bundle a (B v')) (hW v) (hW v')
    apply originalUnweightedPhysical_injective S hS (p+r) k
      (W (v+v')) (W v+W v') (nativeTensorCommutator S.bundle a (fun q => B v q+B v' q))
      (hWphysical (v+v') _ hi)
    rw [originalTensorBracket_add_right]
    exact ho
  have hsmul (c : ℝ) (v : OriginalTensorSobolevModule S r (k+1)) :
      W (c • v) = c • W v := by
    have hi := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) c v (B v) (hB v)
    have ho := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) c (W v)
      (nativeTensorCommutator S.bundle a (B v)) (hW v)
    apply originalUnweightedPhysical_injective S hS (p+r) k
      (W (c • v)) (c • W v) (nativeTensorCommutator S.bundle a (fun q => c • B v q))
      (hWphysical (c • v) _ hi)
    rw [originalTensorBracket_smul_right]
    exact ho
  let f : OriginalTensorSobolevModule S r (k+1) →ₗ[ℝ]
      OriginalTensorSobolevModule S (p+r) k :=
    { toFun := W
      map_add' := hadd
      map_smul' := hsmul }
  have hreal (v : OriginalTensorSobolevModule S r (k+1)) :
      ‖f v‖ ≤ (C.toReal*‖u‖)*‖v‖ := by
    change ‖(W v).val‖ ≤ (C.toReal*‖u.val‖)*‖v.val‖
    have hfinite : C*‖u.val‖ₑ*‖v.val‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne enorm_ne_top) enorm_ne_top
    have hr := ENNReal.toReal_mono hfinite (hnorm v)
    simpa only [ENNReal.toReal_mul,toReal_enorm] using hr
  exact ⟨f.mkContinuous (C.toReal*‖u‖) hreal,hWphysical,hreal⟩

#print axioms originalTensorBracket_add_right
#print axioms originalTensorBracket_smul_right
#print axioms originalCompletedBracket_boundedLinear_right
end KnotHolonomy.ContractRevision20261021.BracketLinearMap
