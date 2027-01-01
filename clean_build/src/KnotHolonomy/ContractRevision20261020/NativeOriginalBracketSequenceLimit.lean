import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracketAlgebra
import KnotHolonomy.ContractRevision20261020.NativeBilinearSequenceLimit
import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartEstimates

/-! The SAME paired original core sequence converges after the literal
native tensor bracket is taken. The limit belongs to the original target
Sobolev closure because every member is a genuine original orbifold core.
The whole original jet norm bound passes to this SAME limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalBracketSequenceLimit
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalCoreBracket NativeOriginalCoreBracketAlgebra
open NativeBilinearSequenceLimit NativeOriginalCanonicalChartSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalBracketSequenceLimitMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreTensorCommutator_sequence_limit (p r k : ℕ) (hk : 2 ≤ k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (ha : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 u.val))
    (hb : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n)) atTop (𝓝 v.val)) :
    ∃ w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k,
      Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k
          (originalCoreTensorCommutator S hS p r k hk (a n) (b n))) atTop (𝓝 w.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalCoreTensorCommutator_difference_norm_bound S hS p r k hk
  let output := fun n => originalCoreTensorCommutator S hS p r k hk (a n) (b n)
  let seq : ℕ → ASDDomains.JetSpace S.measure (p+r) k := fun n =>
    ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (output n)
  have hc : CauchySeq seq := nativeBilinearSequence_cauchy
    (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a n))
    (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n))
    seq u.val v.val ha hb C hC (fun n m => hbound (a n) (a m) (b n) (b m))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : w ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k := by
    change w ∈ closure (range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k))
    apply isClosed_closure.mem_of_tendsto hw
    exact Eventually.of_forall (fun n => subset_closure (mem_range_self (output n)))
  exact ⟨⟨w,hmem⟩,hw⟩

include hS in
theorem originalCoreTensorCommutator_sequence_limit_norm_bound (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1))
        (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
        Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 u.val) →
        Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n)) atTop (𝓝 v.val) →
        ∃ w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k,
          Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k
              (originalCoreTensorCommutator S hS p r k hk (a n) (b n))) atTop (𝓝 w.val) ∧
          ‖w.val‖ₑ ≤ C*‖u.val‖ₑ*‖v.val‖ₑ := by
  obtain ⟨C,hC,hbound⟩ := originalCoreTensorCommutator_jetMap_norm_bound S hS p r k hk
  refine ⟨C,hC,?_⟩
  intro u v a b ha hb
  obtain ⟨w,hw⟩ := originalCoreTensorCommutator_sequence_limit S hS p r k hk u v a b ha hb
  refine ⟨w,hw,?_⟩
  exact nativeBilinearSequence_limit_norm
    (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a n))
    (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n))
    (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k
        (originalCoreTensorCommutator S hS p r k hk (a n) (b n)))
    u.val v.val w.val ha hb hw C hC (fun n => hbound (a n) (b n))

end KnotHolonomy.ContractRevision20261020.NativeOriginalBracketSequenceLimit
