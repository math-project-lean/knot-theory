import KnotHolonomy.ContractRevision20261020.NativeOriginalBracketSequenceLimit
import KnotHolonomy.ContractRevision20261020.NativeContinuousProductLimit

/-! Identification of the SAME whole-jet bracket limit. Three literal
zero-jet L2 limits share one subsequence; the already proved fixed actual
coefficient commutator formula identifies the physical tensor. The SAME
original Sobolev element carries both this equality and the global bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalBracketPhysicalLimit
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalCoreBracket NativeOriginalBracketSequenceLimit
open NativeContinuousProductLimit NativeOriginalCoreGraphSequence
open NativeOriginalCanonicalWeakFamily NativeOriginalCanonicalChartSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalBracketPhysicalLimitMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalBracket_sequence_zero_coefficient (p r k : ℕ) (hk : 2 ≤ k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (ha : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 u.val))
    (hb : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n)) atTop (𝓝 v.val))
    (hw : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k
        (originalCoreTensorCommutator S hS p r k hk (a n) (b n))) atTop (𝓝 w.val)) :
    ∀ᵐ q ∂S.measure, w.val 0 q =
      nativeTensorCoefficientCommutator ASDDomains.coefficientBasis p r (u.val 0 q) (v.val 0 q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let c := fun n => originalCoreTensorCommutator S hS p r k hk (a n) (b n)
  have ha0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint p k a u.val ha 0
  have hb0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint r (k+1) b v.val hb 0
  have hc0 := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint (p+r) k c w.val hw 0
  apply nativeContinuousProduct_of_L2_limits S.measure
    (nativeTensorCoefficientCommutator ASDDomains.coefficientBasis p r)
    (nativeTensorCoefficientCommutator_continuous ASDDomains.coefficientBasis p r)
    (fun n => weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val 0)
    (fun n => weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val 0)
    (fun n => weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (c n).val.val 0)
    (u.val 0) (v.val 0) (w.val 0) ha0 hb0 hc0
  intro n
  apply Eventually.of_forall
  intro q
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint,
    nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint,
    nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint]
  exact nativeTensorCommutator_coefficient_formula S.bundle S.adjoint S.metricData.metric
    (a n).val.val (b n).val.val q

theorem originalBracket_sequence_physical (p r k : ℕ) (hk : 2 ≤ k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (ha : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 u.val))
    (hb : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (b n)) atTop (𝓝 v.val))
    (hw : Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k
        (originalCoreTensorCommutator S hS p r k hk (a n) (b n))) atTop (𝓝 w.val)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let A := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
    let B := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle (A.val 0) (B.val 0)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let A := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
  let B := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v
  have hA : ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (A.val 0) =
      (u.val 0 : ASDGeometry.Complement S.completion → _) :=
    originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u 0
  have hB : ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (B.val 0) =
      (v.val 0 : ASDGeometry.Complement S.completion → _) :=
    originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v 0
  have h := originalBracket_sequence_zero_coefficient S hS p r k hk u v w a b ha hb hw
  filter_upwards [h] with q hq
  change ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorCommutator S.bundle (A.val 0) (B.val 0)) q = (1 : ℝ) • w.val 0 q
  rw [one_smul,nativeTensorCommutator_coefficient_formula,hA,hB]
  exact hq.symm

include hS in
theorem originalSobolevTensorCommutator_exists (p r k : ℕ) (hk : 2 ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
        let A := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
        let B := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v
        ∃ w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k,
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
              (nativeTensorCommutator S.bundle (A.val 0) (B.val 0)) ∧
          ‖w.val‖ₑ ≤ C*‖u.val‖ₑ*‖v.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalCoreTensorCommutator_sequence_limit_norm_bound S hS p r k hk
  refine ⟨C,hC,?_⟩
  intro u v
  dsimp only
  obtain ⟨a,ha⟩ := originalSobolev_core_sequence S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k u
  obtain ⟨b,hb⟩ := originalSobolev_core_sequence S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint r (k+1) v
  obtain ⟨w,hw,hnorm⟩ := hbound u v a b ha hb
  exact ⟨w,originalBracket_sequence_physical S hS p r k hk u v w a b ha hb hw,hnorm⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalBracketPhysicalLimit
