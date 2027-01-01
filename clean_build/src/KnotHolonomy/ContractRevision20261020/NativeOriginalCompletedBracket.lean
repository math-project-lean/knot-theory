import KnotHolonomy.ContractRevision20261020.NativeOriginalBracketPhysicalLimit
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOutputIdentification
import KnotHolonomy.ContractRevision20261020.PositiveWeightOriginalPhysicalAlgebra

/-! The actual original completed-jet bracket has one and only one
output, and its norm bound belongs to that same output. Any actual
unweighted physical representatives give the same bracket representative.
No maximal-domain equality or replacement Sobolev carrier is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCompletedBracket
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalBracketPhysicalLimit
open NativeOriginalCanonicalWeakFamily NativeOriginalCoreWeakAdmission

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCompletedBracketMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
/-- The literal original closure already has proved zero-jet faithfulness.
Thus one physical tensor cannot represent different completed jet arrays. -/
theorem originalUnweightedPhysical_injective (p k : ℕ)
    (u v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (hu : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a)
    (hv : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v a) : u = v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume p k
  apply Lp.ext
  filter_upwards [hu,hv] with q huq hvq
  change ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q =
    (1 : ℝ) • ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k u q at huq
  change ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q =
    (1 : ℝ) • ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k v q at hvq
  simpa only [one_smul] using huq.symm.trans hvq

/-- A.e. congruence acts on the physical tensor of the same completion
element, without a new choice of its higher derivatives. -/
theorem originalPhysical_congr (p k : ℕ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (a b : ASDAdjoint.CovariantTensor S.bundle p)
    (hu : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k phi u a)
    (hab : ∀ᵐ q ∂S.measure, a q = b q) :
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k phi u b := by
  filter_upwards [hu,hab] with q huq habq
  exact (nativeOutputTensorCoefficient_congr_at S.bundle S.adjoint S.metricData.metric
    a b q habq).symm.trans huq

/-- The same completed bracket works for ANY representatives of its two
same original inputs, since the canonical representatives agree a.e. -/
theorem originalBracket_physical_of_representatives (p r k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (b : ASDAdjoint.CovariantTensor S.bundle r)
    (ha : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a)
    (hb : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b)
    (hw : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle
          ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u).val 0)
          ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v).val 0))) :
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle a b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply originalPhysical_congr S (p+r) k (fun _ => 1) w _ _ hw
  have hA := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u a ha
  have hB := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v b hb
  filter_upwards [hA,hB] with q hAq hBq
  unfold nativeTensorCommutator
  rw [← hAq,← hBq]

include hS in
/-- A uniform estimate and physical realization concern ONE actual
completed output for every pair of input elements and physical representatives. -/
theorem originalCompletedBracket_exists_bound (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (v : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1))
        (a : ASDAdjoint.CovariantTensor S.bundle p)
        (b : ASDAdjoint.CovariantTensor S.bundle r),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a →
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b →
        ∃ w : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k,
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
              (nativeTensorCommutator S.bundle a b) ∧
          ‖w.val‖ₑ ≤ C*‖u.val‖ₑ*‖v.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,h⟩ := originalSobolevTensorCommutator_exists S hS p r k hk
  refine ⟨C,hC,?_⟩
  intro u v a b ha hb
  obtain ⟨w,hw,hbound⟩ := h u v
  exact ⟨w,originalBracket_physical_of_representatives S hS p r k u v w a b ha hb hw,hbound⟩

include hS in
theorem originalCompletedBracket_unique (p r k : ℕ)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (b : ASDAdjoint.CovariantTensor S.bundle r)
    (w w' : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (hw : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle a b))
    (hw' : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w'
        (nativeTensorCommutator S.bundle a b)) : w = w' :=
  originalUnweightedPhysical_injective S hS (p+r) k w w'
    (nativeTensorCommutator S.bundle a b) hw hw'

end KnotHolonomy.ContractRevision20261020.NativeOriginalCompletedBracket
