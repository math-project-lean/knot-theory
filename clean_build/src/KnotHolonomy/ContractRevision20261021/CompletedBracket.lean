import KnotHolonomy.ContractRevision20261021.BracketPhysicalLimit
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-! SOURCE-ONLY E21 DRAFT. One actual output satisfies the global bound
and represents the physical commutator for every representative of the SAME
two inputs. Zero-jet faithfulness identifies the same whole-jet output.
No maximal-weak/core-density equality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedBracket
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.BracketPhysicalLimit
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
export KnotHolonomy.ContractRevision20261021.FaithfulCompletion
  (originalUnweightedPhysical_injective originalPhysical_congr)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCompletedBracketMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- The same completed bracket works for ANY representatives of its two
same original inputs, since the canonical representatives agree a.e. -/
theorem originalBracket_physical_of_representatives (p r k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1))
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (b : ASDAdjoint.CovariantTensor S.bundle r)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a)
    (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b)
    (hw : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle
          ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u).val 0)
          ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint hS.volume r (k+1) v).val 0))) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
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
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1))
        (a : ASDAdjoint.CovariantTensor S.bundle p)
        (b : ASDAdjoint.CovariantTensor S.bundle r),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a →
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1) (fun _ => 1) v b →
        ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint (p+r) k,
          KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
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
    (w w' : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k)
    (hw : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w
        (nativeTensorCommutator S.bundle a b))
    (hw' : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k (fun _ => 1) w'
        (nativeTensorCommutator S.bundle a b)) : w = w' :=
  originalUnweightedPhysical_injective S hS (p+r) k w w'
    (nativeTensorCommutator S.bundle a b) hw hw'

#print axioms originalBracket_physical_of_representatives
#print axioms originalCompletedBracket_exists_bound
#print axioms originalCompletedBracket_unique
end KnotHolonomy.ContractRevision20261021.CompletedBracket
