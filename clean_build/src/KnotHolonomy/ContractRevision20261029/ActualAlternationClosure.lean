import KnotHolonomy.ContractRevision20261021.CompletedReindex
import KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOperatorCoefficientBound

/-!
The literal exterior antisymmetrization of the original completed two-tensor
belongs to the closure of genuine alternating cores.  The SAME core sequence
supplies its membership, its physical representative, and its whole-jet bound.
This closes the codomain needed to apply the already constructed completed
Hodge operator.  No regularity or target-membership assumption is added.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreSubtraction
open KnotHolonomy.ContractRevision20261021.CoreReindex
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.ReindexSequenceLimit
open KnotHolonomy.ContractRevision20261021.CompletedReindex
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance actualAlternationMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Antisymmetrization keeps the prescribed core, with a literal alternating
form attached to its same underlying tensor. -/
def actualAlternatingCore (k : ℕ) (b : TwoFormCoreBase S k) : TwoFormCore S k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨originalBracketCoreSubtract S 2 k b
    (originalCoreTensorReindex S (Equiv.swap (0 : Fin 2) 1) k b),
    nativeTensorExteriorOutput S.bundle b.val.val, ?_⟩
  rw [originalBracketCoreSubtract_value, originalCoreTensorReindex_value]
  rfl

theorem actualAlternatingCore_jet (k : ℕ) (b : TwoFormCoreBase S k) :
    twoFormCoreJet S k (actualAlternatingCore S k b) =
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
        S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k b -
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
        S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k
        (originalCoreTensorReindex S (Equiv.swap (0 : Fin 2) 1) k b) :=
  originalBracketCoreSubtract_jetMap S 2 k b
    (originalCoreTensorReindex S (Equiv.swap (0 : Fin 2) 1) k b)

/-- The unchanged original whole-jet closure has an alternating output, not
merely an arbitrary completed rank-two tensor with an alternating zero jet. -/
theorem actualSobolevExterior_exists_twoForm_bound (k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k)
    (a : ASDAdjoint.CovariantTensor S.bundle 2)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1) u a) :
    ∃ v : TwoFormSobolev S k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k (fun _ => 1) (twoFormSobolevOriginal S k v)
        (fun q => (nativeTensorExteriorOutput S.bundle a q).toContinuousMultilinearMap) ∧
      ‖v.val‖ₑ ≤ (1 + ((k + 1 : ℕ) : ℝ≥0∞)) * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let e := Equiv.swap (0 : Fin 2) 1
  obtain ⟨b, hb⟩ := sobolev_core_sequence S 2 k u
  obtain ⟨w, hw, hnorm⟩ :=
    originalCoreTensorReindex_sequence_limit_bound S 2 2 e k u b hb
  have hwphys := originalReindex_sequence_physical S 2 2 e k u w b hb hw a ha
  have hmem : u.val - w.val ∈ twoFormSobolevSubmodule S k := by
    change u.val - w.val ∈ closure (Set.range (twoFormCoreJet S k))
    have hc : Tendsto (fun n => twoFormCoreJet S k
        (actualAlternatingCore S k (b n))) atTop (𝓝 (u.val - w.val)) := by
      simpa only [actualAlternatingCore_jet] using hb.sub hw
    apply isClosed_closure.mem_of_tendsto hc
    exact Eventually.of_forall
      (fun n => subset_closure (mem_range_self (actualAlternatingCore S k (b n))))
  let v : TwoFormSobolev S k := ⟨u.val - w.val, hmem⟩
  refine ⟨v, ?_, ?_⟩
  · have hv : KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k (twoFormSobolevOriginal S k v) =
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k u -
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k w := rfl
    change weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (a - nativeTensorReindex e a) =ᵐ[S.measure]
      (fun q => (1 : ℝ) • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k (twoFormSobolevOriginal S k v) q)
    rw [weightedTensor_sub, hv]
    filter_upwards [ha, hwphys, Lp.coeFn_sub
      (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k u)
      (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 2 k w)] with q haq hwq hq
    change weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a q -
      weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (nativeTensorReindex e a) q = _
    rw [haq, hwq, hq]
    simp only [one_smul, Pi.sub_apply]
  · change ‖u.val - w.val‖ₑ ≤ _
    calc
      _ ≤ ‖u.val‖ₑ + ‖w.val‖ₑ := enorm_sub_le
      _ ≤ ‖u.val‖ₑ + ((k + 1 : ℕ) : ℝ≥0∞) * ‖u.val‖ₑ :=
        add_le_add le_rfl hnorm
      _ = _ := by rw [add_mul, one_mul]

#print axioms actualAlternatingCore
#print axioms actualAlternatingCore_jet
#print axioms actualSobolevExterior_exists_twoForm_bound

end KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
