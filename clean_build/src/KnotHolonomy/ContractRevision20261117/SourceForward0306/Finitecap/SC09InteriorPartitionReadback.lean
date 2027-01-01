import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09CompactInteriorCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeSmoothWeight
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 SC02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

def restrictInteriorCut {ι : Type*} {K : Set Fc}
    (P : letI := capFilledChartedSpace x d n hn
      FiniteSmoothCut IF K (interiorCutCover x d n hn) ι) :
    NativeTracePartition x d n hn ((Subtype.val : Mc → Fc) ⁻¹' K) ι := by
  letI := capFilledChartedSpace x d n hn
  refine ⟨P.label,fun i => P.weight i ∘ Subtype.val,
    fun i => (P.smooth i).continuous.comp continuous_subtype_val,
    fun p hp => P.sumsToOne p.val hp,?_⟩
  intro i
  have hpre : tsupport (P.weight i ∘ (Subtype.val : Mc → Fc)) ⊆ Subtype.val ⁻¹' tsupport (P.weight i) :=
    closure_minimal (fun _ hp => subset_closure hp) (isClosed_closure.preimage continuous_subtype_val)
  intro p hp
  have hh := P.subordinate i (hpre hp)
  exact (SC02_source_eq_filled x d n hn (P.label i) p).mpr hh.1

theorem filled_smoothCut_decompose {ι : Type*} [Fintype ι] {K : Set Fc}
    (P : letI := capFilledChartedSpace x d n hn
      FiniteSmoothCut IF K (interiorCutCover x d n hn) ι)
    (a : OmegaF x d n hn 4) (hZ : ∀ p ∉ K, a.val p = 0) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact (∑ i, smoothWeight IF 4 (P.weight i) (P.smooth i) a) = a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  funext p
  simp only [Submodule.coe_sum, Finset.sum_apply]
  let A : E4 [⋀^Fin 4]→L[ℝ] ℂ := a.val p
  change (∑ i, P.weight i p • A) = A
  by_cases hp : p ∈ K
  · have hOne : ∑ i, P.weight i p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using P.sumsToOne p hp
    rw [← Finset.sum_smul, hOne, one_smul]
  · have hA : A = 0 := hZ p hp
    rw [← Finset.sum_smul,hA,smul_zero]

theorem restrictedTop_support {K : Set Fc} (hK : IsClosed K)
    (A : OmegaF x d n hn 4) (hz : ∀ p ∉ K, A.val p = 0) :
    actualTopFormSupport x d n hn (filledInteriorRestriction x d n hn 4 A) ⊆
      (Subtype.val : Mc → Fc) ⁻¹' K := by
  apply closure_minimal _ (hK.preimage continuous_subtype_val)
  intro p hp
  by_contra hnK
  apply hp
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  change (A.val p.val).compContinuousLinearMap
    (mfderiv IM IF (Subtype.val : Mc → Fc) p) = 0
  rw [hz p.val hnK]
  ext v
  rfl

#print axioms restrictInteriorCut
#print axioms filled_smoothCut_decompose
#print axioms restrictedTop_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
