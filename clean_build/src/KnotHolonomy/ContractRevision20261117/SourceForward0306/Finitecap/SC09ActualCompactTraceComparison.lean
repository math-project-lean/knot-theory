import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SC02CutTraceComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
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
local notation "AF" => OmegaF x d n hn 4
local notation "AC" => actualCompactNativeTopForms x d n hn

/-- Any genuine smooth compact-supported extension of the actual
interior form, with the literal SC01 restriction, has exactly Tplus.
Only the ordinary chart integral is compared on the common support;
no derivative of a measurable zero extension occurs here. -/
theorem actualTF_eq_Tplus_of_supported_extension (A : AF) (a : AC)
    (hR : filledInteriorRestriction x d n hn 4 A = a.val)
    (K : Set Fc) (hK : IsCompact K) (hKI : K ⊆ (capInteriorOpen x d n hn : Set Fc))
    (hz : ∀ y ∉ K, A.val y = 0) :
    actualTF x d n hn A = (actualSC02 x d n hn).Tplus a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨s,⟨P⟩⟩ := compactInteriorCut_exists x d n hn K hK hKI
  let Q := restrictInteriorCut x d n hn P
  have hS : actualTopFormSupport x d n hn a.val ⊆ (Subtype.val : Mc → Fc) ⁻¹' K := by
    rw [← hR]
    exact restrictedTop_support x d n hn hK.isClosed A hz
  have hh := filled_smoothCut_decompose x d n hn P A hz
  have hCut (i : s) : actualTF x d n hn (smoothWeight IF 4 (P.weight i) (P.smooth i) A) =
      chartTrace (sc02Chart x d n hn (Q.center i)) (Q.weights i)
        (signedTopCoefficient x d n hn a.val (Q.center i)) := by
    rw [← hR]
    exact SC02_cut_trace_eq_TF x d n hn (P.label i) A (P.weight i) (P.smooth i) (P.subordinate i)
  calc
    _ = ∑ i : s, actualTF x d n hn (smoothWeight IF 4 (P.weight i) (P.smooth i) A) := by
      rw [← map_sum,hh]
    _ = actualPartitionTrace x d n hn Q a :=
      Finset.sum_congr rfl (fun i _ => hCut i)
    _ = _ := (actualTrace_eval x d n hn Q a hS).symm

#print axioms actualTF_eq_Tplus_of_supported_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
