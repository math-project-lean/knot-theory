import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualTFLocalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SC02CoefficientReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09InteriorPartitionReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold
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

theorem SC02_cut_trace_eq_TF (p : Mc) (A : AF) (w : Fc → ℝ)
    (hw : letI := capFilledChartedSpace x d n hn
      ContMDiff IF 𝓘(ℝ,ℝ) ∞ w) (hs : tsupport w ⊆ interiorCutCover x d n hn p) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact actualTF x d n hn (smoothWeight IF 4 w hw A) =
      chartTrace (sc02Chart x d n hn p) (w ∘ Subtype.val)
        (signedTopCoefficient x d n hn (filledInteriorRestriction x d n hn 4 A) p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let e := extChartAt IF p.val
  let m := sc02Chart x d n hn p
  let C := smoothWeight IF 4 w hw A
  let c := filledSignedCoefficient x d n hn p.val C
  have hs₁ : tsupport w ⊆ e.source := fun _ h => (hs h).1
  have hs₂ : tsupport w ⊆ (capInteriorOpen x d n hn : Set Fc) := fun _ h => (hs h).2
  have hc (z : E4) : c z = w (e.symm z) • filledSignedCoefficient x d n hn p.val A z := by
    let σ := filledSign x d n p.val z
    change σ • nativeCoordinate IF 4 C.val p.val z filledFrame =
      w (e.symm z) • (σ • nativeCoordinate IF 4 A.val p.val z filledFrame)
    change σ • nativeCoordinate IF 4 (pointWeight IF 4 w A.val) p.val z filledFrame = _
    rw [pointWeight_coordinate]
    exact smul_comm σ (w (e.symm z)) (nativeCoordinate IF 4 A.val p.val z filledFrame)
  have hL := actualTF_supported_chart x d n hn p.val C (tsupport w)
    (isClosed_closure.isCompact) hs₁ (pointWeight_zero_off_support IF 4 w A.val)
  rw [hL]
  have hsub : m.target ⊆ e.target := fun z hz =>
    (show z ∈ e.target ∩ {z : E4 | 0 < z.ofLp 0} from SC02_target_eq_filled_positive x d n hn p ▸ hz).1
  have hZ (z : E4) (he : z ∈ e.target) (hm : z ∉ m.target) : c z = 0 := by
    have hI : e.symm z ∉ capInteriorOpen x d n hn := by
      intro hi
      let q : Mc := ⟨e.symm z,hi⟩
      have hQ : q ∈ m.source := (SC02_source_eq_filled x d n hn p q).mpr (e.map_target he)
      have ht : m q = z := (sc02Chart_val x d n hn p q).trans (e.right_inv he)
      exact hm (ht ▸ m.map_source hQ)
    have hw0 : w (e.symm z) = 0 := by
      by_contra hn
      exact hI (hs₂ (subset_closure hn))
    rw [hc, hw0, zero_smul]
  have hF : EqOn c (m.target.indicator c) e.target := by
    intro z hz
    by_cases hm : z ∈ m.target
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      exact hZ z hz hm
  have hEm := filled_extendedTarget_measurable x d n hn p.val
  rw [setIntegral_congr_fun hEm hF, setIntegral_inside_indicator volume m.open_target.measurableSet hEm hsub]
  unfold chartTrace chartSupportedCoefficient
  rw [integral_indicator m.open_target.measurableSet]
  apply setIntegral_congr_fun m.open_target.measurableSet
  intro z hz
  rw [hc]
  change w (e.symm z) • filledSignedCoefficient x d n hn p.val A z =
    w (m.symm z).val • signedTopCoefficient x d n hn (filledInteriorRestriction x d n hn 4 A) p z
  rw [SC02_signedCoefficient_matches_filled x d n hn p A z hz,
    SC02_inverse_matches_filled x d n hn p z hz]

#print axioms SC02_cut_trace_eq_TF
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
