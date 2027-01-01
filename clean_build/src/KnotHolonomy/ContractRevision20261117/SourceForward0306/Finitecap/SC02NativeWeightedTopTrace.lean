import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ActualCalibratedInteriorTransfers
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02OriginalCoefficientOnOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02CalibratedWeightedOverlap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Form" => ActualNativeTopForm x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sign" => sc02ChartSign x d n hn
local notation "coeff" => originalTopCoefficient x d n hn
local notation "Ksupport" => actualTopFormSupport x d n hn

def signedTopCoefficient (a : Form) (p : M) (z : E4) : ℂ := sign p z • coeff a p z

theorem signedTopCoefficient_continuous (a : Form) (p : M) :
    ContinuousOn (signedTopCoefficient x d n hn a p) (C p).target :=
  (sc02ChartSign_continuous x d n hn p).smul (originalTopCoefficient_continuous x d n hn a p)

theorem signedTopCoefficient_zero (a : Form) (p : M) (z : E4)
    (hz : (C p).symm z ∉ Ksupport a) : signedTopCoefficient x d n hn a p z = 0 := by
  have h : a.val ((C p).symm z) = 0 := by
    by_contra hnz
    exact hz (subset_closure hnz)
  unfold signedTopCoefficient
  rw [originalTopCoefficient_eq_zero_of_form_zero x d n hn a p z h,smul_zero]

theorem signedTopCoefficient_add (a b : Form) (p : M) :
    signedTopCoefficient x d n hn (a+b) p =
      signedTopCoefficient x d n hn a p + signedTopCoefficient x d n hn b p := by
  funext z
  change sign p z • (coeff a p z + coeff b p z) = _
  exact smul_add _ _ _

theorem signedTopCoefficient_complex_smul (c : ℂ) (a : Form) (p : M) :
    signedTopCoefficient x d n hn (c • a) p =
       c • signedTopCoefficient x d n hn a p := by
  funext z
  change sign p z • (c • coeff a p z) = c • (sign p z • coeff a p z)
  exact smul_comm _ _ _

theorem weightedSignedTop_integrable (a : Top) (p : M) (w : M → ℝ)
    (hw : Continuous w) (hs : tsupport w ⊆ (C p).source) :
    Integrable (chartSupportedCoefficient (C p) w (signedTopCoefficient x d n hn a.val p)) volume := by
  let K : Set M := Ksupport a.val ∩ tsupport w
  have hK : IsCompact K :=
    (show IsCompact (Ksupport a.val) from a.property).inter_right (isClosed_tsupport w)
  apply chartSupportedCoefficient_integrable (C p) w (signedTopCoefficient x d n hn a.val p)
    hw (signedTopCoefficient_continuous x d n hn a.val p) K hK (fun _ h => hs h.2)
  intro z _ hz
  by_cases h : w ((C p).symm z) = 0
  · simp [h]
  · have hnform : (C p).symm z ∉ Ksupport a.val := fun h' => hz ⟨h',subset_tsupport _ h⟩
    rw [signedTopCoefficient_zero x d n hn a.val p z hnform,smul_zero]

theorem weightedSignedTop_pair_trace (a : Top) (p q : M) (w v : M → ℝ)
    (hws : tsupport w ⊆ (C p).source) (hvs : tsupport v ⊆ (C q).source) :
    chartTrace (C p) (w*v) (signedTopCoefficient x d n hn a.val p) =
      chartTrace (C q) (v*w) (signedTopCoefficient x d n hn a.val q) := by
  let K : Set M := (Ksupport a.val ∩ tsupport w) ∩ tsupport v
  have hK : IsCompact K := ((show IsCompact (Ksupport a.val) from a.property).inter_right
    (isClosed_tsupport w)).inter_right (isClosed_tsupport v)
  rw [mul_comm v w]
  apply chartTrace_calibrated_overlap (C p) (C q) (w*v) (coeff a.val p) (coeff a.val q)
    (sign p) (sign q) K hK (fun _ h => hws h.1.2) (fun _ h => hvs h.2)
  · intro z _ hz
    change (w ((C p).symm z) * v ((C p).symm z)) • signedTopCoefficient x d n hn a.val p z = 0
    by_cases hw : w ((C p).symm z) = 0
    · simp [hw]
    by_cases hv : v ((C p).symm z) = 0
    · simp [hv]
    have hh : (C p).symm z ∉ Ksupport a.val := fun h' => hz ⟨⟨h',subset_tsupport _ hw⟩,subset_tsupport _ hv⟩
    rw [signedTopCoefficient_zero x d n hn a.val p z hh,smul_zero]
  · intro z _ hz
    change (w ((C q).symm z) * v ((C q).symm z)) • signedTopCoefficient x d n hn a.val q z = 0
    by_cases hw : w ((C q).symm z) = 0
    · simp [hw]
    by_cases hv : v ((C q).symm z) = 0
    · simp [hv]
    have hh : (C q).symm z ∉ Ksupport a.val := fun h' => hz ⟨⟨h',subset_tsupport _ hw⟩,subset_tsupport _ hv⟩
    rw [signedTopCoefficient_zero x d n hn a.val q z hh,smul_zero]
  · intro z hz
    have H := contMDiffOn_iff_contDiffOn.mp (originalInterior_overlap_contMDiff x d n hn p q)
    exact ((H.contDiffAt (((C p).symm.trans (C q)).open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  · exact sc02ChartSign_square x d n hn p
  · exact sc02ChartSign_square x d n hn q
  · exact sc02ChartTransition_calibrated x d n hn p q
  · exact originalInterior_overlap_coefficient x d n hn a.val p q

#print axioms weightedSignedTop_pair_trace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
