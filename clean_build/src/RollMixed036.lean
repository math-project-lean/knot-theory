import Mixed036
import MovedWeak036
import PulseAxis036
import QuietForms036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "tr" => 𝓘(ℝ,ℝ)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
theorem curtain_support (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (hr : Continuous r) (K : Set M) (q : ℝ) (hq : guard r H K q) (a : NForm M 0)
    (hw : ContMDiff (eu) (tr) ∞ (fun p => curtain (H p-q)^2)) :
    supportF (scale_form hw a) ⊆ stripBand r q := by
  apply closure_minimal _ ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
  intro p hp
  by_contra hn
  apply hp
  have hz := curtain_off r H he K q hq 0 le_rfl p (by rw [add_zero]; exact hn)
  rw [add_zero] at hz
  rw [scale_form_val,hz,zero_pow (by decide : 2 ≠ 0)]
  exact ContinuousAlternatingMap.ext (fun v => zero_smul ℝ (a.val p v))

theorem roll_mixed (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (H : M → ℝ) (hH : Continuous H) (he : ∀ p, 0 < r p → H p = r p)
    (K : Set M) (q : ℝ) (hq : guard r H K q) (a : NForm M 1) (s : ℝ) (hs' : 0 ≤ s) :
    roll C R μ H q a s = ∫ p, mixed C R e r h a (fun p => curtain (H p-q)^2) s s p ∂μ := by
  let F := fun p => curtain (H p-(q+s))^2 * field_pair C R a a p
  let T := mixed C R e r h a (fun p => curtain (H p-q)^2) s s
  have hf : Continuous F := (((curtain.contDiff : ContDiff ℝ ∞ (⇑curtain)).continuous.comp
    (hH.sub continuous_const)).pow 2).mul (field_cont C ρ R hb a a)
  have h1 := strip_compact r h.2.2.1 hk q
  have h2 := walk_integral C ρ R e r μ h hs hb hv s _ h1
    (fun p hp => ⟨hq.1.trans_le hp.1, by linarith [hp.1,hq.1]⟩) F hf
  rw [strip_walk e r h s q hq.1 hs'] at h2
  have h3 (p : M) (hp : p ∉ stripBand r (q+s)) : F p = 0 := by
    unfold F
    rw [curtain_off r H he K q hq s hs' p hp,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have h4 (p : M) (hp : p ∉ stripBand r q) : T p = 0 := by
    have hz := curtain_off r H he K q hq 0 le_rfl p (by simpa only [add_zero] using hp)
    rw [add_zero] at hz
    apply mixed_zero
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
  change (∫ p, F p ∂μ) = ∫ p, T p ∂μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h3,← h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h4]
  apply setIntegral_congr_fun h1.isClosed.measurableSet
  intro p hp
  have hp' := hq.1.trans_le hp.1
  have ht : 0 < r p+s := by linarith
  have h5 := walk_height e r h s p hp' ht.le
  have h6 : H (walk e γ s p) - (q+s) = H p-q := by
    rw [he _ (by rw [h5]; exact ht),he p hp',h5]
    ring
  change F (walk e γ s p) = T p
  unfold T mixed F
  rw [h6,moved_pair C ρ R e r h hs hb s a a p hp' ht]
#print axioms curtain_support
#print axioms roll_mixed
end Knot036.Tail
end
