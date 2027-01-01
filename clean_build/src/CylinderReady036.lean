import RetroIntegral036
import MovingTilt036
import RollMixed036
import MixedSlide036
import CylinderSpec036
import CylinderTame036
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
variable [ConnectedSpace Y]
theorem cylinder_tilt (H : M → ℝ) (hd : cylinder_data (γ:=γ) C ρ R e r μ H) :
    tilt_control C R μ H := by
  obtain ⟨h,hs,hb,hv,hk,_,hH,he⟩ := hd
  intro K hK
  obtain ⟨q,hq⟩ := guard_exists r H h.2.2.1 hH.continuous hk K hK
  refine ⟨q,?_⟩
  let w := fun t => curtain (t-q)^2
  have hw : ContDiff ℝ ∞ w :=
    ((curtain.contDiff : ContDiff ℝ ∞ (⇑curtain)).comp (contDiff_id.sub contDiff_const)).pow 2
  have hw' : ContMDiff (eu) (tr) ∞ (w ∘ H) := hw.contMDiff.comp hH
  have hw0 (p : M) (hp : p ∉ stripBand r q) : w (H p) = 0 := by
    have hg := curtain_off r H he K q hq 0 le_rfl p (by rw [add_zero]; exact hp)
    rw [add_zero] at hg
    unfold w
    rw [hg,zero_pow (by decide : 2 ≠ 0)]
  have hwK (X : NForm M 0) : supportF (scale_form hw' X) ⊆ stripBand r q :=
    curtain_support r H he h.2.2.1 K q hq X hw'
  obtain ⟨η,hη,hηd,hηz⟩ := retro_integral w hw (q+2) (by
    intro t ht
    have hx : 2 ≤ |t-q| := le_trans (by linarith) (le_abs_self (t-q))
    unfold w
    rw [curtain_zero hx,zero_pow (by decide : 2 ≠ 0)])
  have hη' : ContMDiff (eu) (tr) ∞ (η ∘ H) := hη.contMDiff.comp hH
  have hη0 (p : M) (hp : q+2 ≤ r p) : η (H p) = 0 :=
    hηz _ (by rw [he p (by linarith [hq.1])]; exact hp)
  intro a ha c _
  let F := mixed C R e r h a (w ∘ H)
  obtain ⟨hc1,hc2⟩ := mixed_joint C ρ R e r h hb a _ hw'
  obtain ⟨hd',hz'⟩ := mixed_slide C ρ R e r μ h hs hb hv hk H hH he K q hq a ha
    w η hw hηd hw' hη' hw0 hwK hη0
  have hm := moving_tilt μ (stripBand r q) (strip_compact r h.2.2.1 hk q) F (slide F)
    hc1 hc2 (fun s t p hp => mixed_zero C R e r h a _ s t p (hw0 p hp)) hd' hz'
    (fun s t _ _ p => mixed_good C ρ R e r h hb a _ (fun x => sq_nonneg _) s t p) c
  apply hm.congr
  intro s hs'
  exact congrArg (fun v => Real.exp (-c*s) * v)
    (roll_mixed C ρ R e r μ h hs hb hv hk H hH.continuous he K q hq a s hs').symm

theorem cylinder_ready (H : M → ℝ) (hd : cylinder_data (γ:=γ) C ρ R e r μ H) :
    cylinder_end C ρ R μ r H e γ := by
  have ht := cylinder_tilt C ρ R e r μ H hd
  have hb' := cylinder_tame C ρ R e r μ H hd
  obtain ⟨h,hs,hb,hv,hk,hc,hH,he⟩ := hd
  exact cylinder_spec C ρ R e r μ h hs hb hv hk hc H hH he ⟨ht,hb'⟩
#print axioms cylinder_tilt
#print axioms cylinder_ready
end Knot036.Tail
end
