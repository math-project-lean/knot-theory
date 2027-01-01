import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15StrictTail

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance marginEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance marginEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem fixedClockBox_mono {δ ρ : ℝ} (h : δ ≤ ρ) :
    fixedClockBox δ ⊆ fixedClockBox ρ := by
  intro a ha
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using lt_of_lt_of_le hn h

theorem fixedNativeBox_mono {δ ρ : ℝ} (h : δ ≤ ρ) :
    fixedNativeBox z δ ⊆ fixedNativeBox z ρ := by
  rintro x ⟨a,ha,rfl⟩
  exact ⟨a,fixedClockBox_mono h ha,rfl⟩

theorem clockUpdate_zero_mem {δ : ℝ} {a : Fin 4 → ℝ}
    (ha : a ∈ fixedClockBox δ) (k : Fin 4) :
    Function.update a k 0 ∈ fixedClockBox δ := by
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hb : ‖Function.update a k 0‖ ≤ ‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro i
    by_cases hi : i = k
    · subst i; simp only [Function.update_self,norm_zero]; exact norm_nonneg a
    · rw [Function.update_of_ne hi]
      exact norm_le_pi_norm a i
  simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt hb hn

theorem clockUpdate_closed_mem_outer {δ : ℝ} (hδ : 0 < δ)
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ) (k : Fin 4) (t : ℝ)
    (ht : |t| ≤ δ) : Function.update a k t ∈ fixedClockBox (2*δ) := by
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have hb : ‖Function.update a k t‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro i
    by_cases hi : i = k
    · subst i; simpa only [Function.update_self,Real.norm_eq_abs] using ht
    · rw [Function.update_of_ne hi]
      exact (norm_le_pi_norm a i).trans hn.le
  have h := lt_of_le_of_lt hb (show δ < 2*δ by linarith)
  simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using h

/-- The ORIGINAL strict tail actually supplies a positive inner box with a
factor-two outer margin, so closed propagation intervals never hit its edge. -/
theorem actualStrictTail_margin_box (hz : z ∈ actualStrictTail S p) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius ∧
      fixedNativeBox z (2*δ) ⊆ actualStrictTail S p := by
  obtain ⟨ρ,hρ,hρD,hρtail,hpaths⟩ := actualStrictTail_transport_box S hS p z hz
  refine ⟨ρ/2,by positivity,?_,?_⟩
  · simpa only [show 2*(ρ/2) = ρ by ring] using hρD
  · simpa only [show 2*(ρ/2) = ρ by ring] using hρtail

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.clockUpdate_closed_mem_outer
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actualStrictTail_margin_box
