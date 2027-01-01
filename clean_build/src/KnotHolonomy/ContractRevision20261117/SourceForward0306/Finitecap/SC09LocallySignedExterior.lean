import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WithinChartExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "AF" k => E [⋀^Fin k]→L[ℝ] ℂ

theorem locallySignedForm_smooth (U : Set E) (k : ℕ) (s : E → ℝ) (A : E → AF k)
    (hA : ContDiffOn ℝ ∞ A U)
    (hs : ∀ z ∈ U, s =ᶠ[𝓝[U] z] fun _ => s z) :
    ContDiffOn ℝ ∞ (fun z => s z • A z) U := by
  intro z hz
  apply ((hA z hz).const_smul (s z)).congr_of_eventuallyEq
  · filter_upwards [hs z hz] with w hw
    rw [hw]
  · rfl

theorem locallySignedForm_exterior (U : Set E) (k : ℕ) (s : E → ℝ) (A : E → AF k)
    (hU : UniqueDiffOn ℝ U) (hA : DifferentiableOn ℝ A U)
    (hs : ∀ z ∈ U, s =ᶠ[𝓝[U] z] fun _ => s z) {z : E} (hz : z ∈ U) :
    extDerivWithin (fun u => s u • A u) U z = s z • extDerivWithin A U z := by
  have hEq : (fun u => s u • A u) =ᶠ[𝓝[U] z] (fun u => s z • A u) := by
    filter_upwards [hs z hz] with w hw
    rw [hw]
  have hh := ((hA z hz).hasFDerivWithinAt.const_smul (s z)).congr_of_eventuallyEq hEq rfl
  have hd := hh.fderivWithin (hU z hz)
  unfold extDerivWithin
  rw [hd]
  change alternatizeUncurryFinCLM ℝ E ℂ (s z • fderivWithin ℝ A U z) =
    s z • alternatizeUncurryFinCLM ℝ E ℂ (fderivWithin ℝ A U z)
  exact map_smul _ _ _

#print axioms locallySignedForm_smooth
#print axioms locallySignedForm_exterior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
