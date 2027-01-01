import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Order.Field
/-! The exact signed two-ended cylinder scalar.  The retained rate delta
and auxiliary outward rate mu are independent.  The interpolation takes
place strictly before the original common band, so every common-band value
is the retained scalar, with equality of all finite copied jets. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

/-- The transition lies in (2+gamma/12, 2+gamma/4), strictly before a. -/
def signedBlend (gamma t : ℝ) : ℝ :=
  Real.smoothTransition ((t-(2+gamma/12))/(gamma/6))

def signedCylinderLog (gamma delta mu t : ℝ) : ℝ :=
  (1-signedBlend gamma t)*(mu*(t-2)) + signedBlend gamma t*(-delta*t)

def signedCylinderValue (gamma delta mu t : ℝ) : ℝ :=
  Real.exp (signedCylinderLog gamma delta mu t)

theorem signedBlend_smooth (gamma : ℝ) : ContDiff ℝ ∞ (signedBlend gamma) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem signedCylinderLog_smooth (gamma delta mu : ℝ) :
    ContDiff ℝ ∞ (signedCylinderLog gamma delta mu) :=
  ((contDiff_const.sub (signedBlend_smooth gamma)).mul
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    ((signedBlend_smooth gamma).mul (contDiff_const.mul contDiff_id))

theorem signedCylinderValue_smooth (gamma delta mu : ℝ) :
    ContDiff ℝ ∞ (signedCylinderValue gamma delta mu) :=
  Real.contDiff_exp.comp (signedCylinderLog_smooth gamma delta mu)

theorem signedCylinderValue_positive (gamma delta mu t : ℝ) :
    0<signedCylinderValue gamma delta mu t := Real.exp_pos _

theorem signedCylinderValue_reciprocal (gamma delta mu t : ℝ) :
    (signedCylinderValue gamma delta mu t)⁻¹ =
      Real.exp (-signedCylinderLog gamma delta mu t) := by
  exact (Real.exp_neg _).symm

theorem signedBlend_lower {gamma : ℝ} (hgamma : 0<gamma) {t : ℝ}
    (ht : t≤2+gamma/12) : signedBlend gamma t=0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

theorem signedBlend_upper {gamma : ℝ} (hgamma : 0<gamma) {t : ℝ}
    (ht : 2+gamma/4≤t) : signedBlend gamma t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<gamma/6)).mpr
  linarith

theorem signedCylinderLog_lower {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t≤2+gamma/12) :
    signedCylinderLog gamma delta mu t=mu*(t-2) := by
  simp [signedCylinderLog,signedBlend_lower hgamma ht]

theorem signedCylinderLog_upper {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : 2+gamma/4≤t) :
    signedCylinderLog gamma delta mu t=-delta*t := by
  simp [signedCylinderLog,signedBlend_upper hgamma ht]

theorem signedCylinderValue_lower {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t≤2+gamma/12) :
    signedCylinderValue gamma delta mu t=Real.exp (mu*(t-2)) := by
  rw [signedCylinderValue,signedCylinderLog_lower hgamma delta mu ht]

theorem signedCylinderValue_upper {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : 2+gamma/4≤t) :
    signedCylinderValue gamma delta mu t=Real.exp (-delta*t) := by
  rw [signedCylinderValue,signedCylinderLog_upper hgamma delta mu ht]

/-- The whole original common band (a,b) has exactly the retained rate. -/
theorem signedCylinderValue_common_band {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t∈Ioo (2+gamma/3) (2+2*gamma/3)) :
    signedCylinderValue gamma delta mu t=Real.exp (-delta*t) :=
  signedCylinderValue_upper hgamma delta mu (by linarith [ht.1])

/-- On the actual cap outward clock u, raw cylinder time is exactly 2-u. -/
theorem signedCylinderValue_cap_outward {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {u : ℝ} (hu : 0≤u) :
    signedCylinderValue gamma delta mu (2-u)=Real.exp (-mu*u) := by
  rw [signedCylinderValue_lower hgamma delta mu (by linarith)]
  congr 1
  ring

theorem signedCylinderValue_upper_germ {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : 2+gamma/4<t) :
    signedCylinderValue gamma delta mu =ᶠ[𝓝 t] (fun r => Real.exp (-delta*r)) := by
  filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
  exact signedCylinderValue_upper hgamma delta mu hr.le

theorem signedCylinderValue_lower_germ {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t<2+gamma/12) :
    signedCylinderValue gamma delta mu =ᶠ[𝓝 t] (fun r => Real.exp (mu*(r-2))) := by
  filter_upwards [isOpen_Iio.mem_nhds ht] with r hr
  exact signedCylinderValue_lower hgamma delta mu hr.le

/-- Literal derivatives in the cylinder clock, not a renamed jet carrier. -/
theorem signedCylinderValue_common_band_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t∈Ioo (2+gamma/3) (2+2*gamma/3)) (m : ℕ) :
    iteratedFDeriv ℝ m (signedCylinderValue gamma delta mu) t =
      iteratedFDeriv ℝ m (fun r => Real.exp (-delta*r)) t := by
  exact ((signedCylinderValue_upper_germ hgamma delta mu (by linarith [ht.1])).iteratedFDeriv ℝ m).eq_of_nhds

/-- The reciprocal exact germ gives all inverse jets on the same band. -/
theorem signedCylinderValue_reciprocal_common_band_jets {gamma : ℝ} (hgamma : 0<gamma)
    (delta mu : ℝ) {t : ℝ} (ht : t∈Ioo (2+gamma/3) (2+2*gamma/3)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun r => (signedCylinderValue gamma delta mu r)⁻¹) t =
      iteratedFDeriv ℝ m (fun r => Real.exp (delta*r)) t := by
  have he : (fun r => (signedCylinderValue gamma delta mu r)⁻¹) =ᶠ[𝓝 t]
      (fun r => Real.exp (delta*r)) := by
    filter_upwards [signedCylinderValue_upper_germ hgamma delta mu (by linarith [ht.1])] with r hr
    rw [hr,← Real.exp_neg]
    congr 1
    ring
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
