import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverPhase
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus

/-! True off-axis differentiability of the full-SU2 killing gauge. Its negative
integer phase is differentiated through actual polar germs; no arg derivative
or smooth extension of the gauge itself at the axis is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open ReferenceConnection NormalCone FlatCorrespondence BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Genuine full matrix smoothness at every punctured normal point. -/
theorem killingGauge_contDiffAt (ell : ℕ) {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => (killingGauge ell w : Matrix2)) z := by
  have hc := normalComplexCLM.contDiff.contDiffAt.comp z (radialUnit_contDiffAt hz)
  have hn : normalComplexCLM (radialUnit z) ≠ 0 := by
    rw [← normalPhase_coe hz]
    exact Circle.coe_ne_zero _
  have hpow : ContDiffAt ℝ ∞ (fun w : E2 => normalComplexCLM (radialUnit w) ^ ell) z := hc.pow ell
  have hinv := hpow.inv (pow_ne_zero ell hn)
  have hm : ContDiffAt ℝ ∞ (fun w : E2 =>
      (!![(normalComplexCLM (radialUnit w) ^ ell)⁻¹, 0; 0, normalComplexCLM (radialUnit w) ^ ell] : Matrix2)) z := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hinv
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hpow
  apply hm.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with w hw
  change w ≠ 0 at hw
  exact killingGauge_coe hw ell

/-- Literal negative-phase lift on the positive polar parameter domain. -/
def polarGaugeMatrix (ell : ℕ) (p : ℝ × ℝ) : Matrix2 :=
  (SU2Characters.meridian (-(ell : ℝ) * p.2) : Matrix2)

/-- Genuine ordinary derivative of the polar lift. -/
theorem polarGaugeMatrix_fderiv (ell : ℕ) (p u : ℝ × ℝ) :
    fderiv ℝ (polarGaugeMatrix ell) p u = (-(ell : ℝ) * u.2) • (H * polarGaugeMatrix ell p) := by
  have hf : HasFDerivAt (fun q : ℝ × ℝ => -(ell : ℝ) * q.2)
      ((-(ell : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul (-(ell : ℝ)) using 1
  have hd := (meridianMatrix_hasDerivAt (-(ell : ℝ) * p.2)).hasFDerivAt.comp p hf
  change fderiv ℝ ((fun s => (SU2Characters.meridian s : Matrix2)) ∘
    (fun q : ℝ × ℝ => -(ell : ℝ) * q.2)) p u = _
  rw [hd.fderiv]
  rfl

/-- The actual Cartesian derivative is identified from genuine punctured polar germs. -/
theorem killingGauge_fderiv_polar (ell : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) (u : ℝ × ℝ) :
    fderiv ℝ (fun z => (killingGauge ell z : Matrix2)) (polarPoint p) (polarDerivative p u) =
      fderiv ℝ (polarGaugeMatrix ell) p u := by
  have hd := ((killingGauge_contDiffAt ell (polarPoint_ne_zero hp)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun q => (killingGauge ell (polarPoint q) : Matrix2)) =ᶠ[𝓝 p] polarGaugeMatrix ell := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact congrArg (fun U : SU2 => (U : Matrix2)) (killingGauge_polar ell hq)
  have hcomp := hd.comp p (polarPoint_hasFDerivAt p)
  have heq := hcomp.congr_of_eventuallyEq he.symm
  rw [heq.fderiv]
  rfl

/-- Exact full-SU2 derivative with the original H and actual angular one-form. -/
theorem killingGauge_fderiv (ell : ℕ) {z : E2} (hz : z ≠ 0) (u : E2) :
    fderiv ℝ (fun w => (killingGauge ell w : Matrix2)) z u =
      (-(ell : ℝ) * thetaForm z u) • (H * (killingGauge ell z : Matrix2)) := by
  let p : ℝ × ℝ := (‖z‖, (normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have hpz : polarPoint p = z := polarPoint_norm_arg z
  obtain ⟨a, ha⟩ := polarDerivative_surjective hp u
  rw [← hpz, ← ha, killingGauge_fderiv_polar ell hp, polarGaugeMatrix_fderiv]
  have ht : thetaForm (polarPoint p) (polarDerivative p a) = a.2 := by
    rw [thetaForm_eq (polarPoint_ne_zero hp)]
    change ‖polarPoint p‖⁻¹ * angularForm (polarPoint p) (polarDerivative p a) = _
    rw [angularForm_polarDerivative hp, polarPoint_norm, abs_of_pos hp]
    field_simp
  rw [ht, killingGauge_polar ell hp]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
