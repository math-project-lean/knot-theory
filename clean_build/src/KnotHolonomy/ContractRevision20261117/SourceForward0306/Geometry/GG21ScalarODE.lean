import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
noncomputable section
open MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport

/-- Integrate the GIVEN real connection coefficient. This is not a choice of
logarithm, nor a real lift reconstructed from an expected holonomy. -/
def rootPrimitive (α : ℝ→ℝ) (t0 t : ℝ) : ℝ := ∫ s in t0..t, α s

def rootPhase (α : ℝ→ℝ) (t0 t : ℝ) : ℂ := (2*Complex.I)*(rootPrimitive α t0 t : ℂ)

/-- Forward lower-root solution c'=2*i*α*c; the sign/factor correspond to
ad(H) acting as -2*i on the ORIGINAL lower root. Actual matrix binding is a
separate production caller, never an assumption about a desired holonomy. -/
def rootScalarTransport (α : ℝ→ℝ) (t0 : ℝ) (c0 : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (rootPhase α t0 t)*c0

theorem rootPrimitive_hasDerivAt (α : ℝ→ℝ) (hα : Continuous α) (t0 t : ℝ) :
    HasDerivAt (rootPrimitive α t0) (α t) t :=
  (hα.integral_hasStrictDerivAt t0 t).hasDerivAt

theorem rootPhase_hasDerivAt (α : ℝ→ℝ) (hα : Continuous α) (t0 t : ℝ) :
    HasDerivAt (rootPhase α t0) ((2*Complex.I)*(α t : ℂ)) t := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (rootPrimitive_hasDerivAt α hα t0 t)
  exact hd.const_mul (2*Complex.I)

theorem rootScalarTransport_initial (α : ℝ→ℝ) (t0 : ℝ) (c0 : ℂ) :
    rootScalarTransport α t0 c0 t0=c0 := by
  simp [rootScalarTransport,rootPhase,rootPrimitive]

theorem rootScalarTransport_hasDerivAt (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (c0 : ℂ) (t : ℝ) :
    HasDerivAt (rootScalarTransport α t0 c0)
      ((2*Complex.I)*(α t : ℂ)*(rootScalarTransport α t0 c0 t)) t := by
  have hd := ((rootPhase_hasDerivAt α hα t0 t).cexp).mul_const c0
  change HasDerivAt (fun s=>Complex.exp (rootPhase α t0 s)*c0)
    ((2*Complex.I)*(α t : ℂ)*(Complex.exp (rootPhase α t0 t)*c0)) t
  convert hd using 1 <;> ring

theorem rootScalarTransport_norm (α : ℝ→ℝ) (t0 : ℝ) (c0 : ℂ) (t : ℝ) :
    ‖rootScalarTransport α t0 c0 t‖=‖c0‖ := by
  simp [rootScalarTransport,rootPhase,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem rootPhase_cocycle (α : ℝ→ℝ) (hα : Continuous α) (t0 t1 t2 : ℝ) :
    rootPhase α t0 t2=rootPhase α t0 t1+rootPhase α t1 t2 := by
  have hi : rootPrimitive α t0 t1+rootPrimitive α t1 t2=rootPrimitive α t0 t2 :=
    intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hα.intervalIntegrable t0 t1) (hα.intervalIntegrable t1 t2)
  unfold rootPhase
  rw [←hi]
  push_cast
  ring

theorem rootScalarTransport_cocycle (α : ℝ→ℝ) (hα : Continuous α)
    (t0 t1 t2 : ℝ) (c0 : ℂ) :
    rootScalarTransport α t0 c0 t2=
      rootScalarTransport α t1 (rootScalarTransport α t0 c0 t1) t2 := by
  simp only [rootScalarTransport]
  rw [rootPhase_cocycle α hα t0 t1 t2,Complex.exp_add]
  ring

theorem rootScalarTransport_inverse (α : ℝ→ℝ) (hα : Continuous α)
    (t0 t1 : ℝ) (c0 : ℂ) :
    rootScalarTransport α t1 (rootScalarTransport α t0 c0 t1) t0=c0 :=
  (rootScalarTransport_cocycle α hα t0 t1 t0 c0).symm.trans (rootScalarTransport_initial α t0 c0)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport.rootScalarTransport_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport.rootScalarTransport_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport.rootScalarTransport_cocycle
