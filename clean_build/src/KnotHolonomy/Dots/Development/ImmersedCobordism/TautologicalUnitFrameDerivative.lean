import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalProjectedConnection

/-! # Actual derivatives of the physical unit frames -/
noncomputable section
open Set Function
open scoped ContDiff
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def tautologicalFrameScaleDifferential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ tautologicalFrameScale z

theorem tautologicalFrameScale_hasFDerivAt (z : ℂ) :
    HasFDerivAt tautologicalFrameScale (tautologicalFrameScaleDifferential z) z :=
  (tautologicalFrameScale_smooth.differentiable (by simp) z).hasFDerivAt

def tautologicalComplexScaleDifferential (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (tautologicalFrameScaleDifferential z)

def tautologicalNorthUnitDifferential (z : ℂ) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (tautologicalComplexScaleDifferential z).prod
    ((tautologicalFrameScale z : ℂ) • ContinuousLinearMap.id ℝ ℂ + z • tautologicalComplexScaleDifferential z)

def tautologicalSouthUnitDifferential (z : ℂ) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (z • tautologicalComplexScaleDifferential z + (tautologicalFrameScale z : ℂ) • ContinuousLinearMap.id ℝ ℂ).prod
    (tautologicalComplexScaleDifferential z)

theorem tautologicalNorthUnitValue_hasFDerivAt (z : ℂ) :
    HasFDerivAt tautologicalNorthUnitValue (tautologicalNorthUnitDifferential z) z := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp z (tautologicalFrameScale_hasFDerivAt z)
  exact ha.prodMk (ha.mul (hasFDerivAt_id z))

theorem tautologicalSouthUnitValue_hasFDerivAt (z : ℂ) :
    HasFDerivAt tautologicalSouthUnitValue (tautologicalSouthUnitDifferential z) z := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp z (tautologicalFrameScale_hasFDerivAt z)
  exact ((hasFDerivAt_id z).mul ha).prodMk ha

theorem tautologicalNorthUnitValue_fderiv (z : ℂ) :
    fderiv ℝ tautologicalNorthUnitValue z = tautologicalNorthUnitDifferential z :=
  (tautologicalNorthUnitValue_hasFDerivAt z).fderiv

theorem tautologicalSouthUnitValue_fderiv (z : ℂ) :
    fderiv ℝ tautologicalSouthUnitValue z = tautologicalSouthUnitDifferential z :=
  (tautologicalSouthUnitValue_hasFDerivAt z).fderiv

end KnotHolonomy.Dots.Development.ImmersedCobordism
