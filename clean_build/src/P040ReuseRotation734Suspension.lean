import P040ReuseRotation734Actual
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
/-- No longitude reversal: the historical e0 suspension rotates to the
manuscript e2 sphere in the ordered real/imaginary equatorial coordinates. -/
theorem rotated_original_suspension (t : unitInterval) (z : Circle) :
    (cyclicSphere (TauCeti.suspensionToSphere (t,z))).val =
      !₂[Real.sin (Real.pi * (t:ℝ)) * (z:ℂ).re,
         Real.sin (Real.pi * (t:ℝ)) * (z:ℂ).im,
         Real.cos (Real.pi * (t:ℝ))] := by
  ext i
  fin_cases i <;> rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
