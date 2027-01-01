import DG10R991SameFamily
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.Dots.SharedGeometry
theorem bijective_det_ne_zero (A:E4→L[ℝ]E4) (h:Function.Bijective A) : A.det≠0 := by
 change A.toLinearMap.det≠0
 intro hz
 rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
 exact hz (LinearMap.ker_eq_bot.mpr h.1)

theorem det_ne_zero_bijective (A:E4→L[ℝ]E4) (h:A.det≠0) : Function.Bijective A := by
 have hi:Function.Injective A := by
   apply LinearMap.ker_eq_bot.mp
   by_contra hker
   apply h
   change A.toLinearMap.det=0
   rwa [LinearMap.det_eq_zero_iff_ker_ne_bot]
 exact ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
