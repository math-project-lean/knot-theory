import SC25ChartCubeMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry

 theorem centeredUnitClamp_scalar (t : ℝ) :
    2 * min 1 (max 0 ((t+1)/2)) - 1 = PD06.unitClamp t := by
  by_cases hlo : t ≤ -1
  · have h : (t+1)/2 ≤ 0 := by linarith
    simp [PD06.unitClamp,max_eq_left h,min_eq_right (by linarith : t ≤ 1),max_eq_left hlo]
  · have hlo' : -1 < t := lt_of_not_ge hlo
    by_cases hhi : 1 ≤ t
    · have h : 1 ≤ (t+1)/2 := by linarith
      have h0 : 0 ≤ (t+1)/2 := by linarith
      norm_num [PD06.unitClamp,max_eq_right h0,min_eq_left h,min_eq_left hhi]
    · have hhi' : t < 1 := lt_of_not_ge hhi
      have h0 : 0 ≤ (t+1)/2 := by linarith
      have h1 : (t+1)/2 ≤ 1 := by linarith
      rw [max_eq_right h0,min_eq_right h1]
      rw [PD06.unitClamp,min_eq_right hhi'.le,max_eq_right hlo'.le]
      ring

 def affineCubeCenter (b : E4) (r : ℝ) : E4 :=
  b + (r/2) • coordinatesToE4 (fun _ => 1)

 theorem centeredUnitClamp_affine (b : E4) (r : ℝ) (z : E4) :
    b + r • coordinatesToE4 (centeredUnitClamp z) =
      affineCubeCenter b r + (r/2) • PD06.clamped4 z := by
  ext i
  have h := centeredUnitClamp_scalar (z.ofLp i)
  change b.ofLp i + r * min 1 (max 0 ((z.ofLp i+1)/2)) =
    (b.ofLp i + (r/2) * 1) + (r/2) * PD06.unitClamp (z.ofLp i)
  rw [← h]
  ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
