import KnotHolonomy.ContractRevision20261109.SourceCapAngularMembrane
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCurtainRibbonInjectivity
open SourceActualCurtainNormalRibbon SourceCapAngularMembrane SourceActualCapSlitSheets
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
/-- An actual strictly positive radius supplied by the original ribbon width. -/
def radius : ℝ := curtainRibbonWidth x d / 4
theorem radius_pos : 0 < radius x d := div_pos (curtainRibbonWidth_pos x d) (by norm_num)
theorem twice_radius_bound : 2 * radius x d ≤ curtainRibbonWidth x d := by
  have h := curtainRibbonWidth_pos x d
  unfold radius
  linarith

def signedOffset (negative : Bool) (a : ℝ) : ℝ := if negative then -a else a

theorem offset_norm (negative : Bool) (a : ℝ) (ha : 0<a) : ‖signedOffset negative a‖=a := by
  cases negative <;> simp [signedOffset, Real.norm_eq_abs, abs_of_pos ha]

theorem first_offset_bound (negative : Bool) :
    ‖signedOffset negative (radius x d)‖ ≤ curtainRibbonWidth x d := by
  rw [offset_norm negative _ (radius_pos x d)]
  have h := twice_radius_bound x d
  have hp := radius_pos x d
  linarith

theorem second_offset_bound (negative : Bool) :
    ‖signedOffset negative (2 * radius x d)‖ ≤ curtainRibbonWidth x d := by
  rw [offset_norm negative _ (mul_pos (by norm_num) (radius_pos x d))]
  exact twice_radius_bound x d

theorem offset_ne_zero (negative : Bool) (a : ℝ) (ha : 0<a) : signedOffset negative a ≠ 0 := by
  intro h
  have hh := offset_norm negative a ha
  rw [h, norm_zero] at hh
  exact ha.ne' hh.symm

theorem offsets_distinct (neg₁ neg₂ : Bool) :
    signedOffset neg₁ (radius x d) ≠ signedOffset neg₂ (2 * radius x d) := by
  intro h
  have eq := congrArg norm h
  rw [offset_norm neg₁ _ (radius_pos x d),
    offset_norm neg₂ _ (mul_pos (by norm_num) (radius_pos x d))] at eq
  have hp := radius_pos x d
  linarith

/-- Real added annuli at ±a cannot meet any other real sheet cone at ±2a.
The independent original sheet indices e,f are not relabelled. -/
theorem actual_annulus_exclusion (neg₁ neg₂ : Bool) (n : ℕ)
    (e f : CapSlitCoverFiber x d n) (p q : CapSurface x) (t s : unitInterval) :
    angularSheet x d (signedOffset neg₁ (radius x d)) (first_offset_bound x d neg₁)
      (offset_ne_zero neg₁ _ (radius_pos x d)) n e (p,angularAnnulusRadius x d (p,t)) ≠
    angularSheet x d (signedOffset neg₂ (2 * radius x d)) (second_offset_bound x d neg₂)
      (offset_ne_zero neg₂ _ (mul_pos (by norm_num) (radius_pos x d))) n f (q,s) := by
  exact angularAnnulusSheet_ne_other_cone x d _ _ _ n e _ _ _
    (offsets_distinct x d neg₁ neg₂) f p q t s
#print axioms actual_annulus_exclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
