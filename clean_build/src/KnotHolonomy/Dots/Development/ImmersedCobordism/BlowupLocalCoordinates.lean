import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupProjector

/-! # Actual inverse coordinate maps for the two local blow-up charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- The first chart's graph satisfies the actual projector equation. -/
theorem northGraph_mem (z u : ℂ) : ((u, u * z), northSphere z) ∈ localBlowupSet := by
  apply (localBlowup_mem_iff _).mpr
  have hp : 1 + (blowupHeight (northSphere z) : ℂ) = ((2 / (1 + Complex.normSq z) : ℝ) : ℂ) := by
    exact_mod_cast northSphere_one_add_height z
  have hm : 1 - (blowupHeight (northSphere z) : ℂ) =
      ((2 / (1 + Complex.normSq z) : ℝ) : ℂ) * (Complex.normSq z : ℂ) := by
    have h : 1 - blowupHeight (northSphere z) = (2 / (1 + Complex.normSq z)) * Complex.normSq z := by
      rw [northSphere_one_sub_height]
      ring
    exact_mod_cast h
  constructor
  · change (1 - (blowupHeight (northSphere z) : ℂ)) * u = star (blowupComplex (northSphere z)) * (u * z)
    rw [hm, northSphere_complex, star_mul,
      show star ((2 / (1 + Complex.normSq z) : ℝ) : ℂ) = ((2 / (1 + Complex.normSq z) : ℝ) : ℂ)
        from Complex.conj_ofReal _, Complex.normSq_eq_conj_mul_self]
    rw [Complex.star_def]
    ring
  · change (1 + (blowupHeight (northSphere z) : ℂ)) * (u * z) = blowupComplex (northSphere z) * u
    rw [hp, northSphere_complex]
    ring

/-- Swapping the two complex coordinates corresponds to the checked sphere half-turn. -/
theorem localBlowup_mem_swap (z : ℂ × ℂ) (s : BlowupSphere) :
    (z, s) ∈ localBlowupSet ↔ ((z.2, z.1), sphereFlip s) ∈ localBlowupSet := by
  simp only [localBlowup_mem_iff, sphereFlip_height, sphereFlip_complex, Complex.ofReal_neg,
    sub_neg_eq_add, ← sub_eq_add_neg, star_star]
  exact and_comm

/-- Actual first chart parameterization; order is (complex base, complex fiber). -/
def northBlowupFrom (v : ℂ × ℂ) : LocalBlowup :=
  ⟨((v.2, v.2 * v.1), northSphere v.1), northGraph_mem v.1 v.2⟩

def northBlowupTo (x : LocalBlowup) : ℂ × ℂ := (northSlope x.val.2, x.val.1.1)

@[simp] theorem northBlowupTo_from (v : ℂ × ℂ) : northBlowupTo (northBlowupFrom v) = v := by
  simp [northBlowupTo, northBlowupFrom]

theorem northBlowupFrom_to (x : LocalBlowup) (hx : blowupHeight x.val.2 ≠ -1) :
    northBlowupFrom (northBlowupTo x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · have heq := (localBlowup_mem_iff x.val).mp x.property |>.2
      have hc : (1 + (blowupHeight x.val.2 : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1 : ℝ) + blowupHeight x.val.2 ≠ 0 by intro h; apply hx; linarith)
      change x.val.1.1 * (blowupComplex x.val.2 / ((1 + blowupHeight x.val.2 : ℝ) : ℂ)) = x.val.1.2
      push_cast
      calc
        x.val.1.1 * (blowupComplex x.val.2 / (1 + (blowupHeight x.val.2 : ℂ))) =
            (blowupComplex x.val.2 * x.val.1.1) / (1 + (blowupHeight x.val.2 : ℂ)) := by ring
        _ = x.val.1.2 := (div_eq_iff hc).mpr (by simpa only [mul_comm] using heq.symm)

  · exact northSphere_northSlope x.val.2 hx

/-- The second graph is derived by the actual coordinate swap and sphere half-turn. -/
theorem southGraph_mem (z u : ℂ) : ((z * u, u), southSphere z) ∈ localBlowupSet := by
  simpa only [southSphere, mul_comm] using (localBlowup_mem_swap (u, u * z) (northSphere z)).mp (northGraph_mem z u)

def southBlowupFrom (v : ℂ × ℂ) : LocalBlowup :=
  ⟨((v.1 * v.2, v.2), southSphere v.1), southGraph_mem v.1 v.2⟩

def southBlowupTo (x : LocalBlowup) : ℂ × ℂ := (southSlope x.val.2, x.val.1.2)

@[simp] theorem southBlowupTo_from (v : ℂ × ℂ) : southBlowupTo (southBlowupFrom v) = v := by
  simp [southBlowupTo, southBlowupFrom]

theorem southBlowupFrom_to (x : LocalBlowup) (hx : blowupHeight x.val.2 ≠ 1) :
    southBlowupFrom (southBlowupTo x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · have heq := (localBlowup_mem_iff x.val).mp x.property |>.1
      have hc : (1 - (blowupHeight x.val.2 : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1 : ℝ) - blowupHeight x.val.2 ≠ 0 by intro h; apply hx; linarith)
      change southSlope x.val.2 * x.val.1.2 = x.val.1.1
      rw [southSlope_formula]
      push_cast
      calc
        (star (blowupComplex x.val.2) / (1 - (blowupHeight x.val.2 : ℂ))) * x.val.1.2 =
            (star (blowupComplex x.val.2) * x.val.1.2) / (1 - (blowupHeight x.val.2 : ℂ)) := by ring
        _ = x.val.1.1 := (div_eq_iff hc).mpr (by simpa only [mul_comm] using heq.symm)
    · rfl
  · exact southSphere_southSlope x.val.2 hx

end KnotHolonomy.Dots.Development.ImmersedCobordism
