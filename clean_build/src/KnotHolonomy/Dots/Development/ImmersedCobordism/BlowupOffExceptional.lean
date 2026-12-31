import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLocalManifold

/-! # Constructed inverse of the actual blowdown away from its exceptional fiber -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupComplex_zero_of_height_pole (s : BlowupSphere) (h : blowupHeight s = 1 ∨ blowupHeight s = -1) :
    blowupComplex s = 0 := by
  have hh := blowupSphere_relation s
  rcases h with h | h <;> rw [h] at hh <;> norm_num at hh <;> exact hh

theorem northBlowup_source_of_first_ne_zero (x : LocalBlowup) (hx : (localBlowdown x).1 ≠ 0) :
    x ∈ northBlowupChart.source := by
  intro h
  have hb := blowupComplex_zero_of_height_pole x.val.2 (Or.inr h)
  have heq := (localBlowup_mem_iff x.val).mp x.property |>.1
  rw [h, hb] at heq
  norm_num at heq
  exact hx heq

theorem southBlowup_source_of_second_ne_zero (x : LocalBlowup) (hx : (localBlowdown x).2 ≠ 0) :
    x ∈ southBlowupChart.source := by
  intro h
  have hb := blowupComplex_zero_of_height_pole x.val.2 (Or.inl h)
  have heq := (localBlowup_mem_iff x.val).mp x.property |>.2
  rw [h, hb] at heq
  norm_num at heq
  exact hx heq

theorem northBlowupFrom_of_blowdown (x : LocalBlowup) (hx : (localBlowdown x).1 ≠ 0) :
    northBlowupFrom ((localBlowdown x).2 / (localBlowdown x).1, (localBlowdown x).1) = x := by
  have hs := northBlowup_source_of_first_ne_zero x hx
  have heq := northBlowupFrom_to x hs
  have hf := congrArg (fun y : LocalBlowup => y.val.1.2) heq
  have hslope : (localBlowdown x).2 / (localBlowdown x).1 = northSlope x.val.2 := by
    apply (div_eq_iff hx).mpr
    simpa only [northBlowupFrom, northBlowupTo, localBlowdown, mul_comm] using hf.symm
  rw [hslope]
  exact heq

theorem southBlowupFrom_of_blowdown (x : LocalBlowup) (hx : (localBlowdown x).2 ≠ 0) :
    southBlowupFrom ((localBlowdown x).1 / (localBlowdown x).2, (localBlowdown x).2) = x := by
  have hs := southBlowup_source_of_second_ne_zero x hx
  have heq := southBlowupFrom_to x hs
  have hf := congrArg (fun y : LocalBlowup => y.val.1.1) heq
  have hslope : (localBlowdown x).1 / (localBlowdown x).2 = southSlope x.val.2 := by
    apply (div_eq_iff hx).mpr
    exact hf.symm
  rw [hslope]
  exact heq

/-- An explicit inverse selected by a nonzero coordinate; both branches are
proved to agree wherever both coordinates are nonzero. The value at zero is
irrelevant and is never asserted to invert blowdown there. -/
def localBlowdownInverse (z : ℂ × ℂ) : LocalBlowup :=
  if z.1 ≠ 0 then northBlowupFrom (z.2 / z.1, z.1) else southBlowupFrom (z.1 / z.2, z.2)

theorem localBlowdown_inverse (z : ℂ × ℂ) (hz : z ≠ 0) :
    localBlowdown (localBlowdownInverse z) = z := by
  unfold localBlowdownInverse
  split_ifs with h0
  · change (z.1, z.1 * (z.2 / z.1)) = z
    rw [mul_div_cancel₀ _ h0]
  · have h1 : z.2 ≠ 0 := by intro h; apply hz; exact Prod.ext (not_not.mp h0) h
    change ((z.1 / z.2) * z.2, z.2) = z
    rw [div_mul_cancel₀ _ h1]

theorem localBlowdownInverse_blowdown (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    localBlowdownInverse (localBlowdown x) = x := by
  unfold localBlowdownInverse
  split_ifs with h0
  · exact northBlowupFrom_of_blowdown x h0
  · have h1 : (localBlowdown x).2 ≠ 0 := by
      intro h
      apply hx
      exact Prod.ext (not_not.mp h0) h
    exact southBlowupFrom_of_blowdown x h1

theorem localBlowdownInverse_eq_north (z : ℂ × ℂ) (h0 : z.1 ≠ 0) :
    localBlowdownInverse z = northBlowupFrom (z.2 / z.1, z.1) := by
  simp only [localBlowdownInverse, ite_eq_left h0]

theorem localBlowdownInverse_eq_south (z : ℂ × ℂ) (h1 : z.2 ≠ 0) :
    localBlowdownInverse z = southBlowupFrom (z.1 / z.2, z.2) := by
  have hz : z ≠ 0 := by intro h; apply h1; exact congrArg Prod.snd h
  have hb := localBlowdown_inverse z hz
  have hh := southBlowupFrom_of_blowdown (localBlowdownInverse z) (by rwa [hb])
  rw [hb] at hh
  exact hh.symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
