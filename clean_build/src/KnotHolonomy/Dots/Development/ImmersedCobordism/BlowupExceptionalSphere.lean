import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowdownDiffeomorphism

/-! # The actual exceptional sphere and separated lifts of both coordinate axes -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Every sphere direction lies over the actual zero vector. -/
def exceptionalPoint (s : BlowupSphere) : LocalBlowup :=
  ⟨((0, 0), s), (localBlowup_mem_iff _).mpr ⟨by simp, by simp⟩⟩

@[simp] theorem localBlowdown_exceptionalPoint (s : BlowupSphere) : localBlowdown (exceptionalPoint s) = 0 := rfl

def exceptionalFiber : Set LocalBlowup := {x | localBlowdown x = 0}

theorem exceptionalPoint_continuous : Continuous exceptionalPoint :=
  (continuous_const.prodMk continuous_id).subtype_mk _

/-- An actual homeomorphism, not a mere set equivalence, identifies the zero fiber with round S². -/
def exceptionalSphereHomeomorph : BlowupSphere ≃ₜ exceptionalFiber where
  toEquiv :=
    { toFun := fun s => ⟨exceptionalPoint s, rfl⟩
      invFun := fun x => x.val.val.2
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact x.property.symm
        · rfl }
  continuous_toFun := exceptionalPoint_continuous.subtype_mk _
  continuous_invFun := localBlowupSphere_continuous.comp continuous_subtype_val

theorem exceptionalFiber_isCompact : IsCompact exceptionalFiber := by
  have hi : exceptionalFiber = range exceptionalPoint := by
    ext x
    constructor
    · intro hx
      refine ⟨x.val.2, ?_⟩
      apply Subtype.ext
      exact Prod.ext hx.symm rfl
    · rintro ⟨s, rfl⟩
      rfl
  rw [hi]
  exact isCompact_range exceptionalPoint_continuous

/-- The first coordinate axis lifts through the north chart, including the origin. -/
def firstAxisLift (u : ℂ) : LocalBlowup := northBlowupFrom (0, u)

/-- The second coordinate axis lifts through the south chart, including the origin. -/
def secondAxisLift (u : ℂ) : LocalBlowup := southBlowupFrom (0, u)

@[simp] theorem localBlowdown_firstAxisLift (u : ℂ) : localBlowdown (firstAxisLift u) = (u, 0) := by
  simp [localBlowdown, firstAxisLift, northBlowupFrom]

@[simp] theorem localBlowdown_secondAxisLift (u : ℂ) : localBlowdown (secondAxisLift u) = (0, u) := by
  simp [localBlowdown, secondAxisLift, southBlowupFrom]

theorem firstAxisLift_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ firstAxisLift :=
  northBlowupFrom_smooth.comp
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun u : ℂ => ((0 : ℂ), u))).contMDiff)

theorem secondAxisLift_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ secondAxisLift :=
  southBlowupFrom_smooth.comp
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun u : ℂ => ((0 : ℂ), u))).contMDiff)

theorem firstAxisLift_injective : Injective firstAxisLift := by
  intro u v h
  have hh := congrArg (fun x => (localBlowdown x).1) h
  simpa only [localBlowdown_firstAxisLift] using hh

theorem secondAxisLift_injective : Injective secondAxisLift := by
  intro u v h
  have hh := congrArg (fun x => (localBlowdown x).2) h
  simpa only [localBlowdown_secondAxisLift] using hh

/-- The two actual lifted axes remain disjoint at zero: their sphere directions
are the opposite poles. No self-intersection cancellation is assumed. -/
theorem axisLift_ranges_disjoint : Disjoint (range firstAxisLift) (range secondAxisLift) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, h⟩
  have hh := congrArg (fun x : LocalBlowup => blowupHeight x.val.2) h
  norm_num [firstAxisLift, secondAxisLift, northBlowupFrom, southBlowupFrom,
    southSphere] at hh

theorem firstAxisLift_mem_exceptional_iff (u : ℂ) : firstAxisLift u ∈ exceptionalFiber ↔ u = 0 := by
  change localBlowdown (firstAxisLift u) = 0 ↔ u = 0
  simp

theorem secondAxisLift_mem_exceptional_iff (u : ℂ) : secondAxisLift u ∈ exceptionalFiber ↔ u = 0 := by
  change localBlowdown (secondAxisLift u) = 0 ↔ u = 0
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
