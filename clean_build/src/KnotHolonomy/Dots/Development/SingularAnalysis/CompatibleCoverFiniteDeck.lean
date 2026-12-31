import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFibers
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Genuine finite deck groups and literal punctured fibers of the existing
normal map, with the full-SU2 isotropy homomorphism retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.SU2Characters
open NormalCone

/-- The actual subgroup of unit-circle rotations over the degree-n normal map. -/
def deckSubgroup (n : ℕ) : Subgroup Circle where
  carrier := {c | c^n=1}
  one_mem' := one_pow n
  mul_mem' ha hb := by rw [mem_ofPred_eq, mul_pow, ha, hb, mul_one]
  inv_mem' ha := by rw [mem_ofPred_eq, inv_pow, ha, inv_one]

/-- Its literal full-SU2 isotropy character, retaining central signs. -/
def deckHom (n ell : ℕ) : deckSubgroup n →* SU2 where
  toFun c := deckGauge ell c
  map_one' := deckGauge_one ell
  map_mul' c d := deckGauge_mul ell c d

/-- The actual rotation subgroup is finite, by injection into genuine complex roots of unity. -/
theorem deckSubgroup_finite {n : ℕ} (hn : n ≠ 0) : Finite (deckSubgroup n) := by
  let : NeZero n := ⟨hn⟩
  let j : deckSubgroup n → rootsOfUnity n ℂ := fun c =>
    rootsOfUnity.mkOfPowEq (c.val : ℂ) (by
      have hc : c.val^n=1 := c.property
      simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun a : Circle => (a : ℂ)) hc)
  apply Finite.of_injective j
  intro c d h
  apply Subtype.ext
  apply Circle.ext
  exact congrArg (fun a : rootsOfUnity n ℂ => ((a : ℂˣ) : ℂ)) h

/-- A punctured rotation orbit is free on the actual normal plane. -/
theorem normalRotation_orbit_injective {z : E2} (hz : z ≠ 0) :
    Injective (fun c : Circle => normalRotation c z) := by
  intro c d h
  have hp := congrArg normalPhase h
  rw [normalPhase_rotation c hz, normalPhase_rotation d hz] at hp
  exact mul_right_cancel hp

/-- Exact actual fiber set, without using an abstract cover axiom. -/
theorem coverMap_fiber_eq_range (n : ℕ) {z : E2} (hz : z ≠ 0) :
    {w : E2 | coverMap n w = coverMap n z} =
      range (fun c : deckSubgroup n => normalRotation c z) := by
  ext w
  rw [mem_ofPred_eq, coverMap_fiber_iff n hz]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c,hc⟩,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,c.property,rfl⟩

/-- Every actual punctured fiber is finite for a nonzero degree. -/
theorem coverMap_fiber_finite {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) :
    Set.Finite {w : E2 | coverMap n w = coverMap n z} := by
  let : Finite (deckSubgroup n) := deckSubgroup_finite hn
  rw [coverMap_fiber_eq_range n hz]
  exact Set.finite_range _

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
