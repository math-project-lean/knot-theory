import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FiniteKernelCyclicCentralRepresentation

universe u

open Function
open Module
open scoped _root_.Topology
open scoped InnerProductSpace

set_option autoImplicit false

private theorem iterate_inner {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (t : V ≃ₗᵢ[ℂ] V) (r : ℕ) (x y : V) :
    inner ℂ (Nat.iterate (fun z : V => t z) r x) (Nat.iterate (fun z : V => t z) r y) =
      inner ℂ x y := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply, ih, t.inner_map_map]

run_cmd Lean.logInfo "B446_ORIGINAL_ISOMETRY_ITERATES"

theorem original_finite_kernel_generator_descends_with_central_trace :
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
      ∀ (ν : ℕ), 0 < ν → ∀ t : V ≃ₗᵢ[ℂ] V,
        (∀ x : V, Nat.iterate (fun y : V => t y) ν x = -x) →
        (∀ x : V, Nat.iterate (fun y : V => t y) (2 * ν) x = x) →
        ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) V,
          (∀ (r : ℕ) (x : V), ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x =
            Nat.iterate (fun y : V => t y) r x) ∧
          (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : V),
            inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
          (∀ x : V, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
          LinearMap.trace ℂ V (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
            -(Module.finrank ℂ V : ℂ) := by
  intro V _ _ _ ν hν t hCentral hPeriod
  let e : V ≃ₗ[ℂ] V := t.toLinearEquiv
  have hNatPow (r : ℕ) (x : V) :
      (e ^ r) x = Nat.iterate (fun y : V => t y) r x :=
    LinearEquiv.pow_apply e r x
  have hOrder : e ^ (2 * ν) = 1 := by
    apply LinearEquiv.ext
    intro x
    exact (hNatPow (2 * ν) x).trans (hPeriod x)
  let powers : ℤ →+ Additive (V ≃ₗ[ℂ] V) :=
    (zpowersHom (V ≃ₗ[ℂ] V) e).toAdditiveRight
  have hZPow (r : ℕ) : (powers (r : ℤ)).toMul = e ^ r := by
    change e ^ (r : ℤ) = e ^ r
    exact zpow_natCast e r
  have hPeriodZ : powers ((2 * ν : ℕ) : ℤ) = 0 :=
    (hZPow (2 * ν)).trans hOrder
  let liftInput : { f : ℤ →+ Additive (V ≃ₗ[ℂ] V) // f ((2 * ν : ℕ) : ℤ) = 0 } :=
    ⟨powers, hPeriodZ⟩
  let zAction := ZMod.lift (2 * ν) liftInput
  let forget : (V ≃ₗ[ℂ] V) →* Module.End ℂ V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  let ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) V :=
    forget.comp zAction.toMultiplicativeLeft
  have hAction (r : ℕ) (x : V) :
      ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x =
        Nat.iterate (fun y : V => t y) r x := by
    have hLift : zAction (r : ZMod (2 * ν)) = powers (r : ℤ) := by
      simpa only [Int.cast_natCast] using (ZMod.lift_coe (2 * ν) liftInput (r : ℤ))
    change (zAction (r : ZMod (2 * ν))).toMul x = _
    rw [hLift, hZPow]
    exact hNatPow r x
  have hUnitary (g : Multiplicative (ZMod (2 * ν))) (x y : V) :
      inner ℂ (ρ g x) (ρ g y) = inner ℂ x y := by
    have hNeZero : NeZero (2 * ν) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hν)⟩
    let r : ℕ := g.toAdd.val
    have hg : Multiplicative.ofAdd (r : ZMod (2 * ν)) = g :=
      congrArg Multiplicative.ofAdd (@ZMod.natCast_zmod_val (2 * ν) hNeZero g.toAdd)
    calc
      _ = inner ℂ (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x)
          (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) y) := by rw [hg]
      _ = _ := by simp only [hAction, iterate_inner]
  have hCenter (x : V) : ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x :=
    (hAction ν x).trans (hCentral x)
  have hNegId : ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) = -(LinearMap.id : Module.End ℂ V) := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.neg_apply, LinearMap.id_apply] using hCenter x
  refine ⟨ρ, hAction, hUnitary, hCenter, ?_⟩
  rw [hNegId, map_neg, LinearMap.trace_id]

end KnotHolonomy.ProofExecution20261113.FiniteKernelCyclicCentralRepresentation

run_cmd Lean.logInfo "B446_SOURCE_EOF"
