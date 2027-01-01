import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact finite-fibre exhaustion and the distinct original cyclic angles.
The geometric callers must supply their actual local points and actual
global fibre enumeration; no measure, metric or covering law is assumed
here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
open Set Function

namespace P053.FiniteFibreExhaustion

/-- A finite enumeration containing equally many distinct local points
contains no additional point. Its own enumeration need not be injective. -/
theorem range_eq {G X : Type*} [Finite G] (localPoints globalPoints : G → X)
    (hinj : Injective localPoints)
    (hsub : range localPoints ⊆ range globalPoints) :
    range localPoints = range globalPoints := by
  classical
  have hc : ∀ g, ∃ k, globalPoints k = localPoints g :=
    fun g => hsub ⟨g,rfl⟩
  choose f hf using hc
  have hfi : Injective f := by
    intro g h he
    apply hinj
    exact (hf g).symm.trans ((congrArg globalPoints he).trans (hf h))
  have hfs : Surjective f := Finite.surjective_of_injective hfi
  apply Subset.antisymm hsub
  rintro x ⟨g,rfl⟩
  obtain ⟨k,hk⟩ := hfs g
  exact ⟨k,(hf k).symm.trans (congrArg globalPoints hk)⟩

/-- The actual local points exhaust an actual fibre once they are
distinct and the global fibre has the given finite enumeration. -/
theorem fibre_eq_range {G X B : Type*} [Finite G] (π : X → B) (b : B)
    (localPoints globalPoints : G → X)
    (hinj : Injective localPoints)
    (hlocal : ∀ g, π (localPoints g) = b)
    (hglobal : ∀ x, π x = b → x ∈ range globalPoints) :
    π ⁻¹' {b} = range localPoints := by
  have hsub : range localPoints ⊆ range globalPoints := by
    rintro x ⟨g,rfl⟩
    exact hglobal _ (hlocal g)
  have he := range_eq localPoints globalPoints hinj hsub
  apply Subset.antisymm
  · intro x hx
    rw [he]
    exact hglobal x hx
  · rintro x ⟨g,rfl⟩
    exact hlocal g

/-- Distinctness of the precise standard cyclic angles, before any
geometric rotation or local chart is applied. -/
theorem cyclic_angles_injective (n : ℕ) (hn : 0 < n) :
    Injective (fun k : ZMod n => Circle.exp (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro g h he
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htwo : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm : (g.val : ℝ) = (h.val : ℝ) + (k : ℝ) * (n : ℝ) := by
    have hm0 := congrArg (fun t : ℝ => t * (n : ℝ)) hk
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp [hn0] at hm0
    nlinarith
  have hg0 : (0 : ℝ) ≤ g.val := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h.val := Nat.cast_nonneg _
  have hgN : (g.val : ℝ) < n := Nat.cast_lt.mpr (ZMod.val_lt g)
  have hhN : (h.val : ℝ) < n := Nat.cast_lt.mpr (ZMod.val_lt h)
  have hklo : (-1 : ℝ) < k := by
    by_contra hklo
    have hkle : (k : ℝ) ≤ -1 := le_of_not_gt hklo
    have hp := mul_le_mul_of_nonneg_right hkle hnR.le
    nlinarith
  have hkhi : (k : ℝ) < 1 := by
    by_contra hkhi
    have hkle : (1 : ℝ) ≤ k := le_of_not_gt hkhi
    have hp := mul_le_mul_of_nonneg_right hkle hnR.le
    nlinarith
  have hkloZ : (-1 : ℤ) < k := by exact_mod_cast hklo
  have hkhiZ : k < (1 : ℤ) := by exact_mod_cast hkhi
  have hk0 : k = 0 := by omega
  rw [hk0,Int.cast_zero,zero_mul,add_zero] at hm
  exact (ZMod.val_injective n) (by exact_mod_cast hm)

#print axioms range_eq
#print axioms fibre_eq_range
#print axioms cyclic_angles_injective
end P053.FiniteFibreExhaustion
