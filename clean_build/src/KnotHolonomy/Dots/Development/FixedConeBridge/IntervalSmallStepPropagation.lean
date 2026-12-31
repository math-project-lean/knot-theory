import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-! Actual propagation along a fixed real interval from one baseline.
The same finite coefficient controls every short step. Connectedness chains
the local implications and includes the zero-coefficient case automatically;
no density of compatible rational points is asserted or used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace KnotHolonomy.Dots.Development.FixedConeBridge

/-- A property stable under all sufficiently small steps in one real interval
propagates from one point to the whole interval. Any real coefficient is
allowed, so in particular the nonnegative and zero cases need no split. -/
theorem interval_small_step_propagation (P : ℝ → Prop) (c : ℝ) {a b q : ℝ}
    (hq : q ∈ Icc a b) (hPq : P q)
    (hstep : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |y - x| * c < 1 → P x → P y) :
    ∀ y ∈ Icc a b, P y := by
  have hlocal (x : ℝ) (hx : x ∈ Icc a b) :
      ∀ᶠ y in 𝓝[Icc a b] x, (P x → P y) ∧ (P y → P x) := by
    have hopen : IsOpen {y : ℝ | |y - x| * c < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have hnear : ∀ᶠ y in 𝓝 x, |y - x| * c < 1 := hopen.mem_nhds (by simp)
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hys
    refine ⟨hstep x hx y hys hy,hstep y hys x hx ?_⟩
    simpa only [abs_sub_comm x y] using hy
  intro y hy
  have h := (isPreconnected_Icc : IsPreconnected (Icc a b)).induction₂'
    (fun x y => P x → P y) hlocal
    (fun _ _ _ _ _ _ hxy hyz hPx => hyz (hxy hPx)) hq hy
  exact h hPq

end KnotHolonomy.Dots.Development.FixedConeBridge
