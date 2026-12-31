import KnotHolonomy.ProofExecution20261021.Task0304OrientedScalarSmoothLocalInverse
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304OrientedRoundingEndpointInverses

open Set Manifold
open Task0304OrientedScalarSmoothLocalInverse

/-- A normalized increasing scalar inverse, including both closed half-interval orders. -/
def PositiveScalarEndpointInverse (f : ℝ → ℝ) (x b d : ℝ) : Prop :=
  ∃ (eta : ℝ) (heta : 0 < eta), eta < b ∧
    ∃ V : TopologicalSpace.Opens ℝ, x ∈ V ∧
      (V : Set ℝ) ⊆ Set.Ioo (x - d) (x + d) ∧
      let T : TopologicalSpace.Opens ℝ :=
        ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
      ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
        (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = x ∧
        (∀ s : ↥T, f (rho s) = s.val) ∧
        (∀ y : ↥V, (rho.symm y : ℝ) = f y) ∧
        (∀ s : ↥T,
          (s.val < 0 ↔ (rho s : ℝ) < x) ∧
          (s.val ≤ 0 ↔ (rho s : ℝ) ≤ x) ∧
          (0 ≤ s.val ↔ x ≤ (rho s : ℝ)))

/-- A normalized decreasing scalar inverse, including both closed half-interval orders. -/
def NegativeScalarEndpointInverse (f : ℝ → ℝ) (x b d : ℝ) : Prop :=
  ∃ (eta : ℝ) (heta : 0 < eta), eta < b ∧
    ∃ V : TopologicalSpace.Opens ℝ, x ∈ V ∧
      (V : Set ℝ) ⊆ Set.Ioo (x - d) (x + d) ∧
      let T : TopologicalSpace.Opens ℝ :=
        ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
      ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
        (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = x ∧
        (∀ s : ↥T, f (rho s) = s.val) ∧
        (∀ y : ↥V, (rho.symm y : ℝ) = f y) ∧
        (∀ s : ↥T,
          (s.val < 0 ↔ x < (rho s : ℝ)) ∧
          (s.val ≤ 0 ↔ x ≤ (rho s : ℝ)) ∧
          (0 ≤ s.val ↔ (rho s : ℝ) ≤ x))

private theorem le_iff_of_lt_iff_and_eq_iff (s a b : ℝ)
    (hlt : s < 0 ↔ a < b) (heq : s = 0 ↔ a = b) :
    s ≤ 0 ↔ a ≤ b := by
  constructor
  · intro hs
    obtain hs | hs := lt_or_eq_of_le hs
    · exact (hlt.mp hs).le
    · exact (heq.mp hs).le
  · intro hab
    obtain hab | hab := lt_or_eq_of_le hab
    · exact (hlt.mpr hab).le
    · exact (heq.mpr hab).le

/-- The accepted local inverse specialized to a strictly positive derivative. -/
theorem positive_scalar_endpoint_inverse
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x b d : ℝ)
    (hx : f x = 0) (hdf : 0 < deriv f x) (hb : 0 < b) (hd : 0 < d) :
    PositiveScalarEndpointInverse f x b d := by
  obtain ⟨eta, heta, hetab, V, hxV, hVwindow,
    rho, hzero, hright, hleft, hpos, _⟩ :=
    oriented_scalar_smooth_local_inverse f hf x b d hx (ne_of_gt hdf) hb hd
  refine ⟨eta, heta, hetab, V, hxV, hVwindow, rho, hzero, hright, hleft, ?_⟩
  intro s
  obtain ⟨hlt, hge⟩ := hpos hdf s
  have heq : s.val = 0 ↔ (rho s : ℝ) = x := by
    constructor
    · intro hs
      have hs0 : s = ⟨0, by constructor <;> linarith⟩ := Subtype.ext hs
      simpa only [hs0] using hzero
    · intro hs
      calc
        s.val = f (rho s) := (hright s).symm
        _ = f x := congrArg f hs
        _ = 0 := hx
  exact ⟨hlt, le_iff_of_lt_iff_and_eq_iff s.val (rho s) x hlt heq, hge⟩

/-- The accepted local inverse specialized to a strictly negative derivative. -/
theorem negative_scalar_endpoint_inverse
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x b d : ℝ)
    (hx : f x = 0) (hdf : deriv f x < 0) (hb : 0 < b) (hd : 0 < d) :
    NegativeScalarEndpointInverse f x b d := by
  obtain ⟨eta, heta, hetab, V, hxV, hVwindow,
    rho, hzero, hright, hleft, _, hneg⟩ :=
    oriented_scalar_smooth_local_inverse f hf x b d hx (ne_of_lt hdf) hb hd
  refine ⟨eta, heta, hetab, V, hxV, hVwindow, rho, hzero, hright, hleft, ?_⟩
  intro s
  obtain ⟨hlt, hge⟩ := hneg hdf s
  have heq : s.val = 0 ↔ x = (rho s : ℝ) := by
    constructor
    · intro hs
      have hs0 : s = ⟨0, by constructor <;> linarith⟩ := Subtype.ext hs
      simpa only [hs0] using hzero.symm
    · intro hs
      calc
        s.val = f (rho s) := (hright s).symm
        _ = f x := congrArg f hs.symm
        _ = 0 := hx
  exact ⟨hlt, le_iff_of_lt_iff_and_eq_iff s.val x (rho s) hlt heq, hge⟩

/-- Both inverses refer to the supplied curve itself. No new curve is chosen. -/
theorem oriented_rounding_endpoint_inverses
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hF : 0 < deriv (fun r : ℝ => (c r).1) 1)
    (hS : deriv (fun r : ℝ => (c r).2) (-1) < 0)
    (bF bS dF dS : ℝ)
    (hbF : 0 < bF) (hbS : 0 < bS) (hdF : 0 < dF) (hdS : 0 < dS) :
    PositiveScalarEndpointInverse (fun r : ℝ => (c r).1 - (c 1).1) 1 bF dF ∧
    NegativeScalarEndpointInverse (fun r : ℝ => (c r).2 - (c (-1)).2) (-1) bS dS := by
  constructor
  · apply positive_scalar_endpoint_inverse
      (fun r : ℝ => (c r).1 - (c 1).1) (hc.fst.sub contDiff_const) 1 bF dF
    · simp only [sub_self]
    · simpa only [deriv_sub_const] using hF
    · exact hbF
    · exact hdF
  · apply negative_scalar_endpoint_inverse
      (fun r : ℝ => (c r).2 - (c (-1)).2) (hc.snd.sub contDiff_const) (-1) bS dS
    · simp only [sub_self]
    · simpa only [deriv_sub_const] using hS
    · exact hbS
    · exact hdS

/-- Apply the two-endpoint producer to the exact oriented-profile derivative facts.
This is parametrized by the already chosen profile, so an original geometric caller
can retain its existential curve, placement data, and compact-annulus witness. -/
theorem oriented_rounding_endpoint_inverses_of_profile
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hF : ∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r)
    (hS : ∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0)
    (bF bS dF dS : ℝ)
    (hbF : 0 < bF) (hbS : 0 < bS) (hdF : 0 < dF) (hdS : 0 < dS) :
    PositiveScalarEndpointInverse (fun r : ℝ => (c r).1 - (c 1).1) 1 bF dF ∧
    NegativeScalarEndpointInverse (fun r : ℝ => (c r).2 - (c (-1)).2) (-1) bS dS := by
  exact oriented_rounding_endpoint_inverses c hc
    (hF 1 (by norm_num)) (hS (-1) (by norm_num))
    bF bS dF dS hbF hbS hdF hdS

end KnotHolonomy.ProofExecution20261021.Task0304OrientedRoundingEndpointInverses
