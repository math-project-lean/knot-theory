import KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

noncomputable section
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

open KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAffineExponentialGaugeUsesThatSameLocalSlice

universe u

theorem the_affine_exponential_gauge_uses_that_same_local_slice :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (rot p.2 z);
    let j := (2 : ℝ) • J;
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (x : X) (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    (∀ p, e p = R (U p)) →
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    (∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) ∧
      (∀ᶠ q : (W × ℝ) × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ R.ker → c z = 0)) ∧
    (∀ᶠ q : (W × ℝ) × X in 𝓝 (0, x),
      q.2 - x ∈ R.ker → G q.1 q.2 - x ∈ R.ker → q.1 = 0) := by
  intro W X _ _ _ _ _ _ d B P J H hH rot a G j V _ _ _ x U R e hU he
  obtain ⟨hzero, hg, L, v, _, _, _, _, _, hd⟩ :=
    the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  have horbit (p : W × ℝ) : HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0 := by
    rw [hU p]
    exact (hd p).2.2 x
  have hs := a_single_invertible_orbit_test_gives_the_unique_smooth_local_slice
    (W × ℝ) X V G x U R e hzero hg horbit he
  refine ⟨hzero, hg, hs, ?_⟩
  obtain ⟨c, _, _, _, huniq, hfix⟩ := hs
  have ht : Tendsto (fun q : (W × ℝ) × X => q.2) (𝓝 (0, x)) (𝓝 x) :=
    continuous_snd.continuousAt
  filter_upwards [huniq, ht.eventually hfix] with q hu hf
  intro hz hgq
  exact (hu hgq).trans (hf hz)

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (rot p.2 z);
    let j := (2 : ℝ) • J;
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (x : X) (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    (∀ p, e p = R (U p)) →
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    (∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) ∧
      (∀ᶠ q : (W × ℝ) × X in 𝓝 (0, x), G q.1 q.2 - x ∈ R.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ R.ker → c z = 0)) ∧
    (∀ᶠ q : (W × ℝ) × X in 𝓝 (0, x),
      q.2 - x ∈ R.ker → G q.1 q.2 - x ∈ R.ker → q.1 = 0) := the_affine_exponential_gauge_uses_that_same_local_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAffineExponentialGaugeUsesThatSameLocalSlice
