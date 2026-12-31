import KnotHolonomy.ProofExecution20261113.OriginalOneReflectedColorEncodesTheFourActualWeakScalarPairings

noncomputable section

open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFourScalarProbesGiveTheVectorEquationOnTheWindow

private theorem sum_scalar_identities (ν : Measure V) (d : V → ℝ)
    (l r : Fin 3 → V → ℝ)
    (hd : Integrable d ν) (hd0 : (∫ w, d w ∂ν) = 0)
    (ht : ∀ t, Integrable (l t) ν ∧ Integrable (r t) ν ∧
      (∫ w, l t w ∂ν) = ∫ w, r t w ∂ν) :
    Integrable (fun w => d w + ∑ t, l t w) ν ∧
      Integrable (fun w => ∑ t, r t w) ν ∧
      (∫ w, d w + ∑ t, l t w ∂ν) = ∫ w, ∑ t, r t w ∂ν := by
  have hl := integrable_finsetSum (f := l) Finset.univ (fun t _ => (ht t).1)
  have hr := integrable_finsetSum (f := r) Finset.univ (fun t _ => (ht t).2.1)
  refine ⟨hd.add hl, hr, ?_⟩
  rw [integral_add hd hl, hd0, zero_add,
    integral_finsetSum Finset.univ (fun t _ => (ht t).1),
    integral_finsetSum Finset.univ (fun t _ => (ht t).2.1)]
  exact Finset.sum_congr rfl (fun t _ => (ht t).2.2)

/-- Every colour-zero coordinate is a test on the original window.
The other colours are unrestricted in the vector test. -/
theorem the_same_four_scalar_probes_give_the_vector_equation_on_the_window :
    ∀ (U : Set V) (E : Fin 4 → V) (s : ℝ) (H : V → G4)
    (Q : V → Fin 3 → Fin 4 → Fin 4 → ℝ) (L : V → Fin 3 → Fin 4 → ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) →
  (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) U) →
  (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) U) →
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  let D := fun (w : V) (i k : Fin 4) => Fin.cases
    (0 : ℝ) (fun t => R i * s * L w t i) k;
  let B := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0);
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V,
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let J := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (J φ) ν ∧ (∫ w, J φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ K →
  let g := fun w : V => ⟪(∑ j, A w j (fderiv ℝ v w (E j))) + B w (v w), Y w⟫_ℝ;
  let a := fun w : V => ⟪v w, f w⟫_ℝ;
  Integrable g ν ∧ Integrable a ν ∧ (∫ w, g w ∂ν) = ∫ w, a w ∂ν := by
  intro U E s H Q L hH hQ hL R P A D B Z h K ν Y f J T htest
  have heq :=
    OriginalOneReflectedColorEncodesTheFourActualWeakScalarPairings.one_reflected_color_encodes_the_four_actual_weak_scalar_pairings
      U E s H Q L hH hQ hL
  refine ⟨heq.1, heq.2.1, ?_⟩
  intro v hv hc hs g a
  let ψ := fun (k : Fin 4) (w : V) => (v w).ofLp (0,k)
  have hψ (k : Fin 4) : ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
      tsupport (ψ k) ⊆ K := by
    let πk : C →L[ℝ] ℝ := EuclideanSpace.proj (0,k)
    exact ⟨πk.contDiff.comp hv, hc.comp_left (map_zero πk),
      (tsupport_comp_subset (map_zero πk) v).trans hs⟩
  have hscalar := fun k => htest (ψ k) (hψ k).1 (hψ k).2.1 (hψ k).2.2
  have hpair := heq.2.2 Z h v hv
  have hg : g = fun w => J (ψ 0) w + ∑ t : Fin 3, T t (ψ t.succ) w :=
    funext fun w => (hpair w).1
  have ha : a = fun w => ∑ t : Fin 3, ψ t.succ w * h w t :=
    funext fun w => (hpair w).2
  rw [hg, ha]
  exact sum_scalar_identities ν (J (ψ 0)) (fun t => T t (ψ t.succ))
    (fun t w => ψ t.succ w * h w t) (hscalar 0).1 (hscalar 0).2.1
    (fun t => (hscalar t.succ).2.2 t)

private theorem checkedExpected :
  ∀ (U : Set V) (E : Fin 4 → V) (s : ℝ) (H : V → G4)
    (Q : V → Fin 3 → Fin 4 → Fin 4 → ℝ) (L : V → Fin 3 → Fin 4 → ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) →
  (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) U) →
  (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) U) →
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  let D := fun (w : V) (i k : Fin 4) => Fin.cases
    (0 : ℝ) (fun t => R i * s * L w t i) k;
  let B := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0);
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V,
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let J := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (J φ) ν ∧ (∫ w, J φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ K →
  let g := fun w : V => ⟪(∑ j, A w j (fderiv ℝ v w (E j))) + B w (v w), Y w⟫_ℝ;
  let a := fun w : V => ⟪v w, f w⟫_ℝ;
  Integrable g ν ∧ Integrable a ν ∧ (∫ w, g w ∂ν) = ∫ w, a w ∂ν := the_same_four_scalar_probes_give_the_vector_equation_on_the_window

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFourScalarProbesGiveTheVectorEquationOnTheWindow
