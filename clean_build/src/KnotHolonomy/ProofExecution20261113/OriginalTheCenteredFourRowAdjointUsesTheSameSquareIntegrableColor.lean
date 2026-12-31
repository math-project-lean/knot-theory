import KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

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

open private affine_window_map from KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCenteredFourRowAdjointUsesTheSameSquareIntegrableColor

private theorem pull_square_integrable_color
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (hK : MeasurableSet K)
    (Y f : V → C) :
    let φ := fun z : V => x + J z
    let ν := volume.restrict K
    let ν' := volume.restrict (φ ⁻¹' K)
    MemLp Y 2 ν → MemLp f 2 ν →
    MemLp (Y ∘ φ) 2 ν' ∧ MemLp (f ∘ φ) 2 ν' := by
  intro φ ν ν' hY hf
  obtain ⟨c, _, hmap⟩ := affine_window_map x J K hK
  have hm : Measure.map φ ν' = ENNReal.ofReal c • ν := hmap
  have hφ : Measurable φ :=
    (continuous_const.add J.continuous).measurable
  have pull (g : V → C) (hg : MemLp g 2 ν) : MemLp (g ∘ φ) 2 ν' := by
    have hmg : MemLp g 2 (Measure.map φ ν') := by
      rw [hm]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    exact hmg.comp_of_map hφ.aemeasurable
  exact ⟨pull Y hY, pull f hf⟩

private theorem centered_closed_ball
    (x : V) (J : V ≃L[ℝ] V) (U K : Set V)
    (hU : IsOpen U) (hx : x ∈ U) (hK : K ∈ 𝓝 x) :
    let φ := fun z : V => x + J z
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) r ⊆ φ ⁻¹' (K ∩ U) := by
  intro φ
  have hφ : Continuous φ := continuous_const.add J.continuous
  have hzero : φ 0 = x := by
    change x + J 0 = x
    rw [map_zero, add_zero]
  have hw : K ∩ U ∈ 𝓝 (φ 0) := by
    rw [hzero]
    exact Filter.inter_mem hK (hU.mem_nhds hx)
  have hp : φ ⁻¹' (K ∩ U) ∈ 𝓝 (0 : V) :=
    hφ.continuousAt.preimage_mem_nhds hw
  exact Metric.nhds_basis_closedBall.mem_iff.mp hp

/-- Both square-integrable inputs use the same centred volume as the
test equation, with a common positive closed-ball radius for localization. -/
theorem the_centered_four_row_adjoint_uses_the_same_square_integrable_color :
    ∀ (x : V) (J : V ≃L[ℝ] V),
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let E := fun j : Fin 4 => J (b j);
  let φ := fun z : V => x + J z;
  ∀ (U : Set V) (s : ℝ) (H : V → G4)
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
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V, MeasurableSet K →
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let Jtest := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (Jtest φ) ν ∧ (∫ w, Jtest φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  IsOpen U → x ∈ U → K ∈ 𝓝 x → MemLp Y 2 ν → MemLp f 2 ν →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  (∀ j, ContDiffOn ℝ ∞ (fun z => A (φ z) j) (φ ⁻¹' U)) ∧
  ContDiffOn ℝ ∞ (fun z => B (φ z)) (φ ⁻¹' U) ∧
  (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ φ ⁻¹' K →
    let ν' := volume.restrict (φ ⁻¹' K);
    let g := fun z : V => ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ;
    let a := fun z : V => ⟪v z, f (φ z)⟫_ℝ;
    Integrable g ν' ∧ Integrable a ν' ∧ (∫ z, g z ∂ν') = ∫ z, a z ∂ν') ∧
  let ν' := volume.restrict (φ ⁻¹' K);
  MemLp (Y ∘ φ) 2 ν' ∧ MemLp (f ∘ φ) 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) r ⊆ φ ⁻¹' (K ∩ U) := by
  intro x J b E φ U s H Q L hH hQ hL R P A D B Z h K hK ν Y f Jtest T htest
    hU hx hnear hY hf
  have hrow :=
    OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian.an_affine_center_transports_all_four_actual_weak_tests_with_one_jacobian
      x J U s H Q L hH hQ hL Z h K hK htest
  obtain ⟨hA, hB, hA', hB', hweak⟩ := hrow
  obtain ⟨hY', hf'⟩ := pull_square_integrable_color x J K hK Y f hY hf
  exact ⟨hA, hB, hA', hB', hweak, hY', hf', centered_closed_ball x J U K hU hx hnear⟩

private theorem checkedExpected :
  ∀ (x : V) (J : V ≃L[ℝ] V),
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let E := fun j : Fin 4 => J (b j);
  let φ := fun z : V => x + J z;
  ∀ (U : Set V) (s : ℝ) (H : V → G4)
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
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V, MeasurableSet K →
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let Jtest := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (Jtest φ) ν ∧ (∫ w, Jtest φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  IsOpen U → x ∈ U → K ∈ 𝓝 x → MemLp Y 2 ν → MemLp f 2 ν →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  (∀ j, ContDiffOn ℝ ∞ (fun z => A (φ z) j) (φ ⁻¹' U)) ∧
  ContDiffOn ℝ ∞ (fun z => B (φ z)) (φ ⁻¹' U) ∧
  (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ φ ⁻¹' K →
    let ν' := volume.restrict (φ ⁻¹' K);
    let g := fun z : V => ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ;
    let a := fun z : V => ⟪v z, f (φ z)⟫_ℝ;
    Integrable g ν' ∧ Integrable a ν' ∧ (∫ z, g z ∂ν') = ∫ z, a z ∂ν') ∧
  let ν' := volume.restrict (φ ⁻¹' K);
  MemLp (Y ∘ φ) 2 ν' ∧ MemLp (f ∘ φ) 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) r ⊆ φ ⁻¹' (K ∩ U) := the_centered_four_row_adjoint_uses_the_same_square_integrable_color

end KnotHolonomy.ProofExecution20261113.OriginalTheCenteredFourRowAdjointUsesTheSameSquareIntegrableColor
