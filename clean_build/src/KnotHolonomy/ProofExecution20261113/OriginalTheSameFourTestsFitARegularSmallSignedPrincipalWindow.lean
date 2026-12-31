import KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAdjointHasOneSquareIntegrableColorOnAnInteriorBall
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

noncomputable section

open Set MeasureTheory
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFourTestsFitARegularSmallSignedPrincipalWindow

private theorem inside_coordinate_cube :
    ∀ᶠ z : V in 𝓝 (0 : V), ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi := by
  apply Filter.eventually_all.mpr
  intro i
  have hc : Continuous (fun z : V => z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hzero : (0 : V).ofLp i ∈ Set.Ioo (-Real.pi) Real.pi := by
    change -Real.pi < 0 ∧ 0 < Real.pi
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  exact (hc.continuousAt (x := (0 : V))).preimage_mem_nhds (isOpen_Ioo.mem_nhds hzero)

private theorem all_principal_errors
    (A : V → Fin 4 → End) (s : ℝ) (V₀ : Set V)
    (hV : V₀ ∈ 𝓝 (0 : V))
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) V₀)
    (hzero : ∀ j, A 0 j = signedPrincipal 1 (-s) j) :
    ∀ᶠ z : V in 𝓝 (0 : V), ∀ j, ‖A z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16 := by
  apply Filter.eventually_all.mpr
  intro j
  have hc : ContinuousAt (fun z => A z j) (0 : V) :=
    (hA j).continuousOn.continuousAt hV
  have hball : Metric.ball (A 0 j) (1 / 16) ∈ 𝓝 (A 0 j) :=
    Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hc.preimage_mem_nhds hball] with z hz
  have hd : dist (A z j) (A 0 j) < 1 / 16 := Metric.mem_ball.mp hz
  rw [dist_eq_norm, hzero j] at hd
  exact hd.le

-- Intersect before taking a radius so all columns, all coordinates and
-- all subsequent test domains use the very same scale.
private theorem choose_smaller_window
    (A : V → Fin 4 → End) (s : ℝ) (V₀ W : Set V)
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) V₀)
    (hzero : ∀ j, A 0 j = signedPrincipal 1 (-s) j)
    (ρ : ℝ) (hρ : 0 < ρ) (hlarge : Metric.closedBall (0 : V) ρ ⊆ W ∩ V₀) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) (4 * r) ⊆ Metric.ball (0 : V) ρ ∧
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖A z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) := by
  have hball := Metric.ball_mem_nhds (0 : V) hρ
  have hV : V₀ ∈ 𝓝 (0 : V) := by
    apply Filter.mem_of_superset hball
    intro z hz
    exact (hlarge (Metric.ball_subset_closedBall hz)).2
  let cube := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}
  let good := {z : V | ∀ j, ‖A z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16}
  have hcube : cube ∈ 𝓝 (0 : V) := inside_coordinate_cube
  have hgood : good ∈ 𝓝 (0 : V) := all_principal_errors A s V₀ hV hA hzero
  have hnear : Metric.ball (0 : V) ρ ∩ (cube ∩ good) ∈ 𝓝 (0 : V) :=
    Filter.inter_mem hball (Filter.inter_mem hcube hgood)
  obtain ⟨t, ht, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨t / 4, div_pos ht (by norm_num), ?_⟩
  rw [show 4 * (t / 4) = t by ring]
  exact ⟨fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2.1, fun _ hz => (hsub hz).2.2⟩

theorem the_same_four_tests_fit_a_regular_small_signed_principal_window :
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
  IsOpen U → x ∈ U → K ∈ 𝓝 x →
  (∀ i, MemLp (fun w => Z w i) 2 ν) →
  (∀ t, MemLp (fun w => h w t) 2 ν) →
  (∀ j, A x j = signedPrincipal 1 (-s) j) → (s = 1 ∨ s = -1) →
  let V₀ := φ ⁻¹' U;
  let W := φ ⁻¹' K;
  let ν' := volume.restrict W;
  let A' := fun (z : V) (j : Fin 4) => A (φ z) j;
  let B' := fun z : V => B (φ z);
  let Y' := Y ∘ φ;
  let f' := f ∘ φ;
  (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) V₀) ∧ ContDiffOn ℝ ∞ B' V₀ ∧
  MemLp Y' 2 ν' ∧ MemLp f' 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) (4 * r) ⊆ W ∩ V₀ ∧
  Metric.closedBall (0 : V) (4 * r) ⊆
    {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
  (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
    ‖A' z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) ∧
  (∀ j, A' 0 j = signedPrincipal 1 (-s) j) ∧ ((-s) = 1 ∨ (-s) = -1) ∧
  ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) (4 * r) →
    let μ := volume.restrict O;
    MemLp Y' 2 μ ∧ MemLp f' 2 μ ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
      let a := fun z : V => ⟪v z, f' z⟫_ℝ;
      Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := by
  intro x J b E φ U s H Q L hH hQ hL R P A D B Z h K hK ν Y f Jtest T htest
    hU hx hnear hZ hh hbase hs V₀ W ν' A' B' Y' f'
  have hcenter :=
    OriginalTheCenteredAdjointHasOneSquareIntegrableColorOnAnInteriorBall.the_centered_adjoint_has_one_square_integrable_color_on_an_interior_ball
      x J U s H Q L hH hQ hL Z h K hK htest hU hx hnear hZ hh
  obtain ⟨hA', hB', hY', hf', ρ, hρ, hlarge, hlocal⟩ := hcenter
  have hzero : ∀ j, A' 0 j = signedPrincipal 1 (-s) j := by
    intro j
    change A (x + J 0) j = signedPrincipal 1 (-s) j
    rw [map_zero, add_zero]
    exact hbase j
  have hsign : (-s) = 1 ∨ (-s) = -1 := by
    rcases hs with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  obtain ⟨r, hr, hsmall, hcube, herr⟩ :=
    choose_smaller_window A' s V₀ W hA' hzero ρ hρ hlarge
  have hsub : Metric.closedBall (0 : V) (4 * r) ⊆ W ∩ V₀ :=
    hsmall.trans (Metric.ball_subset_closedBall.trans hlarge)
  refine ⟨hA', hB', hY', hf', r, hr, hsub, hcube, herr, hzero, hsign, ?_⟩
  intro O hO hOsmall
  exact hlocal O hO (hOsmall.trans (Metric.ball_subset_closedBall.trans hsmall))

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
  IsOpen U → x ∈ U → K ∈ 𝓝 x →
  (∀ i, MemLp (fun w => Z w i) 2 ν) →
  (∀ t, MemLp (fun w => h w t) 2 ν) →
  (∀ j, A x j = signedPrincipal 1 (-s) j) → (s = 1 ∨ s = -1) →
  let V₀ := φ ⁻¹' U;
  let W := φ ⁻¹' K;
  let ν' := volume.restrict W;
  let A' := fun (z : V) (j : Fin 4) => A (φ z) j;
  let B' := fun z : V => B (φ z);
  let Y' := Y ∘ φ;
  let f' := f ∘ φ;
  (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) V₀) ∧ ContDiffOn ℝ ∞ B' V₀ ∧
  MemLp Y' 2 ν' ∧ MemLp f' 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) (4 * r) ⊆ W ∩ V₀ ∧
  Metric.closedBall (0 : V) (4 * r) ⊆
    {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
  (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
    ‖A' z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) ∧
  (∀ j, A' 0 j = signedPrincipal 1 (-s) j) ∧ ((-s) = 1 ∨ (-s) = -1) ∧
  ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) (4 * r) →
    let μ := volume.restrict O;
    MemLp Y' 2 μ ∧ MemLp f' 2 μ ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
      let a := fun z : V => ⟪v z, f' z⟫_ℝ;
      Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := the_same_four_tests_fit_a_regular_small_signed_principal_window

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFourTestsFitARegularSmallSignedPrincipalWindow
