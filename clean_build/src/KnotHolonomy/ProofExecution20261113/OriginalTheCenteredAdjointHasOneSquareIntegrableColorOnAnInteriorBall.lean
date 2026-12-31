import KnotHolonomy.ProofExecution20261113.OriginalTheCenteredFourRowAdjointUsesTheSameSquareIntegrableColor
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAdjointHasOneSquareIntegrableColorOnAnInteriorBall

-- A finite expansion gives square integrability even on a window
-- whose volume is not known to be finite.
private theorem color_from_entries
    (ν : Measure V) (F : V → C)
    (h : ∀ i : I, MemLp (fun w => (F w).ofLp i) 2 ν) :
    MemLp F 2 ν := by
  let e := EuclideanSpace.basisFun I ℝ
  let put := fun i : I => ContinuousLinearMap.toSpanSingleton ℝ (e i)
  let piece := fun (i : I) (w : V) => put i ((F w).ofLp i)
  have hpiece (i : I) : MemLp (piece i) 2 ν :=
    (put i).comp_memLp' (h i)
  have hsum : MemLp (fun w => ∑ i : I, piece i w) 2 ν :=
    memLp_finsetSum (f := piece) Finset.univ (fun i _ => hpiece i)
  have hvalue : (fun w => ∑ i : I, piece i w) = F := by
    funext w
    change (∑ i : I, (F w).ofLp i • e i) = F w
    exact e.sum_repr (F w)
  rw [hvalue] at hsum
  exact hsum

-- Only the first color is active. This step applies equally to both
-- fields and does not require any information on the inactive colors.
private theorem single_active_color
    (ν : Measure V) (u : V → Fin 4 → ℝ)
    (hu : ∀ i, MemLp (fun w => u w i) 2 ν) :
    let F := fun w : V => (WithLp.toLp 2
      (fun p : I => if p.1 = 0 then u w p.2 else 0) : C)
    MemLp F 2 ν := by
  intro F
  apply color_from_entries ν F
  intro p
  change MemLp (fun w => if p.1 = 0 then u w p.2 else 0) 2 ν
  by_cases hp : p.1 = 0
  · have hread :
        (fun w => if p.1 = 0 then u w p.2 else 0) =
          (fun w => u w p.2) := by
      funext w
      simp [hp]
    rw [hread]
    exact hu p.2
  · have hzero :
        (fun w => if p.1 = 0 then u w p.2 else 0) =
          (fun _ : V => (0 : ℝ)) := by
      funext w
      simp [hp]
    rw [hzero]
    exact MemLp.zero'

private theorem reflected_color
    (ν : Measure V) (R : Fin 4 → ℝ) (Z : V → Fin 4 → ℝ)
    (hZ : ∀ i, MemLp (fun w => Z w i) 2 ν) :
    let Y := fun w : V => (WithLp.toLp 2
      (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C)
    MemLp Y 2 ν := by
  intro Y
  let u := fun (w : V) (i : Fin 4) => R i * Z w i
  have hu (i : Fin 4) : MemLp (fun w => u w i) 2 ν :=
    (hZ i).const_mul (R i)
  exact single_active_color ν u hu

-- The zeroth slot of the source is the homogeneous scalar equation.
-- The other slots use the physical sources in the given order.
private theorem source_color
    (ν : Measure V) (h : V → Fin 3 → ℝ)
    (hh : ∀ t, MemLp (fun w => h w t) 2 ν) :
    let f := fun w : V => (WithLp.toLp 2
      (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C)
    MemLp f 2 ν := by
  intro f
  let u : V → Fin 4 → ℝ := fun w i => Fin.cases (0 : ℝ) (h w) i
  have hu (i : Fin 4) : MemLp (fun w => u w i) 2 ν := by
    cases i using Fin.cases with
    | zero =>
      change MemLp (fun _ : V => (0 : ℝ)) 2 ν
      exact MemLp.zero'
    | succ t =>
      change MemLp (fun w : V => h w t) 2 ν
      exact hh t
  exact single_active_color ν u hu

-- No regularity of the coefficients is required outside the support.
private theorem exterior_pairings
    (b : Fin 4 → V) (A : V → Fin 4 → End) (B : V → End)
    (Y f v : V → C) (O : Set V) (hs : tsupport v ⊆ O) :
    let g := fun z : V =>
      ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y z⟫_ℝ
    let a := fun z : V => ⟪v z, f z⟫_ℝ
    (∀ z, z ∉ O → g z = 0) ∧ (∀ z, z ∉ O → a z = 0) := by
  intro g a
  have hjet (z : V) (hz : z ∉ O) :
      v z = 0 ∧ fderiv ℝ v z = 0 := by
    have hout : z ∉ tsupport v := fun hm => hz (hs hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hout, fderiv_of_notMem_tsupport ℝ hout⟩
  constructor
  · intro z hz
    obtain ⟨hvalue, hdiff⟩ := hjet z hz
    have hprincipal : (∑ j, A z j (fderiv ℝ v z (b j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hdiff]
      change A z j 0 = 0
      exact map_zero _
    have hlower : B z (v z) = 0 := by
      rw [hvalue, map_zero]
    change ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y z⟫_ℝ = 0
    rw [hprincipal, hlower, add_zero, inner_zero_left]
  · intro z hz
    change ⟪v z, f z⟫_ℝ = 0
    rw [(hjet z hz).1, inner_zero_left]

-- Both restrictions agree with the ambient integral, without a
-- boundary-null hypothesis or any choice of extensions.
private theorem restrict_one_pairing
    (O W : Set V) (hOW : O ⊆ W) (g : V → ℝ)
    (hg : Integrable g (volume.restrict W))
    (hout : ∀ z, z ∉ O → g z = 0) :
    Integrable g (volume.restrict O) ∧
    (∫ z, g z ∂volume.restrict O) = ∫ z, g z ∂volume.restrict W := by
  have hle : volume.restrict O ≤ volume.restrict W :=
    Measure.restrict_mono hOW le_rfl
  have houtW (z : V) (hz : z ∉ W) : g z = 0 :=
    hout z (fun h => hz (hOW h))
  refine ⟨hg.mono_measure hle, ?_⟩
  calc
    (∫ z, g z ∂volume.restrict O) = ∫ z, g z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hout
    _ = ∫ z, g z ∂volume.restrict W :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtW).symm

private theorem localize_weak_test
    (b : Fin 4 → V) (A : V → Fin 4 → End) (B : V → End)
    (Y f : V → C) (W O : Set V) (hOW : O ⊆ W)
    (v : V → C) (hs : tsupport v ⊆ O) :
    let g := fun z : V =>
      ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y z⟫_ℝ
    let a := fun z : V => ⟪v z, f z⟫_ℝ
    let ν := volume.restrict W
    let μ := volume.restrict O
    Integrable g ν ∧ Integrable a ν ∧ (∫ z, g z ∂ν) = (∫ z, a z ∂ν) →
    Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ := by
  intro g a ν μ hweak
  obtain ⟨hg, ha, heq⟩ := hweak
  obtain ⟨houtG, houtA⟩ := exterior_pairings b A B Y f v O hs
  obtain ⟨hlocalG, hchangeG⟩ := restrict_one_pairing O W hOW g hg houtG
  obtain ⟨hlocalA, hchangeA⟩ := restrict_one_pairing O W hOW a ha houtA
  refine ⟨hlocalG, hlocalA, ?_⟩
  calc
    (∫ z, g z ∂μ) = (∫ z, g z ∂ν) := hchangeG
    _ = (∫ z, a z ∂ν) := heq
    _ = (∫ z, a z ∂μ) := hchangeA.symm

private theorem all_interior_windows
    (b : Fin 4 → V) (A : V → Fin 4 → End) (B : V → End)
    (Y f : V → C) (W V₀ : Set V) (r : ℝ)
    (hr : Metric.closedBall (0 : V) r ⊆ W ∩ V₀) :
    let ν := volume.restrict W
    MemLp Y 2 ν → MemLp f 2 ν →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      let g := fun z : V =>
        ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y z⟫_ℝ
      let a := fun z : V => ⟪v z, f z⟫_ℝ
      Integrable g ν ∧ Integrable a ν ∧ (∫ z, g z ∂ν) = ∫ z, a z ∂ν) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) r →
      let μ := volume.restrict O
      MemLp Y 2 μ ∧ MemLp f 2 μ ∧
      (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
        let g := fun z : V =>
          ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y z⟫_ℝ
        let a := fun z : V => ⟪v z, f z⟫_ℝ
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := by
  intro ν hY hf hweak O _hO hball μ
  have hOW : O ⊆ W := by
    intro z hz
    have hclosed : z ∈ Metric.closedBall (0 : V) r :=
      Metric.ball_subset_closedBall (hball hz)
    exact (hr hclosed).1
  have hle : μ ≤ ν := Measure.restrict_mono hOW le_rfl
  refine ⟨hY.mono_measure hle, hf.mono_measure hle, ?_⟩
  intro v hv hc hs
  have hglobal := hweak v hv hc (hs.trans hOW)
  exact localize_weak_test b A B Y f W O hOW v hs hglobal

/-- The scalar L² hypotheses give both centered colors and the full
weak equation on every open subwindow of a common interior ball. -/
theorem the_centered_adjoint_has_one_square_integrable_color_on_an_interior_ball :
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
  let V₀ := φ ⁻¹' U;
  let W := φ ⁻¹' K;
  let ν' := volume.restrict W;
  let A' := fun (z : V) (j : Fin 4) => A (φ z) j;
  let B' := fun z : V => B (φ z);
  let Y' := Y ∘ φ;
  let f' := f ∘ φ;
  (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) V₀) ∧ ContDiffOn ℝ ∞ B' V₀ ∧
  MemLp Y' 2 ν' ∧ MemLp f' 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) r ⊆ W ∩ V₀ ∧
  ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) r →
    let μ := volume.restrict O;
    MemLp Y' 2 μ ∧ MemLp f' 2 μ ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
      let a := fun z : V => ⟪v z, f' z⟫_ℝ;
      Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := by
  intro x J b E φ U s H Q L hH hQ hL R P A D B Z h K hK ν Y f Jtest T htest
    hU hx hnear hZ hh V₀ W ν' A' B' Y' f'
  have hY : MemLp Y 2 ν := reflected_color ν R Z hZ
  have hf : MemLp f 2 ν := source_color ν h hh
  have hcenter :=
    OriginalTheCenteredFourRowAdjointUsesTheSameSquareIntegrableColor.the_centered_four_row_adjoint_uses_the_same_square_integrable_color
      x J U s H Q L hH hQ hL Z h K hK htest hU hx hnear hY hf
  obtain ⟨_, _, hA', hB', hweak, hY', hf', r, hr, hclosed⟩ := hcenter
  have hinterior : Metric.closedBall (0 : V) r ⊆ W ∩ V₀ := hclosed
  refine ⟨hA', hB', hY', hf', r, hr, hinterior, ?_⟩
  exact all_interior_windows b A' B' Y' f' W V₀ r hinterior hY' hf' hweak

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
  let V₀ := φ ⁻¹' U;
  let W := φ ⁻¹' K;
  let ν' := volume.restrict W;
  let A' := fun (z : V) (j : Fin 4) => A (φ z) j;
  let B' := fun z : V => B (φ z);
  let Y' := Y ∘ φ;
  let f' := f ∘ φ;
  (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) V₀) ∧ ContDiffOn ℝ ∞ B' V₀ ∧
  MemLp Y' 2 ν' ∧ MemLp f' 2 ν' ∧
  ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : V) r ⊆ W ∩ V₀ ∧
  ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) r →
    let μ := volume.restrict O;
    MemLp Y' 2 μ ∧ MemLp f' 2 μ ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
      let a := fun z : V => ⟪v z, f' z⟫_ℝ;
      Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := the_centered_adjoint_has_one_square_integrable_color_on_an_interior_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAdjointHasOneSquareIntegrableColorOnAnInteriorBall
