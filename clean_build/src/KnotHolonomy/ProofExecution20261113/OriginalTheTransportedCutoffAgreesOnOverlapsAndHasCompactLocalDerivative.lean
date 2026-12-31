import KnotHolonomy.ProofExecution20261113.OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative

noncomputable section
open Filter
open scoped Topology ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private scalarColumn compactSum from KnotHolonomy.ProofExecution20261113.OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTransportedCutoffAgreesOnOverlapsAndHasCompactLocalDerivative

universe u

private theorem compactMovingColumnAt
    {X Y D : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : X →L[ℝ] X →L[ℝ] Y)
    (hB : ∀ p, IsCompactOperator (B p : X → Y))
    (hs : ∀ p q, B p q = B q p)
    (g : D → ℝ) (A C : D → X)
    (x : D) (hg : ContDiffAt ℝ ∞ g x) (hA : ContDiffAt ℝ ∞ A x)
    (hC : ContDiffAt ℝ ∞ C x) :
    DifferentiableAt ℝ (fun z => g z • B (A z) (C z)) x ∧
      IsCompactOperator (fderiv ℝ (fun z => g z • B (A z) (C z)) x : D → Y) := by
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have da := (hA.differentiableAt (by simp)).hasFDerivAt
  have dc := (hC.differentiableAt (by simp)).hasFDerivAt
  let H : D →L[ℝ] Y :=
    (B (A x)).comp (fderiv ℝ C x) + (B (C x)).comp (fderiv ℝ A x)
  have dh : HasFDerivAt (fun z => B (A z) (C z)) H x := by
    have e : (B.comp (fderiv ℝ A x)).flip (C x) = (B (C x)).comp (fderiv ℝ A x) := by
      apply ContinuousLinearMap.ext
      intro v
      exact hs (fderiv ℝ A x v) (C x)
    have d := (B.hasFDerivAt.comp x da).clm_apply dc
    rw [e] at d
    exact d
  have kH : IsCompactOperator (H : D → Y) :=
    ((hB (A x)).comp_clm (fderiv ℝ C x)).add ((hB (C x)).comp_clm (fderiv ℝ A x))
  have dterm : HasFDerivAt (fun z => g z • B (A z) (C z))
      (g x • H + (fderiv ℝ g x).smulRight (B (A x) (C x))) x := dg.smul dh
  refine ⟨dterm.differentiableAt, ?_⟩
  rw [dterm.fderiv]
  exact (kH.smul (g x)).add (scalarColumn (fderiv ℝ g x) (B (A x) (C x)))

theorem the_transported_cutoff_agrees_on_overlaps_and_has_compact_local_derivative :
∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (x : D) (f : D → X) (U : D → X →ₗ[ℝ] X) (V : D → Y →ₗ[ℝ] Y) (G : D → Y),
      (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) →
      (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) →
      ContDiffAt ℝ ∞ f x →
      (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) →
      (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x) →
      let W := fun t => ∑ j, (χ (f t) * c j (i (f t))) • B (U t (a j)) (U t (b j))
      G =ᶠ[𝓝 x] W ∧ ContDiffAt ℝ ∞ G x ∧ IsCompactOperator (fderiv ℝ G x : D → Y) ∧
      ∀ (p : X) (v : Y →ₗ[ℝ] Y) (R : X →ₗ[ℝ] X) (A : Y →ₗ[ℝ] Y),
        p = R (f x) → χ p = χ (f x) → A (L (i (f x))) = L (i p) →
        (∀ y, v (A y) = V x y) → v (E p) = G x := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hs χ hχ i E
  obtain ⟨n, a, b, c, ha, hc, transport, _⟩ :=
    OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative.moving_the_finite_correction_adds_only_a_compact_derivative
      X Y B P J L pairs hp hL hB hs
  refine ⟨n, a, b, c, ha, hc, ?_⟩
  intro D _ _ x f U V G hV hG hf hA hC W
  have heq : G =ᶠ[𝓝 x] W := by
    filter_upwards [hV, hG] with t ht htG
    exact htG.trans (transport (U t) (V t) ht (χ (f t)) (i (f t)))
  let embed : X →L[ℝ] WithLp 2 (X × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X ℝ)
  have hi : ContDiffAt ℝ ∞ (fun t => i (f t)) x :=
    embed.contDiff.contDiffAt.comp x hf
  let g := fun (j : Fin n) (t : D) => χ (f t) * c j (i (f t))
  have hg : ∀ j, ContDiffAt ℝ ∞ (g j) x := fun j =>
    (hχ.contDiffAt.comp x hf).mul ((c j).contDiff.contDiffAt.comp x hi)
  let F := fun (j : Fin n) (t : D) => g j t • B (U t (a j)) (U t (b j))
  have hw : ContDiffAt ℝ ∞ W x := by
    refine ContDiffAt.sum (f := F) (s := Finset.univ) ?_
    intro j _
    exact (hg j).smul ((B.contDiff.contDiffAt.comp x (hA j)).clm_apply (hC j))
  refine ⟨heq, hw.congr_of_eventuallyEq heq, ?_, ?_⟩
  · rw [heq.fderiv_eq (𝕜 := ℝ)]
    refine compactSum F x ?_
    intro j
    exact compactMovingColumnAt B hB hs (g j) (fun t => U t (a j)) (fun t => U t (b j))
      x (hg j) (hA j) (hC j)
  · intro p v R A _ hcut hlin hframe
    have hbase : G x = V x (E (f x)) := hG.self_of_nhds
    have htransport : E p = A (E (f x)) := by
      dsimp only [E]
      rw [map_smul, hlin, hcut]
    rw [htransport, hframe, hbase]

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (x : D) (f : D → X) (U : D → X →ₗ[ℝ] X) (V : D → Y →ₗ[ℝ] Y) (G : D → Y),
      (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) →
      (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) →
      ContDiffAt ℝ ∞ f x →
      (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) →
      (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x) →
      let W := fun t => ∑ j, (χ (f t) * c j (i (f t))) • B (U t (a j)) (U t (b j))
      G =ᶠ[𝓝 x] W ∧ ContDiffAt ℝ ∞ G x ∧ IsCompactOperator (fderiv ℝ G x : D → Y) ∧
      ∀ (p : X) (v : Y →ₗ[ℝ] Y) (R : X →ₗ[ℝ] X) (A : Y →ₗ[ℝ] Y),
        p = R (f x) → χ p = χ (f x) → A (L (i (f x))) = L (i p) →
        (∀ y, v (A y) = V x y) → v (E p) = G x := the_transported_cutoff_agrees_on_overlaps_and_has_compact_local_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTransportedCutoffAgreesOnOverlapsAndHasCompactLocalDerivative
