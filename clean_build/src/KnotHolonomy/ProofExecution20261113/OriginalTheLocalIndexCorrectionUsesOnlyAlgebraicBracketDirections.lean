import KnotHolonomy.ProofExecution20261113.OriginalDifferentiatingTheTransportedCorrectionStaysInTheAlgebraicBracketSpan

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections

universe u

private theorem scaledDiagonalAt
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (hsym : ∀ x y, B x y = B y x)
    (b : ℝ) (x : X) :
    HasFDerivAt (fun z => b • B z z) ((2 * b) • B x) x := by
  have hi : HasFDerivAt (id : X → X) (ContinuousLinearMap.id ℝ X) x :=
    hasFDerivAt_id x
  have hd := (B.hasFDerivAt.clm_apply hi).const_smul b
  have e : b • ((B x).comp (ContinuousLinearMap.id ℝ X) + B.flip x) =
      (2 * b) • B x := by
    apply ContinuousLinearMap.ext
    intro v
    change b • (B x v + B v x) = (2 * b) • B x v
    rw [hsym v x, smul_add, two_mul, add_smul]
  rw [← e]
  exact hd

theorem the_local_index_correction_uses_only_algebraic_bracket_directions :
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
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
        let F := fun z => T z + b • B z z + s z • G z
        let H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
        ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω, (F x - T x) ∈ H ∧
          IsCompactOperator ((fderiv ℝ F x - T : X →L[ℝ] Y) : X → Y) ∧
          ∀ v : X, fderiv ℝ F x v - T v ∈ H := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hs χ hχ i E
  obtain ⟨n, a, c₀, c, ha, hc, frame⟩ :=
    OriginalDifferentiatingTheTransportedCorrectionStaysInTheAlgebraicBracketSpan.differentiating_the_transported_correction_stays_in_the_algebraic_bracket_span
      X Y B P J L pairs hp hL hB hs χ hχ
  refine ⟨n, a, c₀, c, ha, hc, ?_⟩
  intro G Ω hΩ hloc T b s hsmooth F H
  let Z := fun z => s z • G z
  have point : ∀ x ∈ Ω, ContDiffAt ℝ ∞ Z x ∧ Z x ∈ H ∧
      IsCompactOperator (fderiv ℝ Z x : X → Y) ∧
      ∀ v : X, fderiv ℝ Z x v ∈ H := by
    intro x hx
    rcases hloc x hx with hz | ⟨f, U, V, hV, hG, hf, hA, hC⟩
    · have heq : Z =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
        filter_upwards [hz] with t ht
        change s t • G t = (0 : Y)
        rw [ht, smul_zero]
      have hzero : ContDiffAt ℝ ∞ (fun _ : X => (0 : Y)) x := contDiffAt_const
      refine ⟨hzero.congr_of_eventuallyEq heq, ?_⟩
      have e : Z x = 0 := heq.self_of_nhds
      rw [e, heq.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      exact ⟨H.zero_mem, isCompactOperator_zero, fun _ => H.zero_mem⟩
    · obtain ⟨_, _, _, hval, _, hscale⟩ := frame X x f U V G hV hG hf hA hC
      obtain ⟨hd, hk, hv⟩ := hscale s (hsmooth.contDiffAt (hΩ.mem_nhds hx))
      exact ⟨hd, H.smul_mem (s x) hval, hk, hv⟩
  have hQ : ContDiffOn ℝ ∞ (fun z => B z z) Ω :=
    B.contDiff.contDiffOn.clm_apply contDiffOn_id
  have hZ : ContDiffOn ℝ ∞ Z Ω := fun x hx => (point x hx).1.contDiffWithinAt
  refine ⟨(T.contDiff.contDiffOn.add (hQ.const_smul b)).add hZ, ?_⟩
  intro x hx
  obtain ⟨hd, hval, hk, hv⟩ := point x hx
  have hmem : ∀ p q, B p q ∈ H := fun p q => Submodule.subset_span ⟨p, q, rfl⟩
  have dZ := (hd.differentiableAt (by simp)).hasFDerivAt
  have dF : HasFDerivAt F (T + ((2 * b) • B x + fderiv ℝ Z x)) x := by
    rw [← add_assoc]
    exact (T.hasFDerivAt.add (scaledDiagonalAt B hs b x)).add dZ
  refine ⟨?_, ?_, ?_⟩
  · change T x + b • B x x + Z x - T x ∈ H
    rw [add_assoc, add_sub_cancel_left]
    exact H.add_mem (H.smul_mem b (hmem x x)) hval
  · rw [dF.fderiv, add_sub_cancel_left]
    exact ((hB x).smul (2 * b)).add hk
  · intro v
    rw [dF.fderiv]
    change T v + ((2 * b) • B x v + fderiv ℝ Z x v) - T v ∈ H
    rw [add_sub_cancel_left]
    exact H.add_mem (H.smul_mem (2 * b) (hmem x v)) (hv v)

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
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
        let F := fun z => T z + b • B z z + s z • G z
        let H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
        ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω, (F x - T x) ∈ H ∧
          IsCompactOperator ((fderiv ℝ F x - T : X →L[ℝ] Y) : X → Y) ∧
          ∀ v : X, fderiv ℝ F x v - T v ∈ H := the_local_index_correction_uses_only_algebraic_bracket_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections
