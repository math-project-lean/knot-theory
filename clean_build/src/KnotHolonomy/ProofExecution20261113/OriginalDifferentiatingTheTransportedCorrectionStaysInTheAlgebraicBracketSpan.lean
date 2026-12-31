import KnotHolonomy.ProofExecution20261113.OriginalTheTransportedCutoffAgreesOnOverlapsAndHasCompactLocalDerivative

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

open private scalarColumn from KnotHolonomy.ProofExecution20261113.OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalDifferentiatingTheTransportedCorrectionStaysInTheAlgebraicBracketSpan

universe u

private theorem weightedColumnInSpan
    {X Y D : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : X →L[ℝ] X →L[ℝ] Y)
    (H : Submodule ℝ Y) (hB : ∀ p q, B p q ∈ H)
    (g : D → ℝ) (A C : D → X)
    (x : D) (hg : ContDiffAt ℝ ∞ g x) (hA : ContDiffAt ℝ ∞ A x)
    (hC : ContDiffAt ℝ ∞ C x) :
    let F := fun z => g z • B (A z) (C z)
    DifferentiableAt ℝ F x ∧ F x ∈ H ∧ ∀ v, fderiv ℝ F x v ∈ H := by
  intro F
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have da := (hA.differentiableAt (by simp)).hasFDerivAt
  have dc := (hC.differentiableAt (by simp)).hasFDerivAt
  let K : D →L[ℝ] Y :=
    (B (A x)).comp (fderiv ℝ C x) + (B.comp (fderiv ℝ A x)).flip (C x)
  have dK : HasFDerivAt (fun z => B (A z) (C z)) K x :=
    (B.hasFDerivAt.comp x da).clm_apply dc
  have dF : HasFDerivAt F
      (g x • K + (fderiv ℝ g x).smulRight (B (A x) (C x))) x := dg.smul dK
  refine ⟨dF.differentiableAt, H.smul_mem (g x) (hB (A x) (C x)), ?_⟩
  intro v
  rw [dF.fderiv]
  have hv : K v ∈ H :=
    H.add_mem (hB (A x) (fderiv ℝ C x v)) (hB (fderiv ℝ A x v) (C x))
  exact H.add_mem (H.smul_mem (g x) hv)
    (H.smul_mem (fderiv ℝ g x v) (hB (A x) (C x)))

private theorem finiteSumInSpan
    {D Y : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (F : Fin n → D → Y) (x : D) (H : Submodule ℝ Y)
    (h : ∀ i, DifferentiableAt ℝ (F i) x ∧ F i x ∈ H ∧
      ∀ v, fderiv ℝ (F i) x v ∈ H) :
    (∑ i, F i x) ∈ H ∧ ∀ v, fderiv ℝ (fun z => ∑ i, F i z) x v ∈ H := by
  refine ⟨H.sum_mem (fun i _ => (h i).2.1), ?_⟩
  intro v
  rw [fderiv_fun_sum (A := F) (fun i _ => (h i).1)]
  suffices aux : ∀ s : Finset (Fin n),
      (∑ i ∈ s, fderiv ℝ (F i) x : D →L[ℝ] Y) v ∈ H from aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact H.zero_mem
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact H.add_mem ((h i).2.2 v) ih

private theorem scalarMultipleInSpan
    {D Y : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : D → Y) (x : D) (H : Submodule ℝ Y)
    (hg : ContDiffAt ℝ ∞ G x) (hk : IsCompactOperator (fderiv ℝ G x : D → Y))
    (hx : G x ∈ H) (hv : ∀ v, fderiv ℝ G x v ∈ H)
    (s : D → ℝ) (hs : ContDiffAt ℝ ∞ s x) :
    let Z := fun t => s t • G t
    ContDiffAt ℝ ∞ Z x ∧ IsCompactOperator (fderiv ℝ Z x : D → Y) ∧
      (∀ v : D, fderiv ℝ Z x v ∈ H) := by
  intro Z
  have ds := (hs.differentiableAt (by simp)).hasFDerivAt
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have dz : HasFDerivAt Z
      (s x • fderiv ℝ G x + (fderiv ℝ s x).smulRight (G x)) x := ds.smul dg
  refine ⟨hs.smul hg, ?_⟩
  rw [dz.fderiv]
  refine ⟨(hk.smul (s x)).add (scalarColumn (fderiv ℝ s x) (G x)), ?_⟩
  intro v
  exact H.add_mem (H.smul_mem (s x) (hv v)) (H.smul_mem (fderiv ℝ s x v) hx)

theorem differentiating_the_transported_correction_stays_in_the_algebraic_bracket_span :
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
      let H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      G x ∈ H ∧ (∀ v : D, fderiv ℝ G x v ∈ H) ∧
      ∀ s : D → ℝ, ContDiffAt ℝ ∞ s x →
        let Z := fun t => s t • G t
        ContDiffAt ℝ ∞ Z x ∧ IsCompactOperator (fderiv ℝ Z x : D → Y) ∧
        (∀ v : D, fderiv ℝ Z x v ∈ H) := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hs χ hχ i E
  obtain ⟨n, a, b, c, ha, hc, frame⟩ :=
    OriginalTheTransportedCutoffAgreesOnOverlapsAndHasCompactLocalDerivative.the_transported_cutoff_agrees_on_overlaps_and_has_compact_local_derivative
      X Y B P J L pairs hp hL hB hs χ hχ
  refine ⟨n, a, b, c, ha, hc, ?_⟩
  intro D _ _ x f U V G hV hG hf hA hC W
  obtain ⟨heq, hd, hk, _⟩ := frame D x f U V G hV hG hf hA hC
  refine ⟨heq, hd, hk, ?_⟩
  intro H
  have hmem : ∀ p q, B p q ∈ H := fun p q => Submodule.subset_span ⟨p, q, rfl⟩
  let embed : X →L[ℝ] WithLp 2 (X × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X ℝ)
  have hi : ContDiffAt ℝ ∞ (fun t => i (f t)) x :=
    embed.contDiff.contDiffAt.comp x hf
  let g := fun (j : Fin n) (t : D) => χ (f t) * c j (i (f t))
  have hg : ∀ j, ContDiffAt ℝ ∞ (g j) x := fun j =>
    (hχ.contDiffAt.comp x hf).mul ((c j).contDiff.contDiffAt.comp x hi)
  let F := fun (j : Fin n) (t : D) => g j t • B (U t (a j)) (U t (b j))
  have hw : W x ∈ H ∧ ∀ v, fderiv ℝ W x v ∈ H := by
    refine finiteSumInSpan F x H ?_
    intro j
    exact weightedColumnInSpan B H hmem (g j) (fun t => U t (a j))
      (fun t => U t (b j)) x (hg j) (hA j) (hC j)
  have hx : G x ∈ H := by
    have e : G x = W x := heq.self_of_nhds
    rw [e]
    exact hw.1
  have hv : ∀ v, fderiv ℝ G x v ∈ H := by
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    exact hw.2
  exact ⟨hx, hv, scalarMultipleInSpan G x H hd hk hx hv⟩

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
      let H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      G x ∈ H ∧ (∀ v : D, fderiv ℝ G x v ∈ H) ∧
      ∀ s : D → ℝ, ContDiffAt ℝ ∞ s x →
        let Z := fun t => s t • G t
        ContDiffAt ℝ ∞ Z x ∧ IsCompactOperator (fderiv ℝ Z x : D → Y) ∧
        (∀ v : D, fderiv ℝ Z x v ∈ H) := differentiating_the_transported_correction_stays_in_the_algebraic_bracket_span.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDifferentiatingTheTransportedCorrectionStaysInTheAlgebraicBracketSpan
