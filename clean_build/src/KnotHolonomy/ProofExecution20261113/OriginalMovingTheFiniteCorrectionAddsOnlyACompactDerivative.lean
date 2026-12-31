import KnotHolonomy.ProofExecution20261113.OriginalFinitePolarizedColumnsTransportTheWholeCorrectionInEveryActualFrame

noncomputable section
open scoped ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative

universe u

private theorem scalarColumn
    {D Y : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : D →L[ℝ] ℝ) (y : Y) :
    IsCompactOperator (r.smulRight y : D → Y) := by
  have hr : IsCompactOperator (r : D → ℝ) :=
    isCompactOperator_of_locallyCompactSpace_dom r
  exact hr.continuous_comp (g := fun t : ℝ => t • y) (continuous_id.smul continuous_const)

private theorem compactMovingColumn
    {X Y D : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : X →L[ℝ] X →L[ℝ] Y)
    (hB : ∀ p, IsCompactOperator (B p : X → Y))
    (hs : ∀ p q, B p q = B q p)
    (g : D → ℝ) (A C : D → X)
    (hg : ContDiff ℝ ∞ g) (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C)
    (x : D) :
    DifferentiableAt ℝ (fun z => g z • B (A z) (C z)) x ∧
      IsCompactOperator (fderiv ℝ (fun z => g z • B (A z) (C z)) x : D → Y) := by
  have dg := (hg.differentiable (by simp) x).hasFDerivAt
  have da := (hA.differentiable (by simp) x).hasFDerivAt
  have dc := (hC.differentiable (by simp) x).hasFDerivAt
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

private theorem compactSum
    {D Y : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (F : Fin n → D → Y) (x : D)
    (h : ∀ i, DifferentiableAt ℝ (F i) x ∧
      IsCompactOperator (fderiv ℝ (F i) x : D → Y)) :
    IsCompactOperator (fderiv ℝ (fun z => ∑ i, F i z) x : D → Y) := by
  rw [fderiv_fun_sum (A := F) (fun i _ => (h i).1)]
  suffices aux : ∀ s : Finset (Fin n),
      IsCompactOperator ((∑ i ∈ s, fderiv ℝ (F i) x : D →L[ℝ] Y) : D → Y) from
    aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).2.add ih

theorem moving_the_finite_correction_adds_only_a_compact_derivative :
∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    (∀ (U : X →ₗ[ℝ] X) (V : Y →ₗ[ℝ] Y),
      (∀ x z, V (B x z) = B (U x) (U z)) →
      ∀ (t : ℝ) v, V (t • L v) = ∑ i, (t * c i v) • B (U (a i)) (U (b i))) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (f : D → WithLp 2 (X × ℝ)) (h : D → ℝ) (A C : Fin n → D → X),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, ContDiff ℝ ∞ (C i)) →
      let G : D → Y := fun x => ∑ i, (h x * c i (f x)) • B (A i x) (C i x)
      ContDiff ℝ ∞ G ∧ ∀ x, IsCompactOperator (fderiv ℝ G x : D → Y) := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hs
  obtain ⟨n, a, b, c, ha, hc, hv, smooth⟩ :=
    OriginalFinitePolarizedColumnsTransportTheWholeCorrectionInEveryActualFrame.finite_polarized_columns_transport_the_whole_correction_in_every_actual_frame
      X Y B P J L pairs hp hL
  refine ⟨n, a, b, c, ha, hc, hv, ?_⟩
  intro D _ _ f h A C hf hh hA hC G
  refine ⟨smooth D f h A C hf hh hA hC, ?_⟩
  intro x
  refine compactSum (fun i : Fin n => fun z => (h z * c i (f z)) • B (A i z) (C i z)) x ?_
  intro i
  exact compactMovingColumn B hB hs (fun z => h z * c i (f z)) (A i) (C i)
    (hh.mul ((c i).contDiff.comp hf)) (hA i) (hC i) x

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    (∀ (U : X →ₗ[ℝ] X) (V : Y →ₗ[ℝ] Y),
      (∀ x z, V (B x z) = B (U x) (U z)) →
      ∀ (t : ℝ) v, V (t • L v) = ∑ i, (t * c i v) • B (U (a i)) (U (b i))) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (f : D → WithLp 2 (X × ℝ)) (h : D → ℝ) (A C : Fin n → D → X),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, ContDiff ℝ ∞ (C i)) →
      let G : D → Y := fun x => ∑ i, (h x * c i (f x)) • B (A i x) (C i x)
      ContDiff ℝ ∞ G ∧ ∀ x, IsCompactOperator (fderiv ℝ G x : D → Y) := moving_the_finite_correction_adds_only_a_compact_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalMovingTheFiniteCorrectionAddsOnlyACompactDerivative
