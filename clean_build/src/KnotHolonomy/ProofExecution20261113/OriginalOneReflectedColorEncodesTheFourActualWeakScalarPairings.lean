import KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReflectedColorEncodesTheFourActualWeakScalarPairings

open private smooth_matrix apply_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint

/- Only one colour is read. Keeping the four coordinates as a sum
   avoids expanding the individual rows of the matrix. -/
private theorem single_color_inner (z : C) (y : Fin 4 → ℝ) :
    ⟪z, (WithLp.toLp 2 (fun p : I => if p.1 = 0 then y p.2 else 0) : C)⟫_ℝ =
      ∑ i : Fin 4, y i * z.ofLp (0,i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

private theorem forcing_inner (z : C) (h : Fin 3 → ℝ) :
    ⟪z, (WithLp.toLp 2
      (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) h p.2 else 0) : C)⟫_ℝ =
        ∑ t : Fin 3, z.ofLp (0,t.succ) * h t := by
  rw [single_color_inner z (fun k => Fin.cases (0 : ℝ) h k)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem read_derivative (v : V → C) (hv : ContDiff ℝ ∞ v)
    (w e : V) (k : Fin 4) :
    (fderiv ℝ v w e).ofLp (0,k) =
      fderiv ℝ (fun x => (v x).ofLp (0,k)) w e := by
  let πk : C →L[ℝ] ℝ := EuclideanSpace.proj (0,k)
  have hd : DifferentiableAt ℝ v w := hv.differentiable (by simp) w
  change πk (fderiv ℝ v w e) = fderiv ℝ (πk ∘ v) w e
  rw [(πk.hasFDerivAt.comp w hd.hasFDerivAt).fderiv]
  rfl

private theorem read_sum_add (x : Fin 4 → C) (y : C) (i : Fin 4) :
    ((∑ j, x j) + y).ofLp (0,i) =
      (∑ j, (x j).ofLp (0,i)) + y.ofLp (0,i) := by
  let πi : C →L[ℝ] ℝ := EuclideanSpace.proj (0,i)
  change πi ((∑ j, x j) + y) = (∑ j, πi (x j)) + πi y
  rw [map_add, map_sum]

/- Separate the divergence column from the three differentiated tests. -/
private theorem principal_column (r s a : ℝ) (q : Fin 3 → ℝ) (z : C) :
    (∑ k : Fin 4, Fin.cases (r * a) (fun t => r * s * q t) k * z.ofLp (0,k)) =
      r * (a * z.ofLp (0,0)) +
        ∑ t : Fin 3, r * s * (z.ofLp (0,t.succ) * q t) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  refine congrArg₂ (· + ·) (mul_assoc _ _ _) ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc (r * s), mul_comm (q t)]

private theorem lower_column (r s : ℝ) (l : Fin 3 → ℝ) (z : C) :
    (∑ k : Fin 4, Fin.cases (0 : ℝ) (fun t => r * s * l t) k * z.ofLp (0,k)) =
      ∑ t : Fin 3, r * s * (z.ofLp (0,t.succ) * l t) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc (r * s), mul_comm (l t)]

private theorem collect_directions (r s : ℝ) (a : Fin 4 → ℝ)
    (q : Fin 3 → Fin 4 → ℝ) (l : Fin 3 → ℝ)
    (x : Fin 4 → C) (z : C) :
    (∑ j : Fin 4, (r * (a j * (x j).ofLp (0,0)) +
      ∑ t : Fin 3, r * s * ((x j).ofLp (0,t.succ) * q t j))) +
      (∑ t : Fin 3, r * s * (z.ofLp (0,t.succ) * l t)) =
    r * (∑ j, a j * (x j).ofLp (0,0)) +
      ∑ t : Fin 3, r * s * (z.ofLp (0,t.succ) * l t +
        ∑ j, (x j).ofLp (0,t.succ) * q t j) := by
  rw [Finset.sum_add_distrib, add_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, add_comm, ← mul_add]

private theorem cancel_row (r s z a : ℝ) (b : Fin 3 → ℝ) (hr : r * r = 1) :
    r * z * (r * a + ∑ t, r * s * b t) =
      z * a + ∑ t, s * (z * b t) := by
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc
      r * z * (r * a) = (r * r) * (z * a) := by ring
      _ = z * a := by rw [hr, one_mul]
  · apply Finset.sum_congr rfl
    intro t _
    calc
      r * z * (r * s * b t) = (r * r) * (s * (z * b t)) := by ring
      _ = s * (z * b t) := by rw [hr, one_mul]

private theorem row_pairing (r s z : ℝ) (hr : r * r = 1)
    (a : Fin 4 → ℝ) (q : Fin 3 → Fin 4 → ℝ) (l : Fin 3 → ℝ)
    (x : Fin 4 → C) (v : C) :
    r * z * ((∑ j : Fin 4, ∑ k : Fin 4,
      Fin.cases (r * a j) (fun t => r * s * q t j) k * (x j).ofLp (0,k)) +
      (∑ k : Fin 4, Fin.cases (0 : ℝ) (fun t => r * s * l t) k * v.ofLp (0,k))) =
    z * (∑ j, a j * (x j).ofLp (0,0)) +
      ∑ t : Fin 3, s * (z * (v.ofLp (0,t.succ) * l t +
        ∑ j, (x j).ofLp (0,t.succ) * q t j)) := by
  have hprincipal :
      (∑ j : Fin 4, ∑ k : Fin 4,
        Fin.cases (r * a j) (fun t => r * s * q t j) k * (x j).ofLp (0,k)) =
      ∑ j : Fin 4, (r * (a j * (x j).ofLp (0,0)) +
        ∑ t : Fin 3, r * s * ((x j).ofLp (0,t.succ) * q t j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact principal_column r s (a j) (fun t => q t j) (x j)
  rw [hprincipal, lower_column r s l v, collect_directions r s a q l x v]
  exact cancel_row r s z _ (fun t : Fin 3 => v.ofLp (0,t.succ) * l t +
    ∑ j, (x j).ofLp (0,t.succ) * q t j) hr

/- Use the actual matrix action separately for each direction and for
   the zeroth order coefficient. -/
private theorem read_operator (P : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → C) (v : C) (i : Fin 4) :
    let A := fun j : Fin 4 => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun h k => if h.1 = k.1 then P h.2 j k.2 else 0);
    let B := Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun h k => if h.1 = k.1 then D h.2 k.2 else 0);
    ((∑ j, A j (x j)) + B v).ofLp (0,i) =
      (∑ j, ∑ k : Fin 4, P i j k * (x j).ofLp (0,k)) +
      (∑ k : Fin 4, D i k * v.ofLp (0,k)) := by
  intro A B
  rw [read_sum_add (fun j => A j (x j)) (B v) i]
  refine congrArg₂ (· + ·) ?_ (apply_matrix D v 0 i)
  apply Finset.sum_congr rfl
  intro j _
  exact apply_matrix (fun u k => P u j k) (x j) 0 i

private theorem collect_rows (s : ℝ) (a : Fin 4 → ℝ)
    (b : Fin 3 → Fin 4 → ℝ) :
    (∑ i, (a i + ∑ t, s * b t i)) =
      (∑ i, a i) + ∑ t, s * (∑ i, b t i) := by
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)

private theorem differentiate_rows (E : Fin 4 → V) (v : V → C)
    (hv : ContDiff ℝ ∞ v) (w : V) (s : ℝ) (Z : Fin 4 → ℝ)
    (H : G4) (Q : Fin 3 → Fin 4 → Fin 4 → ℝ) (L : Fin 3 → Fin 4 → ℝ) :
    let x := fun j => fderiv ℝ v w (E j);
    let ψ := fun (k : Fin 4) (y : V) => (v y).ofLp (0,k);
    (∑ i, (Z i * (∑ j, H i j * (x j).ofLp (0,0)) +
      ∑ t : Fin 3, s * (Z i * ((v w).ofLp (0,t.succ) * L t i +
        ∑ j, (x j).ofLp (0,t.succ) * Q t i j)))) =
    (∑ i, Z i * (∑ j, H i j * fderiv ℝ (ψ 0) w (E j))) +
      ∑ t : Fin 3, s * (∑ i, Z i * (ψ t.succ w * L t i +
        ∑ j, fderiv ℝ (ψ t.succ) w (E j) * Q t i j)) := by
  intro x ψ
  have hx (j k : Fin 4) :
      (x j).ofLp (0,k) = fderiv ℝ (ψ k) w (E j) :=
    read_derivative v hv w (E j) k
  simp only [hx]
  exact collect_rows s (fun i => Z i * (∑ j, H i j * fderiv ℝ (ψ 0) w (E j)))
    (fun t i => Z i * (ψ t.succ w * L t i +
      ∑ j, fderiv ℝ (ψ t.succ) w (E j) * Q t i j))

/-- The reflected equation on colour zero pairs the divergence with the
first coordinate and each exterior test with its own successor coordinate. -/
theorem one_reflected_color_encodes_the_four_actual_weak_scalar_pairings :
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
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ),
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  ∀ v : V → C, ContDiff ℝ ∞ v →
  let ψ := fun (k : Fin 4) (w : V) => (v w).ofLp (0,k);
  let J := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  ∀ w : V, ⟪(∑ j, A w j (fderiv ℝ v w (E j))) + B w (v w), Y w⟫_ℝ =
      J (ψ 0) w + ∑ t : Fin 3, T t (ψ t.succ) w ∧
    ⟪v w, f w⟫_ℝ = ∑ t : Fin 3, ψ t.succ w * h w t := by
  intro U E s H Q L hH hQ hL R P A D B
  have hP (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun w => P w i j k) U := by
    refine Fin.cases ?_ (fun t => ?_) k
    · exact (contDiffOn_const (c := R i)).mul (hH i j)
    · exact (contDiffOn_const (c := R i * s)).mul (hQ t i j)
  have hD (i k : Fin 4) : ContDiffOn ℝ ∞ (fun w => D w i k) U := by
    refine Fin.cases ?_ (fun t => ?_) k
    · exact contDiffOn_const
    · exact (contDiffOn_const (c := R i * s)).mul (hL t i)
  refine ⟨?_, smooth_matrix D hD, ?_⟩
  · intro j
    exact smooth_matrix (fun w i k => P w i j k) (fun i k => hP i j k)
  intro Z h Y f v hv ψ J T w
  refine ⟨?_, forcing_inner (v w) (h w)⟩
  let x := fun j => fderiv ℝ v w (E j)
  let u := (∑ j, A w j (x j)) + B w (v w)
  have hread (i : Fin 4) :
      u.ofLp (0,i) =
        (∑ j, ∑ k : Fin 4, P w i j k * (x j).ofLp (0,k)) +
        (∑ k : Fin 4, D w i k * (v w).ofLp (0,k)) :=
    read_operator (P w) (D w) x (v w) i
  have hr (i : Fin 4) : R i * R i = 1 := by
    by_cases hi : i = 0 <;> simp [R, hi]
  refine Eq.trans (single_color_inner u (fun i => R i * Z w i)) ?_
  refine Eq.trans ?_ (differentiate_rows E v hv w s (Z w) (H w) (Q w) (L w))
  apply Finset.sum_congr rfl
  intro i _
  rw [hread i]
  exact row_pairing (R i) s (Z w i) (hr i) (H w i)
    (fun t => Q w t i) (fun t => L w t i) x (v w)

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
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ),
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  ∀ v : V → C, ContDiff ℝ ∞ v →
  let ψ := fun (k : Fin 4) (w : V) => (v w).ofLp (0,k);
  let J := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  ∀ w : V, ⟪(∑ j, A w j (fderiv ℝ v w (E j))) + B w (v w), Y w⟫_ℝ =
      J (ψ 0) w + ∑ t : Fin 3, T t (ψ t.succ) w ∧
    ⟪v w, f w⟫_ℝ = ∑ t : Fin 3, ψ t.succ w * h w t := one_reflected_color_encodes_the_four_actual_weak_scalar_pairings

end KnotHolonomy.ProofExecution20261113.OriginalOneReflectedColorEncodesTheFourActualWeakScalarPairings
