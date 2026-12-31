import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical Topology
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap


private def dir (j : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) : (Quaternion ℝ) :=
  fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))

private def cov (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) : (Quaternion ℝ) :=
  dir j f x + B j x * f x - f x * A j x

private def err (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) : (Quaternion ℝ) :=
  -(cov B A f j x * star (f x))

private theorem right_one (q : (Quaternion ℝ)) (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
    Quaternion.coe_one]

private theorem left_one (q : (Quaternion ℝ)) (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
    Quaternion.coe_one]

private theorem recovery (l r : (Quaternion ℝ)) (hl : ‖l‖ = 1) :
    r * star l * l = r := by
  rw [mul_assoc, left_one l hl, mul_one]

private theorem unit_overlap (l r : (Quaternion ℝ)) (hl : ‖l‖ = 1) (hr : ‖r‖ = 1) :
    ‖r * star l‖ = 1 := by
  rw [norm_mul, Quaternion.norm_star, hl, hr, one_mul]

private theorem directional_product
    (f g : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 4) :
    dir j (fun y => f y * g y) x =
      f x * dir j g x + dir j f x * g x := by
  unfold dir
  rw [fderiv_fun_mul' hf hg]
  rfl

-- The intermediate connection occurs twice with opposite signs.
private theorem cov_product
    (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (f g : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 4) :
    cov B A (fun y => f y * g y) j x =
      f x * cov B A g j x + cov B B f j x * g x := by
  unfold cov
  rw [directional_product f g x hf hg j]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_assoc]
  abel

private theorem cov_congr
    (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (f g : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (he : f =ᶠ[𝓝 x] g) (j : Fin 4) :
    cov B A f j x = cov B A g j x := by
  have hd : fderiv ℝ f x = fderiv ℝ g x := he.fderiv_eq
  unfold cov dir
  rw [hd, he.eq_of_nhds]

private theorem undo_err
    (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (p : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hp : ‖p x‖ = 1) (j : Fin 4) :
    cov B A p j x = -(err B A p j x * p x) := by
  unfold err
  rw [neg_mul, neg_neg, recovery _ _ hp]

private theorem cancellation
    (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (l r q : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hl : DifferentiableAt ℝ l x) (hq : DifferentiableAt ℝ q x)
    (ul : ‖l x‖ = 1) (ur : ‖r x‖ = 1)
    (he : (fun y => q y * l y) =ᶠ[𝓝 x] r) (j : Fin 4) :
    cov B B q j x = q x * err B A l j x - err B A r j x * q x := by
  have h := cov_congr B A _ _ x he j
  rw [cov_product B A q l x hq hl, undo_err B A l x ul,
    undo_err B A r x ur] at h
  have hr : q x * l x = r x := he.eq_of_nhds
  have hmul : cov B B q j x * l x =
      (q x * err B A l j x - err B A r j x * q x) * l x := by
    rw [sub_mul, mul_assoc, mul_assoc (err B A r j x), hr]
    rw [mul_neg] at h
    rw [sub_eq_add_neg, ← h]
    abel
  have hcancel := congrArg (fun t : (Quaternion ℝ) => t * star (l x)) hmul
  simpa only [mul_assoc, right_one _ ul, mul_one] using hcancel

private theorem estimate (q l r : (Quaternion ℝ)) (hq : ‖q‖ = 1) :
    ‖q * l - r * q‖ ^ 2 ≤ 2 * (‖l‖ ^ 2 + ‖r‖ ^ 2) := by
  have h := norm_sub_le (q * l) (r * q)
  rw [norm_mul, norm_mul, hq, one_mul, mul_one] at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  exact hs.trans (by nlinarith only [sq_nonneg (‖l‖ - ‖r‖)])

private theorem sum_estimate (q : (Quaternion ℝ)) (l r v : Fin 4 → (Quaternion ℝ)) (hq : ‖q‖ = 1)
    (he : ∀ j, v j = q * l j - r j * q) :
    ∑ j, ‖v j‖ ^ 2 ≤ 2 * ((∑ j, ‖l j‖ ^ 2) + ∑ j, ‖r j‖ ^ 2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [he]
  exact estimate q (l j) (r j) hq

private theorem parallel_error
    (B A : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (l p : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hl : DifferentiableAt ℝ l x) (hp : DifferentiableAt ℝ p x)
    (up : ‖p x‖ = 1) (j : Fin 4) (hpar : cov B B p j x = 0) :
    err B A (fun y => p y * l y) j x = p x * err B A l j x * star (p x) ∧
    ‖err B A (fun y => p y * l y) j x‖ = ‖err B A l j x‖ := by
  have e : err B A (fun y => p y * l y) j x =
      p x * err B A l j x * star (p x) := by
    unfold err
    rw [cov_product B A p l x hp hl, hpar, zero_mul, add_zero, star_mul]
    simp only [mul_assoc, mul_neg, neg_mul]
  refine ⟨e, ?_⟩
  rw [e, norm_mul, norm_mul, Quaternion.norm_star, up, one_mul, mul_one]

private theorem distance_under_unit (l r p : (Quaternion ℝ)) (ul : ‖l‖ = 1) (up : ‖p‖ = 1) :
    ‖r - p * l‖ = ‖r * star l - p‖ ∧
    ‖r * star l - p‖ = ‖r * star l * star p - 1‖ := by
  constructor
  · calc
      _ = ‖(r - p * l) * star l‖ := by rw [norm_mul, Quaternion.norm_star, ul, mul_one]
      _ = _ := by rw [sub_mul, mul_assoc p, right_one _ ul, mul_one]
  · calc
      _ = ‖(r * star l - p) * star p‖ := by rw [norm_mul, Quaternion.norm_star, up, mul_one]
      _ = _ := by rw [sub_mul, right_one _ up]

private theorem matrix_derivative
    (ρ : (Quaternion ℝ) →L[ℝ] Matrix2) (Q : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4)))
    (hq : DifferentiableAt ℝ Q x) :
    DifferentiableAt ℝ (fun y => ρ (Q y)) x ∧
    ∀ j, fderiv ℝ (fun y => ρ (Q y)) x (EuclideanSpace.single j (1 : ℝ)) =
      ρ (dir j Q x) := by
  have hh : HasFDerivAt (fun y => ρ (Q y)) (ρ.comp (fderiv ℝ Q x)) x :=
    ρ.hasFDerivAt.comp x hq.hasFDerivAt
  refine ⟨hh.differentiableAt, ?_⟩
  intro j
  rw [hh.fderiv]
  rfl

theorem the_large_connection_cancels_in_the_actual_quaternion_overlap :
  ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (U : Set (EuclideanSpace ℝ (Fin 4))) (pL pR : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    IsOpen U →
    (∀ x ∈ U, DifferentiableAt ℝ pL x ∧ ‖pL x‖ = 1) →
    (∀ x ∈ U, DifferentiableAt ℝ pR x ∧ ‖pR x‖ = 1) →
    let d := fun (j : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))
    let a := fun (p : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      -((d j p x + B j x * p x - p x * A j x) * star (p x))
    let Q := fun x => pR x * star (pL x)
    let DB := fun (j : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      d j f x + B j x * f x - f x * B j x
    ∃ (ρ : (Quaternion ℝ) →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] (Quaternion ℝ)),
      (∀ q : (Quaternion ℝ),
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ x ∈ U, DifferentiableAt ℝ Q x ∧ ‖Q x‖ = 1 ∧ Q x * pL x = pR x ∧
        ρ (Q x) = ρ (pR x) * star (ρ (pL x)) ∧
        ρ (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        DifferentiableAt ℝ (fun y => ρ (Q y)) x ∧
        (∀ j, DB j Q x = Q x * a pL j x - a pR j x * Q x ∧
          ρ (DB j Q x) =
            fderiv ℝ (fun y => ρ (Q y)) x (EuclideanSpace.single j (1 : ℝ)) +
              ρ (B j x) * ρ (Q x) - ρ (Q x) * ρ (B j x) ∧
          ρ (DB j Q x) =
            ρ (Q x) * ρ (a pL j x) - ρ (a pR j x) * ρ (Q x) ∧
          ψ (ρ (Q x) * ρ (a pL j x) - ρ (a pR j x) * ρ (Q x)) = DB j Q x ∧
          (Matrix.trace (star (ρ (DB j Q x)) * ρ (DB j Q x))).re =
            2 * ‖DB j Q x‖ ^ 2) ∧
        (∑ j, ‖DB j Q x‖ ^ 2) ≤
          2 * ((∑ j, ‖a pL j x‖ ^ 2) + ∑ j, ‖a pR j x‖ ^ 2)) ∧
      ∀ P : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
        (∀ x ∈ U, DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧ ∀ j, DB j P x = 0) →
        let pL' := fun x => P x * pL x
        ∀ x ∈ U, DifferentiableAt ℝ pL' x ∧ ‖pL' x‖ = 1 ∧
          (∀ j, a pL' j x = P x * a pL j x * star (P x) ∧
            ‖a pL' j x‖ = ‖a pL j x‖) ∧
          (∑ j, ‖a pL' j x‖ ^ 2) = (∑ j, ‖a pL j x‖ ^ 2) ∧
          ‖pR x - pL' x‖ = ‖Q x - P x‖ ∧
          ‖Q x - P x‖ = ‖Q x * star (P x) - 1‖ := by
  intro A B U pL pR hU hL hR d a Q DB
  have hzero : (0 : Matrix2) ∈ su2 := by simp
  obtain ⟨ρ, ψ, he, _, hi, hm, hs, hu, ht, _, _, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 hzero hzero
  refine ⟨ρ, ψ, he, hi, ?_, ?_⟩
  · intro x hx
    obtain ⟨dl, ul⟩ := hL x hx
    obtain ⟨dr, ur⟩ := hR x hx
    let S : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
      { toFun := star
        map_add' := fun a b => star_add a b
        map_smul' := fun r q => Quaternion.star_smul r q }
    have ds : DifferentiableAt ℝ (fun y => star (pL y)) x :=
      S.toContinuousLinearMap.differentiableAt.comp x dl
    have dq : DifferentiableAt ℝ Q x := dr.mul ds
    have uq : ‖Q x‖ = 1 := unit_overlap _ _ ul ur
    have localEq : (fun y => Q y * pL y) =ᶠ[𝓝 x] pR := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact recovery _ _ (hL y hy).2
    have cancel (j : Fin 4) :
        DB j Q x = Q x * a pL j x - a pR j x * Q x :=
      cancellation B A pL pR Q x dl dq ul ur localEq j
    obtain ⟨dρ, edρ⟩ := matrix_derivative ρ Q x dq
    refine ⟨dq, uq, localEq.eq_of_nhds, ?_, (hu _).2.2.2.mpr uq, dρ, ?_, ?_⟩
    · unfold Q
      rw [hm, hs]
    · intro j
      have em : ρ (DB j Q x) =
          ρ (Q x) * ρ (a pL j x) - ρ (a pR j x) * ρ (Q x) := by
        rw [cancel, map_sub, hm (Q x) (a pL j x), hm (a pR j x) (Q x)]
      refine ⟨cancel j, ?_, em, ?_, ?_⟩
      · rw [edρ]
        change ρ (dir j Q x + B j x * Q x - Q x * B j x) = _
        rw [map_sub, map_add, hm (B j x) (Q x), hm (Q x) (B j x)]
      · rw [← em, hi]
      · rw [ht, real_inner_self_eq_norm_sq]
    · exact sum_estimate (Q x) (fun j => a pL j x) (fun j => a pR j x)
        (fun j => DB j Q x) uq cancel
  · intro P hP pL' x hx
    obtain ⟨dl, ul⟩ := hL x hx
    obtain ⟨dp, up, hpar⟩ := hP x hx
    have hcorr (j : Fin 4) :
        a pL' j x = P x * a pL j x * star (P x) ∧ ‖a pL' j x‖ = ‖a pL j x‖ :=
      parallel_error B A pL P x dl dp up j (hpar j)
    refine ⟨dp.mul dl, ?_, hcorr, ?_, distance_under_unit _ _ _ ul up⟩
    · unfold pL'
      rw [norm_mul, up, ul, one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [(hcorr j).2]

private theorem checkedExpected :
  ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (U : Set (EuclideanSpace ℝ (Fin 4))) (pL pR : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    IsOpen U →
    (∀ x ∈ U, DifferentiableAt ℝ pL x ∧ ‖pL x‖ = 1) →
    (∀ x ∈ U, DifferentiableAt ℝ pR x ∧ ‖pR x‖ = 1) →
    let d := fun (j : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))
    let a := fun (p : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      -((d j p x + B j x * p x - p x * A j x) * star (p x))
    let Q := fun x => pR x * star (pL x)
    let DB := fun (j : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      d j f x + B j x * f x - f x * B j x
    ∃ (ρ : (Quaternion ℝ) →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] (Quaternion ℝ)),
      (∀ q : (Quaternion ℝ),
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ x ∈ U, DifferentiableAt ℝ Q x ∧ ‖Q x‖ = 1 ∧ Q x * pL x = pR x ∧
        ρ (Q x) = ρ (pR x) * star (ρ (pL x)) ∧
        ρ (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        DifferentiableAt ℝ (fun y => ρ (Q y)) x ∧
        (∀ j, DB j Q x = Q x * a pL j x - a pR j x * Q x ∧
          ρ (DB j Q x) =
            fderiv ℝ (fun y => ρ (Q y)) x (EuclideanSpace.single j (1 : ℝ)) +
              ρ (B j x) * ρ (Q x) - ρ (Q x) * ρ (B j x) ∧
          ρ (DB j Q x) =
            ρ (Q x) * ρ (a pL j x) - ρ (a pR j x) * ρ (Q x) ∧
          ψ (ρ (Q x) * ρ (a pL j x) - ρ (a pR j x) * ρ (Q x)) = DB j Q x ∧
          (Matrix.trace (star (ρ (DB j Q x)) * ρ (DB j Q x))).re =
            2 * ‖DB j Q x‖ ^ 2) ∧
        (∑ j, ‖DB j Q x‖ ^ 2) ≤
          2 * ((∑ j, ‖a pL j x‖ ^ 2) + ∑ j, ‖a pR j x‖ ^ 2)) ∧
      ∀ P : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
        (∀ x ∈ U, DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧ ∀ j, DB j P x = 0) →
        let pL' := fun x => P x * pL x
        ∀ x ∈ U, DifferentiableAt ℝ pL' x ∧ ‖pL' x‖ = 1 ∧
          (∀ j, a pL' j x = P x * a pL j x * star (P x) ∧
            ‖a pL' j x‖ = ‖a pL j x‖) ∧
          (∑ j, ‖a pL' j x‖ ^ 2) = (∑ j, ‖a pL j x‖ ^ 2) ∧
          ‖pR x - pL' x‖ = ‖Q x - P x‖ ∧
          ‖Q x - P x‖ = ‖Q x * star (P x) - 1‖ := the_large_connection_cancels_in_the_actual_quaternion_overlap

end KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap
