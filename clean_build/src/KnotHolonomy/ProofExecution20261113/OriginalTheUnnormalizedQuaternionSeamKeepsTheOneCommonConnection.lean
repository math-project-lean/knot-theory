import KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap
import Mathlib.Analysis.Calculus.FDeriv.Add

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

open KnotHolonomy.ProofExecution20261113
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

open OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap
open private dir cov directional_product cov_product left_one from
  KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUnnormalizedQuaternionSeamKeepsTheOneCommonConnection

-- Conjugation reverses the two actions. No length enters this rule.
private def realConjugation : Q →L[ℝ] Q :=
  let S : Q →ₗ[ℝ] Q :=
    { toFun := star
      map_add' := fun a b => star_add a b
      map_smul' := fun r q => Quaternion.star_smul r q }
  S.toContinuousLinearMap

private theorem conjugation_derivative
    (L : E4 → Q) (x : E4) (hL : DifferentiableAt ℝ L x) :
    HasFDerivAt (fun y => star (L y))
      (realConjugation.comp (fderiv ℝ L x)) x :=
  realConjugation.hasFDerivAt.comp x hL.hasFDerivAt

private theorem dir_conjugate
    (i : Fin 4) (L : E4 → Q) (x : E4) (hL : DifferentiableAt ℝ L x) :
    dir i (fun y => star (L y)) x = star (dir i L x) := by
  unfold dir
  rw [(conjugation_derivative L x hL).fderiv]
  rfl

private theorem conjugate_connection
    (B C : Fin 4 → E4 → Q) (L : E4 → Q) (i : Fin 4) (x : E4)
    (hB : (B i x).re = 0) (hC : (C i x).re = 0) :
    DifferentiableAt ℝ L x →
    cov C B (fun y => star (L y)) i x = star (cov B C L i x) := by
  intro hL
  unfold cov
  rw [dir_conjugate i L x hL, star_sub, star_add, star_mul, star_mul,
    Quaternion.star_eq_neg.mpr hB, Quaternion.star_eq_neg.mpr hC,
    neg_mul, mul_neg]
  abel

-- The middle connection can differ from both outer ones.
private theorem mixed_product
    (A B C : Fin 4 → E4 → Q) (f g : E4 → Q) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cov A C (fun y => f y * g y) i x =
      cov A B f i x * g x + f x * cov B C g i x := by
  unfold cov
  rw [directional_product f g x hf hg i]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_assoc]
  abel

private theorem overlap_row
    (B C : Fin 4 → E4 → Q) (L M : E4 → Q) (i : Fin 4) (x : E4)
    (hL : DifferentiableAt ℝ L x) (hM : DifferentiableAt ℝ M x)
    (hB : (B i x).re = 0) (hC : (C i x).re = 0)
    (r s : Q) (hr : cov B C L i x = r) (hs : cov B C M i x = s) :
    cov B B (fun y => M y * star (L y)) i x =
      s * star (L x) + M x * star r := by
  rw [mixed_product B C B M (fun y => star (L y)) i x hM
      (conjugation_derivative L x hL).differentiableAt,
    conjugate_connection B C L i x hB hC hL, hr, hs]

private theorem add_rows
    (B : Fin 4 → E4 → Q) (f g : E4 → Q) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cov B B (fun y => f y + g y) i x =
      cov B B f i x + cov B B g i x := by
  have h : dir i (fun y => f y + g y) x = dir i f x + dir i g x := by
    unfold dir
    rw [fderiv_fun_add hf hg]
    rfl
  unfold cov
  rw [h, mul_add, add_mul]
  abel

private theorem sub_rows
    (B : Fin 4 → E4 → Q) (f g : E4 → Q) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cov B B (fun y => f y - g y) i x =
      cov B B f i x - cov B B g i x := by
  have h : dir i (fun y => f y - g y) x = dir i f x - dir i g x := by
    unfold dir
    rw [fderiv_fun_sub hf hg]
    rfl
  unfold cov
  rw [h, mul_sub, sub_mul]
  abel

private theorem cutoff_row
    (B : Fin 4 → E4 → Q) (θ : E4 → ℝ) (f : E4 → Q)
    (i : Fin 4) (x : E4)
    (hθ : DifferentiableAt ℝ θ x) (hf : DifferentiableAt ℝ f x) :
    cov B B (fun y => θ y • f y) i x =
      fderiv ℝ θ x (EuclideanSpace.single i (1 : ℝ)) • f x +
        θ x • cov B B f i x := by
  have h : dir i (fun y => θ y • f y) x =
      θ x • dir i f x +
        fderiv ℝ θ x (EuclideanSpace.single i (1 : ℝ)) • f x := by
    unfold dir
    rw [fderiv_fun_smul hθ hf]
    rfl
  unfold cov
  rw [h, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub, smul_add]
  abel

private theorem interpolate_row
    (B : Fin 4 → E4 → Q) (θ : E4 → ℝ) (P T : E4 → Q)
    (i : Fin 4) (x : E4)
    (hθ : DifferentiableAt ℝ θ x) (hP : DifferentiableAt ℝ P x)
    (hT : DifferentiableAt ℝ T x) (hpar : cov B B P i x = 0)
    (g : Q) (hg : cov B B T i x = g) :
    cov B B (fun y => P y + θ y • (T y - P y)) i x =
      fderiv ℝ θ x (EuclideanSpace.single i (1 : ℝ)) • (T x - P x) +
        θ x • g := by
  have hd : DifferentiableAt ℝ (fun y => T y - P y) x := hT.sub hP
  have hs : DifferentiableAt ℝ (fun y => θ y • (T y - P y)) x :=
    hθ.smul hd
  rw [add_rows B P _ i x hP hs,
    cutoff_row B θ _ i x hθ hd, sub_rows B T P i x hT hP,
    hpar, hg, zero_add, sub_zero]

private theorem rotated_row
    (B C : Fin 4 → E4 → Q) (H U L : E4 → Q) (i : Fin 4) (x : E4)
    (hH : DifferentiableAt ℝ H x) (hU : DifferentiableAt ℝ U x)
    (hL : DifferentiableAt ℝ L x) (hpar : cov B B H i x = 0)
    (a r : Q) (ha : cov B B U i x = a) (hr : cov B C L i x = r) :
    cov B C (fun y => H y * (U y * L y)) i x =
      H x * (U x * r + a * L x) := by
  have hd : DifferentiableAt ℝ (fun y => U y * L y) x := hU.mul hL
  rw [cov_product B C H _ x hH hd i, cov_product B C U L x hU hL i,
    hpar, zero_mul, add_zero, ha, hr]

-- Only the residual slots are rescaled. In particular the two raw
-- fields in the overlap and the cutoff slope stay fixed.
private theorem scaled_overlap (l m r s : Q) (v : ℝ) :
    v • (s * star l + m * star r) =
      (v • s) * star l + m * star (v • r) := by
  rw [smul_add, Quaternion.star_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private theorem scaled_cutoff (l m r s z : Q) (a t v : ℝ) :
    v • (a • z + t • (s * star l + m * star r)) =
      a • (v • z) +
      t • ((v • s) * star l + m * star (v • r)) := by
  rw [smul_add, smul_comm v a, smul_comm v t, scaled_overlap]

private theorem scaled_rotation (h u l m r s z : Q) (a t v : ℝ) :
    v • (h * (u * r + (a • z + t • (s * star l + m * star r)) * l)) =
      h * (u * (v • r) +
        (a • (v • z) + t • ((v • s) * star l + m * star (v • r))) * l) := by
  rw [← Algebra.mul_smul_comm, smul_add, ← Algebra.mul_smul_comm,
    ← Algebra.smul_mul_assoc, scaled_cutoff]

-- Both factors use the same Y. Pair cancellation works equally for
-- a pair of raw values and for either of the two mixed pairs.
private theorem common_right (a b Y : Q) (hY : ‖Y‖ = 1) :
    (a * star Y) * star (b * star Y) = a * star b := by
  rw [star_mul, star_star, ← mul_assoc, mul_assoc a (star Y),
    left_one Y hY, mul_one]

private theorem common_right_rows
    (l m : Q) (r s : Fin 4 → Q) (Y : Q) (hY : ‖Y‖ = 1) :
    (m * star Y) * star (l * star Y) = m * star l ∧
    ∀ i, (s i * star Y) * star (l * star Y) +
      (m * star Y) * star (r i * star Y) =
        s i * star l + m * star (r i) := by
  refine ⟨common_right m l Y hY, ?_⟩
  intro i
  rw [common_right (s i) l Y hY, common_right m (r i) Y hY]

-- Quantitative bounds at a single point. The outside rotation has
-- length one, while the two inside factors may have different lengths.
private theorem overlap_interval (l m : Q)
    (hl : 1 / 2 ≤ ‖l‖) (hl' : ‖l‖ ≤ 2)
    (hm : 1 / 2 ≤ ‖m‖) (hm' : ‖m‖ ≤ 2) :
    1 / 4 ≤ ‖m * star l‖ ∧ ‖m * star l‖ ≤ 4 := by
  rw [norm_mul, Quaternion.norm_star]
  constructor
  · calc
      (1 : ℝ) / 4 = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ ‖m‖ * ‖l‖ := mul_le_mul hm hl (by norm_num) (norm_nonneg m)
  · calc
      ‖m‖ * ‖l‖ ≤ 2 * 2 :=
        mul_le_mul hm' hl' (norm_nonneg l) (by norm_num)
      _ = 4 := by norm_num

private theorem parallel_interval (t p : Q)
    (ht : 1 / 4 ≤ ‖t‖) (ht' : ‖t‖ ≤ 4) (hd : ‖t - p‖ ≤ 1 / 8) :
    1 / 8 ≤ ‖p‖ ∧ ‖p‖ ≤ 5 := by
  have h := (abs_le.mp ((abs_norm_sub_norm_le t p).trans hd))
  constructor
  · linarith only [ht, h.2]
  · linarith only [ht', h.1]

-- Measure the displacement from T, since using only the lower bound
-- for P would lose the entire available margin at the other end.
private theorem cutoff_displacement (t p : Q) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖t - (p + a • (t - p))‖ ≤ ‖t - p‖ := by
  have he : t - (p + a • (t - p)) = (1 - a) • (t - p) := by
    rw [sub_smul, one_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha')]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)

private theorem seam_interval (l m p h : Q) (a : ℝ)
    (hh : ‖h‖ = 1)
    (hl : 1 / 2 ≤ ‖l‖) (hl' : ‖l‖ ≤ 2)
    (hm : 1 / 2 ≤ ‖m‖) (hm' : ‖m‖ ≤ 2)
    (hd : ‖m * star l - p‖ ≤ 1 / 8) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let t := m * star l
    let u := p + a • (t - p)
    1 / 8 ≤ ‖p‖ ∧ ‖p‖ ≤ 5 ∧ 1 / 8 ≤ ‖u‖ ∧ 1 / 16 ≤ ‖h * (u * l)‖ := by
  intro t u
  obtain ⟨ht, ht'⟩ := overlap_interval l m hl hl' hm hm'
  obtain ⟨hp, hp'⟩ := parallel_interval t p ht ht' hd
  have htu : ‖t - u‖ ≤ 1 / 8 :=
    (cutoff_displacement t p a ha ha').trans hd
  have hu : 1 / 8 ≤ ‖u‖ :=
    (parallel_interval t u ht ht' htu).1
  refine ⟨hp, hp', hu, ?_⟩
  rw [norm_mul, hh, one_mul, norm_mul]
  calc
    (1 : ℝ) / 16 = (1 / 8) * (1 / 2) := by norm_num
    _ ≤ ‖u‖ * ‖l‖ := mul_le_mul hu hl (by norm_num) (norm_nonneg _)

theorem the_unnormalized_quaternion_seam_keeps_the_one_common_connection :
    ∀ (B C R S : Fin 4 → E4 → Q) (L M P H : E4 → Q) (θ : E4 → ℝ),
    let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (A K : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (x : E4) =>
      d i f x + A i x * f x - f x * K i x
    let T := fun x => M x * star (L x)
    let U := fun x => P x + θ x • (T x - P x)
    let F := fun x => H x * (U x * L x)
    let G := fun i x => S i x * star (L x) + M x * star (R i x)
    let e := fun (i : Fin 4) (x : E4) =>
      fderiv ℝ θ x (EuclideanSpace.single i (1 : ℝ))
    let J := fun i x => H x * (U x * R i x +
      (e i x • (T x - P x) + θ x • G i x) * L x)
    ∀ x, DifferentiableAt ℝ L x → DifferentiableAt ℝ M x →
      DifferentiableAt ℝ P x → DifferentiableAt ℝ H x → DifferentiableAt ℝ θ x →
      (∀ i, (B i x).re = 0 ∧ (C i x).re = 0 ∧
        D B C i L x = R i x ∧ D B C i M x = S i x ∧
        D B B i P x = 0 ∧ D B B i H x = 0) →
      DifferentiableAt ℝ F x ∧
      (∀ i, D B B i T x = G i x ∧
        D B B i U x = e i x • (T x - P x) + θ x • G i x ∧
        D B C i F x = J i x ∧
        ∀ v : ℝ, v • J i x =
          H x * (U x * (v • R i x) +
            (e i x • (v • (T x - P x)) +
              θ x • ((v • S i x) * star (L x) + M x * star (v • R i x))) * L x)) ∧
      ∀ Y : Q, ‖Y‖ = 1 →
        (M x * star Y) * star (L x * star Y) = T x ∧
        ∀ i, (S i x * star Y) * star (L x * star Y) +
          (M x * star Y) * star (R i x * star Y) = G i x := by
  intro B C R S L M P H θ d D T U F G e J x hL hM hP hH hθ hrows
  have hT : DifferentiableAt ℝ T x :=
    hM.mul (conjugation_derivative L x hL).differentiableAt
  have hU : DifferentiableAt ℝ U x :=
    hP.add (hθ.smul (hT.sub hP))
  have hF : DifferentiableAt ℝ F x := hH.mul (hU.mul hL)
  refine ⟨hF, ?_, ?_⟩
  · intro i
    obtain ⟨hB, hC, hr, hs, hp, hh⟩ := hrows i
    have hG : cov B B T i x = G i x :=
      overlap_row B C L M i x hL hM hB hC (R i x) (S i x) hr hs
    have hu : cov B B U i x = e i x • (T x - P x) + θ x • G i x :=
      interpolate_row B θ P T i x hθ hP hT hp (G i x) hG
    have hj : cov B C F i x = J i x :=
      rotated_row B C H U L i x hH hU hL hh
        (e i x • (T x - P x) + θ x • G i x) (R i x) hu hr
    refine ⟨hG, hu, hj, ?_⟩
    intro v
    exact scaled_rotation (H x) (U x) (L x) (M x) (R i x) (S i x)
      (T x - P x) (e i x) (θ x) v
  · intro Y hY
    exact common_right_rows (L x) (M x) (fun i => R i x) (fun i => S i x) Y hY

private theorem checkedExpected :
  ∀ (B C R S : Fin 4 → E4 → Q) (L M P H : E4 → Q) (θ : E4 → ℝ),
    let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (A K : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (x : E4) =>
      d i f x + A i x * f x - f x * K i x
    let T := fun x => M x * star (L x)
    let U := fun x => P x + θ x • (T x - P x)
    let F := fun x => H x * (U x * L x)
    let G := fun i x => S i x * star (L x) + M x * star (R i x)
    let e := fun (i : Fin 4) (x : E4) =>
      fderiv ℝ θ x (EuclideanSpace.single i (1 : ℝ))
    let J := fun i x => H x * (U x * R i x +
      (e i x • (T x - P x) + θ x • G i x) * L x)
    ∀ x, DifferentiableAt ℝ L x → DifferentiableAt ℝ M x →
      DifferentiableAt ℝ P x → DifferentiableAt ℝ H x → DifferentiableAt ℝ θ x →
      (∀ i, (B i x).re = 0 ∧ (C i x).re = 0 ∧
        D B C i L x = R i x ∧ D B C i M x = S i x ∧
        D B B i P x = 0 ∧ D B B i H x = 0) →
      DifferentiableAt ℝ F x ∧
      (∀ i, D B B i T x = G i x ∧
        D B B i U x = e i x • (T x - P x) + θ x • G i x ∧
        D B C i F x = J i x ∧
        ∀ v : ℝ, v • J i x =
          H x * (U x * (v • R i x) +
            (e i x • (v • (T x - P x)) +
              θ x • ((v • S i x) * star (L x) + M x * star (v • R i x))) * L x)) ∧
      ∀ Y : Q, ‖Y‖ = 1 →
        (M x * star Y) * star (L x * star Y) = T x ∧
        ∀ i, (S i x * star Y) * star (L x * star Y) +
          (M x * star Y) * star (R i x * star Y) = G i x := the_unnormalized_quaternion_seam_keeps_the_one_common_connection

end KnotHolonomy.ProofExecution20261113.OriginalTheUnnormalizedQuaternionSeamKeepsTheOneCommonConnection
