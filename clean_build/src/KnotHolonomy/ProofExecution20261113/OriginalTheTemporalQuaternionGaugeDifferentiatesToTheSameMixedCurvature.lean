import KnotHolonomy.ProofExecution20261113.OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference
open Filter Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTemporalQuaternionGaugeDifferentiatesToTheSameMixedCurvature

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ

private def diff (v : X) (f : X → Q) (x : X) : Q := fderiv ℝ f x v

-- Restrict the identity to a neighborhood before taking ambient derivatives.
private theorem constant_dir (v : X) (f : X → Q) (c : Q)
    (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (h : ∀ y ∈ U, f y = c) :
    diff v f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [hU.mem_nhds hx] with y hy using h y hy
  unfold diff
  rw [he.fderiv_eq]
  simp

private theorem product_dir (v : X) (f g : X → Q) (x : X)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    diff v (f * g) x = f x * diff v g x + diff v f x * g x := by
  unfold diff
  rw [fderiv_mul' hf hg]
  rfl

private theorem negative_dir (v : X) (f : X → Q) (x : X) :
    diff v (-f) x = -diff v f x := by
  unfold diff
  rw [fderiv_neg]
  rfl

private theorem unit_right (q : Q) (h : ‖q‖ = 1) :
    q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]
  simp

private theorem unit_left (q : Q) (h : ‖q‖ = 1) :
    star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]
  simp

private theorem inverse_algebra (q z a : Q) (hq : ‖q‖ = 1)
    (h : q * z + q * a * star q = 0) :
    z = -(a * star q) := by
  have hz := congrArg (fun b : Q => star q * b) h
  change star q * (q * z + q * a * star q) = star q * 0 at hz
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, unit_left q hq,
      one_mul, one_mul, mul_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem differentiated_star (w : X → Q) (x : X)
    (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => star (w y)) x := by
  let : StarModule ℝ Q :=
    ⟨fun c q => by simpa only [star_trivial] using Quaternion.star_smul c q⟩
  exact hw.star

private theorem inverse_derivative (v : X) (w : X → Q) (a : Q)
    (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (hw : DifferentiableAt ℝ w x)
    (hn : ∀ y ∈ U, ‖w y‖ = 1) (ht : diff v w x = w x * a) :
    diff v (fun y => star (w y)) x = -(a * star (w x)) := by
  let g := fun y => star (w y)
  have hu : ∀ y ∈ U, (w * g) y = 1 := fun y hy => unit_right (w y) (hn y hy)
  have hd := constant_dir v (w * g) 1 U hU x hx hu
  rw [product_dir v w g x hw (differentiated_star w x hw), ht] at hd
  exact inverse_algebra (w x) (diff v g x) a (hn x hx) hd

private theorem temporal_direction (v : X) (w : X → Q) (x : X) (a b : Q)
    (hb : b = 0) (hr : diff v w x + b * w x - w x * a = 0) :
    diff v w x = w x * a := by
  rw [hb, zero_mul, add_zero] at hr
  exact sub_eq_zero.mp hr

-- Both zero components must vanish on U, not only at x.
private theorem flat_mixed (u v : X) (b c : X → Q)
    (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (hb : ∀ y ∈ U, b y = 0) (hc : diff u c x = 0) :
    diff u c x - diff v b x + b x * c x - c x * b x = 0 := by
  rw [constant_dir v b 0 U hU x hx hb, hc, hb x hx]
  simp

private theorem reduce_curl (u v : X) (r s : X → Q)
    (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (a b c d : Q) (hb : b = 0) (hr : ∀ y ∈ U, r y = 0) :
    diff u s x - diff v r x + b * s x - d * r x + r x * c - s x * a =
      diff u s x - s x * a := by
  rw [constant_dir v r 0 U hU x hx hr, hb, hr x hx]
  simp

private theorem transport_algebra (r z a q f : Q)
    (h : z - r * a = -(q * f)) :
    -(r * -(a * star q) + z * star q) = q * f * star q := by
  rw [mul_neg, ← mul_assoc, add_comm, ← sub_eq_add_neg, ← sub_mul,
    h, neg_mul, neg_neg]

private theorem transport_derivative (v : X) (s w : X → Q) (x : X)
    (a f : Q) (hs : DifferentiableAt ℝ s x) (hw : DifferentiableAt ℝ w x)
    (hi : diff v (fun y => star (w y)) x = -(a * star (w x)))
    (hc : diff v s x - s x * a = -(w x * f)) :
    DifferentiableAt ℝ (fun y => -(s y * star (w y))) x ∧
    diff v (fun y => -(s y * star (w y))) x = w x * f * star (w x) := by
  refine ⟨(hs.mul (differentiated_star w x hw)).neg, ?_⟩
  change diff v (-(s * (fun y => star (w y)))) x = _
  rw [negative_dir, product_dir v s _ x hs (differentiated_star w x hw), hi]
  exact transport_algebra (s x) (diff v s x) a (w x) f hc

private theorem transport_norm (r q : Q) (hq : ‖q‖ = 1) :
    ‖-(r * star q)‖ = ‖r‖ := by
  rw [norm_neg, norm_mul, norm_star, hq, mul_one]

private theorem curvature_norm (z q f : Q) (hq : ‖q‖ = 1)
    (hz : z = q * f * star q) : ‖z‖ = ‖f‖ := by
  rw [hz, norm_mul, norm_mul, norm_star, hq, one_mul, mul_one]

private theorem read_derivative (ρ : Q →L[ℝ] Matrix2)
    (v : X) (s : X → Q) (x : X) (hs : DifferentiableAt ℝ s x) :
    ρ (diff v s x) = fderiv ℝ (fun y => ρ (s y)) x v := by
  have h : HasFDerivAt (fun y => ρ (s y)) (ρ.comp (fderiv ℝ s x)) x :=
    ρ.hasFDerivAt.comp x hs.hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem read_transport (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ p q, ρ (p * q) = ρ p * ρ q)
    (r q : Q) :
    ρ (-(r * star q)) = -(ρ r * ρ (star q)) := by
  rw [map_neg, hm]

private theorem read_curvature (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ p q, ρ (p * q) = ρ p * ρ q)
    (z q f : Q) (L G : Matrix2)
    (hz : z = q * f * star q) (hl : ρ z = L) (hg : ρ f = G) :
    L = ρ q * G * ρ (star q) := by
  rw [← hl, hz, hm, hm, hg]

private theorem read_square (ρ : Q →L[ℝ] Matrix2)
    (ht : ∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ)
    (q f : Q) (L : Matrix2) (hl : ρ q = L) (hn : ‖q‖ = ‖f‖) :
    (Matrix.trace (star L * L)).re = 2 * ‖f‖ ^ 2 := by
  rw [← hl, ht, real_inner_self_eq_norm_sq, hn]

theorem the_temporal_quaternion_gauge_differentiates_to_the_same_mixed_curvature :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ T : Matrix2, ψ T =
      (⟨(T 0 0).re, (T 0 0).im, (T 0 1).re, (T 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧ Function.Injective ρ ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, DifferentiableAt ℝ (A j) x) →
    (∀ x ∈ U, ∀ j, DifferentiableAt ℝ (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    ∀ x ∈ U,
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    let D := fun i j => d i (r j) x - d j (r i) x +
      B i x * r j x - B j x * r i x + r i x * A j x - r j x * A i x
    let δ := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
      fderiv ℝ (fun y => ρ (f y)) x (e i)
    let G := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
      δ i (C j) - δ j (C i) + ρ (C i x) * ρ (C j x) - ρ (C j x) * ρ (C i x)
    let H := fun i j => δ i (r j) - δ j (r i) +
      ρ (B i x) * ρ (r j x) - ρ (B j x) * ρ (r i x) +
      ρ (r i x) * ρ (A j x) - ρ (r j x) * ρ (A i x)
    ∀ j : Fin 4,
      F B 0 j = 0 ∧
      D 0 j = -(w x * F A 0 j) ∧
      d 0 (r j) x - r j x * A 0 x = -(w x * F A 0 j) ∧
      d 0 (fun y => star (w y)) x = -(A 0 x * star (w x)) ∧
      DifferentiableAt ℝ (a' j) x ∧
      d 0 (a' j) x = w x * F A 0 j * star (w x) ∧
      ‖a' j x‖ = ‖r j x‖ ∧ ‖d 0 (a' j) x‖ = ‖F A 0 j‖ ∧
      ρ (r j x) = δ j w + ρ (B j x) * ρ (w x) - ρ (w x) * ρ (A j x) ∧
      ρ (d 0 (r j) x) = δ 0 (r j) ∧
      G B 0 j = 0 ∧ ρ (F A 0 j) = G A 0 j ∧
      H 0 j = -(ρ (w x) * G A 0 j) ∧
      ρ (a' j x) = -(ρ (r j x) * ρ (star (w x))) ∧
      ρ (d 0 (a' j) x) = δ 0 (a' j) ∧
      δ 0 (a' j) = ρ (w x) * G A 0 j * ρ (star (w x)) ∧
      (Matrix.trace (star (ρ (a' j x)) * ρ (a' j x))).re = 2 * ‖r j x‖ ^ 2 ∧
      (Matrix.trace (star (δ 0 (a' j)) * δ 0 (a' j))).re = 2 * ‖F A 0 j‖ ^ 2 := by
  intro A B w
  obtain ⟨ρ, ψ, he, hψ, hl, hinj, hm, ht, _, _, hbase⟩ :=
    two_sided_quaternion_derivatives_read_the_actual_curvature_difference A B w
  refine ⟨ρ, ψ, he, hψ, hl, hinj, hm, ht, ?_⟩
  intro U hU hA hB hw e d r a' hn hb hc hr x hx F D δ G H j
  have hwx := (hw x hx).differentiableAt (by norm_num)
  have hunit := hn x hx
  obtain ⟨hcurl, hreg, hrow, hdrow, hGB, hGA, hH, _⟩ :=
    hbase x (hA x hx) (hB x hx) (hw x hx) 0 j
  have hFB : F B 0 j = 0 :=
    flat_mixed (e 0) (e j) (B 0) (B j) U hU x hx hb (hc x hx j)
  have hD : D 0 j = -(w x * F A 0 j) := by
    calc
      D 0 j = F B 0 j * w x - w x * F A 0 j := hcurl
      _ = _ := by rw [hFB, zero_mul, zero_sub]
  have hred : D 0 j = d 0 (r j) x - r j x * A 0 x :=
    reduce_curl (e 0) (e j) (r 0) (r j) U hU x hx
      (A 0 x) (B 0 x) (A j x) (B j x) (hb x hx) hr
  have heq : d 0 (r j) x - r j x * A 0 x = -(w x * F A 0 j) :=
    hred.symm.trans hD
  have htime : d 0 w x = w x * A 0 x :=
    temporal_direction (e 0) w x (A 0 x) (B 0 x) (hb x hx) (hr x hx)
  have hi : d 0 (fun y => star (w y)) x = -(A 0 x * star (w x)) :=
    inverse_derivative (e 0) w (A 0 x) U hU x hx hwx hn htime
  have hp : DifferentiableAt ℝ (a' j) x ∧
      d 0 (a' j) x = w x * F A 0 j * star (w x) :=
    transport_derivative (e 0) (r j) w x (A 0 x) (F A 0 j) hreg hwx hi heq
  have hnorm : ‖a' j x‖ = ‖r j x‖ :=
    transport_norm (r j x) (w x) hunit
  have hdnorm : ‖d 0 (a' j) x‖ = ‖F A 0 j‖ :=
    curvature_norm (d 0 (a' j) x) (w x) (F A 0 j) hunit hp.2
  have hzero : G B 0 j = 0 := by
    calc
      G B 0 j = ρ (F B 0 j) := hGB.symm
      _ = 0 := by rw [hFB, map_zero]
  have hmatrix : H 0 j = -(ρ (w x) * G A 0 j) := by
    have hg : ρ (F A 0 j) = G A 0 j := hGA
    calc
      H 0 j = ρ (D 0 j) := hH.symm
      _ = _ := by rw [hD, map_neg, hm, hg]
  have hread : ρ (d 0 (a' j) x) = δ 0 (a' j) :=
    read_derivative ρ (e 0) (a' j) x hp.1
  refine ⟨hFB, hD, heq, hi, hp.1, hp.2, hnorm, hdnorm, hrow, hdrow,
    hzero, hGA, hmatrix, ?_, hread, ?_, ?_, ?_⟩
  · exact read_transport ρ hm (r j x) (w x)
  · exact read_curvature ρ hm (d 0 (a' j) x) (w x) (F A 0 j)
      (δ 0 (a' j)) (G A 0 j) hp.2 hread hGA
  · exact read_square ρ ht (a' j x) (r j x) (ρ (a' j x)) rfl hnorm
  · exact read_square ρ ht (d 0 (a' j) x) (F A 0 j) (δ 0 (a' j)) hread hdnorm

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ T : Matrix2, ψ T =
      (⟨(T 0 0).re, (T 0 0).im, (T 0 1).re, (T 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧ Function.Injective ρ ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, DifferentiableAt ℝ (A j) x) →
    (∀ x ∈ U, ∀ j, DifferentiableAt ℝ (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    ∀ x ∈ U,
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    let D := fun i j => d i (r j) x - d j (r i) x +
      B i x * r j x - B j x * r i x + r i x * A j x - r j x * A i x
    let δ := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
      fderiv ℝ (fun y => ρ (f y)) x (e i)
    let G := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
      δ i (C j) - δ j (C i) + ρ (C i x) * ρ (C j x) - ρ (C j x) * ρ (C i x)
    let H := fun i j => δ i (r j) - δ j (r i) +
      ρ (B i x) * ρ (r j x) - ρ (B j x) * ρ (r i x) +
      ρ (r i x) * ρ (A j x) - ρ (r j x) * ρ (A i x)
    ∀ j : Fin 4,
      F B 0 j = 0 ∧
      D 0 j = -(w x * F A 0 j) ∧
      d 0 (r j) x - r j x * A 0 x = -(w x * F A 0 j) ∧
      d 0 (fun y => star (w y)) x = -(A 0 x * star (w x)) ∧
      DifferentiableAt ℝ (a' j) x ∧
      d 0 (a' j) x = w x * F A 0 j * star (w x) ∧
      ‖a' j x‖ = ‖r j x‖ ∧ ‖d 0 (a' j) x‖ = ‖F A 0 j‖ ∧
      ρ (r j x) = δ j w + ρ (B j x) * ρ (w x) - ρ (w x) * ρ (A j x) ∧
      ρ (d 0 (r j) x) = δ 0 (r j) ∧
      G B 0 j = 0 ∧ ρ (F A 0 j) = G A 0 j ∧
      H 0 j = -(ρ (w x) * G A 0 j) ∧
      ρ (a' j x) = -(ρ (r j x) * ρ (star (w x))) ∧
      ρ (d 0 (a' j) x) = δ 0 (a' j) ∧
      δ 0 (a' j) = ρ (w x) * G A 0 j * ρ (star (w x)) ∧
      (Matrix.trace (star (ρ (a' j x)) * ρ (a' j x))).re = 2 * ‖r j x‖ ^ 2 ∧
      (Matrix.trace (star (δ 0 (a' j)) * δ 0 (a' j))).re = 2 * ‖F A 0 j‖ ^ 2 := the_temporal_quaternion_gauge_differentiates_to_the_same_mixed_curvature

end KnotHolonomy.ProofExecution20261113.OriginalTheTemporalQuaternionGaugeDifferentiatesToTheSameMixedCurvature
