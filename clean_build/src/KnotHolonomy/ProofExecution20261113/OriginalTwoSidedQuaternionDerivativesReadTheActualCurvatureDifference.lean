import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NoncommRing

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
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ

private def axis (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)

private def dir (i : Fin 4) (f : X → Q) (x : X) : Q :=
  fderiv ℝ f x (axis i)

private def row (A B : Fin 4 → X → Q) (w : X → Q) (j : Fin 4) (x : X) : Q :=
  dir j w x + B j x * w x - w x * A j x

private def curv (C : Fin 4 → X → Q) (x : X) (i j : Fin 4) : Q :=
  dir i (C j) x - dir j (C i) x + C i x * C j x - C j x * C i x

private def curl (A B : Fin 4 → X → Q) (r : Fin 4 → X → Q)
    (x : X) (i j : Fin 4) : Q :=
  dir i (r j) x - dir j (r i) x +
    B i x * r j x - B j x * r i x + r i x * A j x - r j x * A i x

private theorem second_regular (w : X → Q) (x : X) (hw : ContDiffAt ℝ 2 w x) :
    DifferentiableAt ℝ (fderiv ℝ w) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ w) x := hw.fderiv_right (by norm_num)
  exact h.differentiableAt (by norm_num)

private theorem axis_regular (w : X → Q) (x : X) (hw : ContDiffAt ℝ 2 w x)
    (j : Fin 4) : DifferentiableAt ℝ (dir j w) x := by
  exact (second_regular w x hw).clm_apply (differentiableAt_const (axis j))

private theorem second_value (w : X → Q) (x : X) (hw : ContDiffAt ℝ 2 w x)
    (i j : Fin 4) :
    dir i (dir j w) x = fderiv ℝ (fderiv ℝ w) x (axis i) (axis j) := by
  unfold dir
  rw [fderiv_clm_apply (second_regular w x hw) (differentiableAt_const (axis j))]
  simp

private theorem mixed (w : X → Q) (x : X) (hw : ContDiffAt ℝ 2 w x)
    (i j : Fin 4) : dir i (dir j w) x = dir j (dir i w) x := by
  rw [second_value w x hw i j, second_value w x hw j i]
  exact hw.isSymmSndFDerivAt (by simp) (axis i) (axis j)

private theorem product_value (f g : X → Q) (x : X) (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (f * g) x = f x * dir i g x + dir i f x * g x := by
  unfold dir
  rw [fderiv_mul' hf hg]
  rfl

private theorem row_regular (A B : Fin 4 → X → Q) (w : X → Q) (x : X)
    (hA : ∀ j, DifferentiableAt ℝ (A j) x)
    (hB : ∀ j, DifferentiableAt ℝ (B j) x)
    (hw : ContDiffAt ℝ 2 w x) (j : Fin 4) :
    DifferentiableAt ℝ (row A B w j) x := by
  have h := hw.differentiableAt (by norm_num)
  exact ((axis_regular w x hw j).add ((hB j).mul h)).sub (h.mul (hA j))

private theorem sum_difference (f g k : X → Q) (x : X) (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k x) :
    dir i (f + g - k) x = dir i f x + dir i g x - dir i k x := by
  unfold dir
  rw [fderiv_sub (hf.add hg) hk, fderiv_add hf hg]
  rfl

private theorem row_derivative (A B : Fin 4 → X → Q) (w : X → Q) (x : X)
    (hA : ∀ j, DifferentiableAt ℝ (A j) x)
    (hB : ∀ j, DifferentiableAt ℝ (B j) x)
    (hw : ContDiffAt ℝ 2 w x) (i j : Fin 4) :
    dir i (row A B w j) x =
      dir i (dir j w) x + (B j x * dir i w x + dir i (B j) x * w x) -
        (w x * dir i (A j) x + dir i w x * A j x) := by
  have h := hw.differentiableAt (by norm_num)
  change dir i (dir j w + B j * w - w * A j) x = _
  rw [sum_difference _ _ _ x i (axis_regular w x hw j)
        ((hB j).mul h) (h.mul (hA j)),
      product_value _ _ x i (hB j) h, product_value _ _ x i h (hA j)]

-- Isolate the ordered factors before substituting any derivative expressions.
private theorem ordered_cancellation (a b c d q u v z da db dc dd : Q) :
    (z + (d * u + dd * q) - (q * dc + u * c)) -
      (z + (b * v + db * q) - (q * da + v * a)) +
      b * (v + d * q - q * c) - d * (u + b * q - q * a) +
      (u + b * q - q * a) * c - (v + d * q - q * c) * a =
      (dd - db + b * d - d * b) * q - q * (dc - da + a * c - c * a) := by
  noncomm_ring

private theorem curvature_difference (A B : Fin 4 → X → Q) (w : X → Q) (x : X)
    (hA : ∀ j, DifferentiableAt ℝ (A j) x)
    (hB : ∀ j, DifferentiableAt ℝ (B j) x)
    (hw : ContDiffAt ℝ 2 w x) (i j : Fin 4) :
    curl A B (row A B w) x i j = curv B x i j * w x - w x * curv A x i j := by
  unfold curl
  rw [row_derivative A B w x hA hB hw i j, row_derivative A B w x hA hB hw j i,
      mixed w x hw i j]
  exact ordered_cancellation (A i x) (B i x) (A j x) (B j x) (w x)
    (dir i w x) (dir j w x) (dir j (dir i w) x)
    (dir j (A i) x) (dir j (B i) x) (dir i (A j) x) (dir i (B j) x)

private def entryD (ρ : Q →L[ℝ] Matrix2) (x : X) (i : Fin 4) (f : X → Q) : Matrix2 :=
  fderiv ℝ (fun y => ρ (f y)) x (axis i)

private theorem read_dir (ρ : Q →L[ℝ] Matrix2) (x : X) (i : Fin 4) (f : X → Q)
    (hf : DifferentiableAt ℝ f x) :
    ρ (dir i f x) = entryD ρ x i f := by
  have h : HasFDerivAt (fun y => ρ (f y)) (ρ.comp (fderiv ℝ f x)) x :=
    ρ.hasFDerivAt.comp x hf.hasFDerivAt
  unfold entryD
  rw [h.fderiv]
  rfl

private theorem read_row (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (A B : Fin 4 → X → Q) (w : X → Q) (x : X)
    (hw : DifferentiableAt ℝ w x) (j : Fin 4) :
    ρ (row A B w j x) = entryD ρ x j w + ρ (B j x) * ρ (w x) -
      ρ (w x) * ρ (A j x) := by
  unfold row
  rw [map_sub, map_add, hm, hm, read_dir ρ x j w hw]

private theorem read_curv (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (C : Fin 4 → X → Q) (x : X)
    (hC : ∀ j, DifferentiableAt ℝ (C j) x) (i j : Fin 4) :
    ρ (curv C x i j) = entryD ρ x i (C j) - entryD ρ x j (C i) +
      ρ (C i x) * ρ (C j x) - ρ (C j x) * ρ (C i x) := by
  unfold curv
  rw [map_sub, map_add, map_sub, hm, hm, read_dir ρ x i _ (hC j),
      read_dir ρ x j _ (hC i)]

private theorem read_curl (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (A B r : Fin 4 → X → Q) (x : X)
    (hr : ∀ j, DifferentiableAt ℝ (r j) x) (i j : Fin 4) :
    ρ (curl A B r x i j) = entryD ρ x i (r j) - entryD ρ x j (r i) +
      ρ (B i x) * ρ (r j x) - ρ (B j x) * ρ (r i x) +
      ρ (r i x) * ρ (A j x) - ρ (r j x) * ρ (A i x) := by
  unfold curl
  simp only [map_sub, map_add, hm, read_dir ρ x i _ (hr j), read_dir ρ x j _ (hr i)]

private theorem recover_su2 (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (he : ∀ q : Q,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0))
    (hψ : ∀ T : Matrix2, ψ T =
      (⟨(T 0 0).re, (T 0 0).im, (T 0 1).re, (T 0 1).im⟩ : Q))
    (a : Matrix2) (ha : a ∈ su2) : ρ (ψ a) = a := by
  obtain ⟨ρ', ψ', he', hψ', _, _, _, _, _, _, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      a 0 ha ⟨by simp, by simp⟩
  have same (q : Q) : ρ' q = ρ q := by
    obtain ⟨h00, h01, h10, h11⟩ := he q
    obtain ⟨g00, g01, g10, g11⟩ := he' q
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact g00.trans h00.symm
    · exact g01.trans h01.symm
    · exact g10.trans ((congrArg (fun z : ℂ => -star z) (g01.trans h01.symm)).trans h10.symm)
    · exact g11.trans ((congrArg (fun z : ℂ => star z) (g00.trans h00.symm)).trans h11.symm)
  have hone : ρ 1 = 1 := by
    obtain ⟨h00, h01, h10, h11⟩ := he 1
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [h10, h11, h00, h01]
  have sameψ : ψ' a = ψ a := (hψ' a).trans (hψ a).symm
  have hv : ρ' (0 + ψ' a * 1 - 1 * ψ' 0) = ρ' 0 + a * ρ' 1 - ρ' 1 * 0 :=
    hD.1 1 0
  simpa only [same, sameψ, map_zero, hone, zero_add, mul_one, one_mul,
    mul_zero, sub_zero] using hv

private def matDir (i : Fin 4) (f : X → Matrix2) (x : X) : Matrix2 :=
  fderiv ℝ f x (axis i)

-- A continuous linear retraction also detects failure of differentiability.
-- This gives an equality of fields before taking the derivative of the row.
private theorem read_all (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (hl : ∀ q, ψ (ρ q) = q) (i : Fin 4) (f : X → Q) (x : X) :
    ρ (dir i f x) = matDir i (ρ ∘ f) x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact read_dir ρ x i f hf
  have hn : ¬ DifferentiableAt ℝ (ρ ∘ f) x := by
    intro hp
    have eqn : ψ ∘ (ρ ∘ f) = f := funext fun y => hl (f y)
    have hd : DifferentiableAt ℝ (ψ ∘ (ρ ∘ f)) x :=
      (ψ.hasFDerivAt.comp x hp.hasFDerivAt).differentiableAt
    exact hf (eqn ▸ hd)
  unfold dir matDir
  rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hn]
  simp

private theorem original_field (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (hs : ∀ a : Matrix2, a ∈ su2 → ρ (ψ a) = a)
    (C : Fin 4 → X → Q) (C₀ : Fin 4 → X → Matrix2)
    (hC₀ : ∀ i y, C₀ i y ∈ su2) (hC : ∀ i, C i = ψ ∘ C₀ i) (i : Fin 4) :
    ρ ∘ C i = C₀ i := by
  rw [hC i]
  exact funext fun y => hs _ (hC₀ i y)

private theorem decoded_regular (ψ : Matrix2 →L[ℝ] Q)
    (C : Fin 4 → X → Q) (C₀ : Fin 4 → X → Matrix2)
    (hC : ∀ i, C i = ψ ∘ C₀ i) (x : X)
    (hd : ∀ i, DifferentiableAt ℝ (C₀ i) x) (i : Fin 4) :
    DifferentiableAt ℝ (C i) x := by
  rw [hC i]
  exact (ψ.hasFDerivAt.comp x (hd i).hasFDerivAt).differentiableAt

private theorem original_curvature (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (hl : ∀ q, ψ (ρ q) = q) (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (C : Fin 4 → X → Q) (C₀ : Fin 4 → X → Matrix2) (hc : ∀ i, ρ ∘ C i = C₀ i)
    (x : X) (i j : Fin 4) :
    ρ (curv C x i j) = matDir i (C₀ j) x - matDir j (C₀ i) x +
      C₀ i x * C₀ j x - C₀ j x * C₀ i x := by
  have hv (k : Fin 4) : ρ (C k x) = C₀ k x := congrFun (hc k) x
  unfold curv
  rw [map_sub, map_add, map_sub, hm, hm, read_all ρ ψ hl, read_all ρ ψ hl,
    hc i, hc j, hv i, hv j]

theorem two_sided_quaternion_derivatives_read_the_actual_curvature_difference :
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
    (∀ a : Matrix2, a ∈ su2 → ρ (ψ a) = a) ∧
    (∀ A₀ B₀ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix2,
     (∀ i y, A₀ i y ∈ su2) → (∀ i y, B₀ i y ∈ su2) →
     (∀ i, A i = ψ ∘ A₀ i) → (∀ i, B i = ψ ∘ B₀ i) →
     let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
     let m := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Matrix2)
       (x : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f x (e i)
     let W := ρ ∘ w
     let r₀ := fun j y => m j W y + B₀ j y * W y - W y * A₀ j y
     let G₀ := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix2)
       (x : EuclideanSpace ℝ (Fin 4)) i j =>
       m i (C j) x - m j (C i) x + C i x * C j x - C j x * C i x
     let H₀ := fun (x : EuclideanSpace ℝ (Fin 4)) i j =>
       m i (r₀ j) x - m j (r₀ i) x + B₀ i x * r₀ j x - B₀ j x * r₀ i x +
         r₀ i x * A₀ j x - r₀ j x * A₀ i x
     ∀ x : EuclideanSpace ℝ (Fin 4),
     (∀ i, DifferentiableAt ℝ (A₀ i) x) →
     (∀ i, DifferentiableAt ℝ (B₀ i) x) → ContDiffAt ℝ 2 w x →
     let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
       (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
     let r := fun j y => d j w y + B j y * w y - w y * A j y
     let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
       d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
     let D := fun i j => d i (r j) x - d j (r i) x +
       B i x * r j x - B j x * r i x + r i x * A j x - r j x * A i x
     ∀ i j : Fin 4,
       H₀ x i j = G₀ B₀ x i j * W x - W x * G₀ A₀ x i j ∧
       ρ (D i j) = H₀ x i j ∧
       ρ (F B i j) = G₀ B₀ x i j ∧ ρ (F A i j) = G₀ A₀ x i j ∧
       ρ (B j x) = B₀ j x ∧ ρ (A j x) = A₀ j x ∧
       ρ (d i (B j) x) = m i (B₀ j) x ∧ ρ (d i (A j) x) = m i (A₀ j) x ∧
       (ρ ∘ r j) = r₀ j ∧ ρ (d i (r j) x) = m i (r₀ j) x) ∧
    ∀ x : EuclideanSpace ℝ (Fin 4),
    (∀ j, DifferentiableAt ℝ (A j) x) →
    (∀ j, DifferentiableAt ℝ (B j) x) →
    ContDiffAt ℝ 2 w x →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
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
    ∀ i j : Fin 4,
      D i j = F B i j * w x - w x * F A i j ∧
      DifferentiableAt ℝ (r j) x ∧
      ρ (r j x) = δ j w + ρ (B j x) * ρ (w x) - ρ (w x) * ρ (A j x) ∧
      ρ (d i (r j) x) = δ i (r j) ∧
      ρ (F B i j) = G B i j ∧ ρ (F A i j) = G A i j ∧
      ρ (D i j) = H i j ∧
      H i j = G B i j * ρ (w x) - ρ (w x) * G A i j := by
  intro A B w
  have hz : (0 : Matrix2) ∈ su2 := ⟨by simp, by simp⟩
  obtain ⟨ρ, ψ, he, hψ, hl, hm, _, _, ht, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 hz hz
  have hleft : Function.LeftInverse ψ ρ := hl
  have hs := recover_su2 ρ ψ he hψ
  refine ⟨ρ, ψ, he, hψ, hl, hleft.injective, hm, ht, hs, ?_, ?_⟩
  · intro A₀ B₀ ha hb hA hB e m W r₀ G₀ H₀ x hdA hdB hw d r F D i j
    have ea := original_field ρ ψ hs A A₀ ha hA
    have eb := original_field ρ ψ hs B B₀ hb hB
    have va (k : Fin 4) (y : X) : ρ (A k y) = A₀ k y := congrFun (ea k) y
    have vb (k : Fin 4) (y : X) : ρ (B k y) = B₀ k y := congrFun (eb k) y
    have er (k : Fin 4) : ρ ∘ r k = r₀ k := by
      funext y
      change ρ (dir k w y + B k y * w y - w y * A k y) =
        matDir k (ρ ∘ w) y + B₀ k y * ρ (w y) - ρ (w y) * A₀ k y
      rw [map_sub, map_add, hm, hm, va, vb, read_all ρ ψ hl]
    have vr (k : Fin 4) : ρ (r k x) = r₀ k x := congrFun (er k) x
    have da (l k : Fin 4) : ρ (d l (A k) x) = m l (A₀ k) x :=
      (read_all ρ ψ hl l (A k) x).trans (congrArg (fun f => m l f x) (ea k))
    have db (l k : Fin 4) : ρ (d l (B k) x) = m l (B₀ k) x :=
      (read_all ρ ψ hl l (B k) x).trans (congrArg (fun f => m l f x) (eb k))
    have dr (l k : Fin 4) : ρ (d l (r k) x) = m l (r₀ k) x :=
      (read_all ρ ψ hl l (r k) x).trans (congrArg (fun f => m l f x) (er k))
    have fa : ρ (F A i j) = G₀ A₀ x i j := original_curvature ρ ψ hl hm A A₀ ea x i j
    have fb : ρ (F B i j) = G₀ B₀ x i j := original_curvature ρ ψ hl hm B B₀ eb x i j
    have hd : ρ (D i j) = H₀ x i j := by
      simp only [D, H₀, map_sub, map_add, hm, dr, vr, va, vb]
    have hq : D i j = F B i j * w x - w x * F A i j :=
      curvature_difference A B w x (decoded_regular ψ A A₀ hA x hdA)
        (decoded_regular ψ B B₀ hB x hdB) hw i j
    refine ⟨?_, hd, fb, fa, vb j x, va j x, db i j, da i j, er j, dr i j⟩
    change H₀ x i j = G₀ B₀ x i j * ρ (w x) - ρ (w x) * G₀ A₀ x i j
    rw [← hd, hq, map_sub, hm, hm, fb, fa]
  intro x hA hB hw e d r F D δ G H i j
  have hr : ∀ k, DifferentiableAt ℝ (r k) x := row_regular A B w x hA hB hw
  have hq : D i j = F B i j * w x - w x * F A i j :=
    curvature_difference A B w x hA hB hw i j
  have hFB : ρ (F B i j) = G B i j := read_curv ρ hm B x hB i j
  have hFA : ρ (F A i j) = G A i j := read_curv ρ hm A x hA i j
  have hD : ρ (D i j) = H i j := read_curl ρ hm A B r x hr i j
  refine ⟨hq, hr j, read_row ρ hm A B w x (hw.differentiableAt (by norm_num)) j,
    read_dir ρ x i _ (hr j), hFB, hFA, hD, ?_⟩
  rw [← hD, hq, map_sub, hm, hm, hFB, hFA]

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
    (∀ a : Matrix2, a ∈ su2 → ρ (ψ a) = a) ∧
    (∀ A₀ B₀ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix2,
     (∀ i y, A₀ i y ∈ su2) → (∀ i y, B₀ i y ∈ su2) →
     (∀ i, A i = ψ ∘ A₀ i) → (∀ i, B i = ψ ∘ B₀ i) →
     let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
     let m := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Matrix2)
       (x : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f x (e i)
     let W := ρ ∘ w
     let r₀ := fun j y => m j W y + B₀ j y * W y - W y * A₀ j y
     let G₀ := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix2)
       (x : EuclideanSpace ℝ (Fin 4)) i j =>
       m i (C j) x - m j (C i) x + C i x * C j x - C j x * C i x
     let H₀ := fun (x : EuclideanSpace ℝ (Fin 4)) i j =>
       m i (r₀ j) x - m j (r₀ i) x + B₀ i x * r₀ j x - B₀ j x * r₀ i x +
         r₀ i x * A₀ j x - r₀ j x * A₀ i x
     ∀ x : EuclideanSpace ℝ (Fin 4),
     (∀ i, DifferentiableAt ℝ (A₀ i) x) →
     (∀ i, DifferentiableAt ℝ (B₀ i) x) → ContDiffAt ℝ 2 w x →
     let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
       (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
     let r := fun j y => d j w y + B j y * w y - w y * A j y
     let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) i j =>
       d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
     let D := fun i j => d i (r j) x - d j (r i) x +
       B i x * r j x - B j x * r i x + r i x * A j x - r j x * A i x
     ∀ i j : Fin 4,
       H₀ x i j = G₀ B₀ x i j * W x - W x * G₀ A₀ x i j ∧
       ρ (D i j) = H₀ x i j ∧
       ρ (F B i j) = G₀ B₀ x i j ∧ ρ (F A i j) = G₀ A₀ x i j ∧
       ρ (B j x) = B₀ j x ∧ ρ (A j x) = A₀ j x ∧
       ρ (d i (B j) x) = m i (B₀ j) x ∧ ρ (d i (A j) x) = m i (A₀ j) x ∧
       (ρ ∘ r j) = r₀ j ∧ ρ (d i (r j) x) = m i (r₀ j) x) ∧
    ∀ x : EuclideanSpace ℝ (Fin 4),
    (∀ j, DifferentiableAt ℝ (A j) x) →
    (∀ j, DifferentiableAt ℝ (B j) x) →
    ContDiffAt ℝ 2 w x →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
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
    ∀ i j : Fin 4,
      D i j = F B i j * w x - w x * F A i j ∧
      DifferentiableAt ℝ (r j) x ∧
      ρ (r j x) = δ j w + ρ (B j x) * ρ (w x) - ρ (w x) * ρ (A j x) ∧
      ρ (d i (r j) x) = δ i (r j) ∧
      ρ (F B i j) = G B i j ∧ ρ (F A i j) = G A i j ∧
      ρ (D i j) = H i j ∧
      H i j = G B i j * ρ (w x) - ρ (w x) * G A i j := two_sided_quaternion_derivatives_read_the_actual_curvature_difference

end KnotHolonomy.ProofExecution20261113.OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference
