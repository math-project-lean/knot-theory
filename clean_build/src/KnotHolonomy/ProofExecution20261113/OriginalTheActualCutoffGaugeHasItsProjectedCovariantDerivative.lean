import KnotHolonomy.ProofExecution20261113.OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCutoffGaugeHasItsProjectedCovariantDerivative

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

private theorem along_direction {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E4 → G) (x v : E4)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  let γ := fun t : ℝ => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have he : x = γ 0 := by simp [γ]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ he

private theorem normalized_differentiable (w : E4 → Q) (x : E4)
    (hw : DifferentiableAt ℝ w x) (hx : w x ≠ 0) :
    DifferentiableAt ℝ (fun y => ‖w y‖⁻¹ • w y) x := by
  have hr : DifferentiableAt ℝ (fun y => ‖w y‖) x := hw.norm ℝ hx
  have hi : DifferentiableAt ℝ (fun y => ‖w y‖⁻¹) x :=
    hr.inv (norm_ne_zero_iff.mpr hx)
  exact hi.smul hw

private theorem normalized_fderiv (w : E4 → Q) (x : E4)
    (hw : DifferentiableAt ℝ w x) (hx : w x ≠ 0)
    (T : Q → Q)
    (hd : ∀ (f : ℝ → Q) (t : ℝ) (h : Q),
      f t = w x → HasDerivAt f h t →
      HasDerivAt (fun s => ‖f s‖⁻¹ • f s) (T h) t) :
    let P := fun y => ‖w y‖⁻¹ • w y
    DifferentiableAt ℝ P x ∧
      ∀ v : E4, fderiv ℝ P x v = T (fderiv ℝ w x v) := by
  intro P
  have hP : DifferentiableAt ℝ P x := normalized_differentiable w x hw hx
  refine ⟨hP, ?_⟩
  intro v
  let f := fun t : ℝ => w (x + t • v)
  have hf : HasDerivAt f (fderiv ℝ w x v) 0 := along_direction w x v hw
  have h0 : f 0 = w x := by simp [f]
  have hdir : HasDerivAt (fun t : ℝ => P (x + t • v))
      (T (fderiv ℝ w x v)) 0 :=
    hd f 0 _ h0 hf
  exact (along_direction P x v hP).unique hdir


private theorem cutoffDerivative (W : E4 → Q) (q : E4 → ℝ) (x : E4)
    (hW : DifferentiableAt ℝ W x) (hq : DifferentiableAt ℝ q x) :
    let V := fun z => (1 - q z) • W z + q z • (1 : Q)
    DifferentiableAt ℝ V x ∧
    ∀ v : E4, fderiv ℝ V x v =
      (1 - q x) • fderiv ℝ W x v + fderiv ℝ q x v • (1 - W x) := by
  intro V
  have h₁ : DifferentiableAt ℝ (fun _ : E4 => (1 : ℝ)) x := differentiableAt_const _
  have h₂ : DifferentiableAt ℝ (fun _ : E4 => (1 : Q)) x := differentiableAt_const _
  have hV : DifferentiableAt ℝ V x :=
    ((h₁.sub hq).smul hW).add (hq.smul h₂)
  refine ⟨hV, ?_⟩
  intro v
  have hs := along_direction q x v hq
  have hw := along_direction W x v hW
  have hd := (((hs.const_sub (1 : ℝ)).smul hw).add (hs.smul_const (1 : Q)))
  have he := (along_direction V x v hV).unique hd
  rw [he]
  simp only [zero_smul, add_zero, neg_smul, smul_sub]
  abel

private theorem cutoffRow (a b w h r u : Q) (s t : ℝ)
    (hr : h + b * w - w * a = r) (hu : s • u = s • (a - b)) :
    let v := (1 - s) • w + s • (1 : Q)
    ((1 - s) • h + t • (1 - w)) + b * v - v * a =
      (1 - s) • r - s • u + t • (1 - w) := by
  intro v
  rw [← hr, hu]
  simp only [v, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, smul_sub, smul_add]
  abel

private theorem projectRow (a b v h r : Q) (ha : a.re = 0) (hb : b.re = 0)
    (hr : h + b * v - v * a = r) :
    let p := ‖v‖⁻¹ • v
    ‖v‖⁻¹ • (h - ⟪p, h⟫_ℝ • p) + b * p - p * a =
      ‖v‖⁻¹ • (r - ⟪p, r⟫_ℝ • p) := by
  intro p
  have hmetric : ⟪v, h + b * v - v * a⟫_ℝ = ⟪v, h⟫_ℝ := by
    rw [inner_sub_right, inner_add_right]
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, ha, hb]
    ring
  have he : ⟪p, r⟫_ℝ = ⟪p, h⟫_ℝ := by
    rw [← hr, show p = ‖v‖⁻¹ • v from rfl, real_inner_smul_left,
      real_inner_smul_left, hmetric]
  rw [he, ← hr]
  simp only [p, smul_sub, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  abel

theorem the_actual_cutoff_gauge_has_its_projected_covariant_derivative :
∀ (x : (EuclideanSpace ℝ (Fin 4))) (W : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (q : (EuclideanSpace ℝ (Fin 4)) → ℝ),
  DifferentiableAt ℝ W x → DifferentiableAt ℝ q x →
  ∀ A B X R : Fin 4 → (Quaternion ℝ),
  (∀ i, (A i).re = 0 ∧ (B i).re = 0) →
  (∀ i, q x • X i = q x • (A i - B i)) →
  let d := fun (i : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  (∀ i, d i W + B i * W x - W x * A i = R i) →
  let V := fun z => (1 - q z) • W z + q z • (1 : (Quaternion ℝ))
  5 / 32 ≤ ‖V x‖ ^ 2 →
  let P := fun z => ‖V z‖⁻¹ • V z
  let row := fun i => (1 - q x) • R i - q x • X i +
    fderiv ℝ q x (EuclideanSpace.single i (1 : ℝ)) • (1 - W x)
  DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧
  ∀ i, d i V + B i * V x - V x * A i = row i ∧
    let b := d i P + B i * P x - P x * A i
    b = ‖V x‖⁻¹ • (row i - ⟪P x, row i⟫_ℝ • P x) ∧
    ⟪P x, b⟫_ℝ = 0 ∧
    -(b * star (P x)) = -((‖V x‖⁻¹ • (row i - ⟪P x, row i⟫_ℝ • P x)) * star (P x)) := by
  intro x W q hW hq A B X R hAB hX d hR V hlow P row
  obtain ⟨hV, hdV⟩ := cutoffDerivative W q x hW hq
  have hv : V x ≠ 0 := by
    intro he
    rw [he, norm_zero] at hlow
    norm_num at hlow
  have hzero : (0 : Matrix2) ∈ su2 := by
    rw [KnotHolonomy.Analysis.SU2AngularConnection.mem_su2]
    simp
  obtain ⟨_, _, _, _, _, hnormal⟩ :=
    quaternion_normalization_keeps_the_covariant_derivative_small 0 0 hzero hzero
  obtain ⟨hp, _, _, _, _, _, hd, _⟩ := hnormal (V x) hv
  have hunit : ‖P x‖ = 1 := hp
  obtain ⟨hP, hdP⟩ := normalized_fderiv V x hV hv
    (fun h => ‖V x‖⁻¹ • (h - ⟪P x, h⟫_ℝ • P x))
    (fun f t h he hf => (hd f t h he hf).2)
  refine ⟨hP, hunit, ?_⟩
  intro i
  let e := EuclideanSpace.single i (1 : ℝ)
  have hr : d i V + B i * V x - V x * A i = row i := by
    have he : d i V = (1 - q x) • d i W + fderiv ℝ q x e • (1 - W x) := hdV e
    rw [he]
    exact cutoffRow (A i) (B i) (W x) (d i W) (R i) (X i) (q x)
      (fderiv ℝ q x e) (hR i) (hX i)
  refine ⟨hr, ?_⟩
  intro b
  have he : b = ‖V x‖⁻¹ • (row i - ⟪P x, row i⟫_ℝ • P x) := by
    have hdp : d i P = ‖V x‖⁻¹ • (d i V - ⟪P x, d i V⟫_ℝ • P x) := hdP e
    unfold b
    rw [hdp]
    exact projectRow (A i) (B i) (V x) (d i V) (row i) (hAB i).1 (hAB i).2 hr
  refine ⟨he, ?_, ?_⟩
  · rw [he, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, sub_self, mul_zero]
  · rw [he]

private theorem checkedExpected :
  ∀ (x : (EuclideanSpace ℝ (Fin 4))) (W : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (q : (EuclideanSpace ℝ (Fin 4)) → ℝ),
  DifferentiableAt ℝ W x → DifferentiableAt ℝ q x →
  ∀ A B X R : Fin 4 → (Quaternion ℝ),
  (∀ i, (A i).re = 0 ∧ (B i).re = 0) →
  (∀ i, q x • X i = q x • (A i - B i)) →
  let d := fun (i : Fin 4) (f : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  (∀ i, d i W + B i * W x - W x * A i = R i) →
  let V := fun z => (1 - q z) • W z + q z • (1 : (Quaternion ℝ))
  5 / 32 ≤ ‖V x‖ ^ 2 →
  let P := fun z => ‖V z‖⁻¹ • V z
  let row := fun i => (1 - q x) • R i - q x • X i +
    fderiv ℝ q x (EuclideanSpace.single i (1 : ℝ)) • (1 - W x)
  DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧
  ∀ i, d i V + B i * V x - V x * A i = row i ∧
    let b := d i P + B i * P x - P x * A i
    b = ‖V x‖⁻¹ • (row i - ⟪P x, row i⟫_ℝ • P x) ∧
    ⟪P x, b⟫_ℝ = 0 ∧
    -(b * star (P x)) = -((‖V x‖⁻¹ • (row i - ⟪P x, row i⟫_ℝ • P x)) * star (P x)) := the_actual_cutoff_gauge_has_its_projected_covariant_derivative

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCutoffGaugeHasItsProjectedCovariantDerivative
