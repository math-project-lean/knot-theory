import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxHeartbeats 155000000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame

private theorem product_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {X Y : Matrix2} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖X * Y‖ ≤ k * x * y := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  have hx0 : 0 ≤ x := (norm_nonneg X).trans hx
  have hop : ‖matrixLeftMultiplication X‖ ≤ k * x :=
    (matrixLeftMultiplication.le_opNorm X).trans
      (mul_le_mul hk hx (norm_nonneg _) hk0)
  calc
    ‖X * Y‖ = ‖matrixLeftMultiplication X Y‖ := by
      rw [matrixLeftMultiplication_apply]
    _ ≤ ‖matrixLeftMultiplication X‖ * ‖Y‖ :=
      (matrixLeftMultiplication X).le_opNorm Y
    _ ≤ k * x * y :=
      mul_le_mul hop hy (norm_nonneg _) (mul_nonneg hk0 hx0)

/-- Differentiate the equality of frames on the whole ambient space.
Only the final substitutions of the two gauge equations are pointwise. -/
private theorem relative_derivative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : E → SU2) (R A B : E → Matrix2) (x : E)
    (u v G : E → Matrix2)
    (hu : ∀ y, u y = (U y : Matrix2))
    (hv : ∀ y, v y = (V y : Matrix2))
    (hG : ∀ y, G y = v y * star (u y))
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x)
    (eqs : ∀ w, fderiv ℝ u x w = u x * R w - A w * u x ∧
      fderiv ℝ v x w = v x * R w - B w * v x) :
    G x ∈ SU2 ∧ ‖G x‖ ≤ 1 ∧ HasFDerivAt G (fderiv ℝ G x) x ∧
    ∀ w, fderiv ℝ G x w = G x * A w - B w * G x := by
  have mem : G x ∈ SU2 := by
    rw [hG, hv, hu]
    exact (V x * star (U x)).property
  have cancel : ∀ y, G y * u y = v y := by
    intro y
    have h : star (u y) * u y = 1 := by
      rw [hu]
      exact (U y).property.1.1
    rw [hG, mul_assoc, h, mul_one]
  let S := (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap
  have ds : DifferentiableAt ℝ (fun y => star (u y)) x :=
    (S.hasFDerivAt.comp x du.hasFDerivAt).differentiableAt
  have dg : DifferentiableAt ℝ G x := by
    have eg : G = fun y => v y * star (u y) := funext hG
    rw [eg]
    exact ((matrixLeftMultiplication.hasFDerivAt.comp x dv.hasFDerivAt).clm_apply
      ds.hasFDerivAt).differentiableAt
  refine ⟨mem, actual_su2_norm_le_one ⟨G x, mem⟩, dg.hasFDerivAt, ?_⟩
  intro w
  have prod := (matrixLeftMultiplication.hasFDerivAt.comp x dg.hasFDerivAt).clm_apply
    du.hasFDerivAt
  have hprod : G x * fderiv ℝ u x w + fderiv ℝ G x w * u x = fderiv ℝ v x w := by
    have e : (fun y => G y * u y) = v := funext cancel
    have f := prod.fderiv
    change fderiv ℝ (fun y => G y * u y) x = _ at f
    rw [e] at f
    exact DFunLike.congr_fun f.symm w
  rw [(eqs w).1, (eqs w).2, mul_sub, ← mul_assoc, cancel] at hprod
  have hmul : fderiv ℝ G x w * u x = (G x * A w - B w * G x) * u x := by
    rw [sub_mul, mul_assoc, mul_assoc (B w), cancel]
    calc
      _ = (v x * R w - B w * v x) - (v x * R w - G x * (A w * u x)) := by
        rw [← hprod, add_sub_cancel_left]
      _ = _ := by abel
  have hright : u x * star (u x) = 1 := by
    rw [hu]
    exact (U x).property.1.2
  have he := congrArg (fun z : Matrix2 => z * star (u x)) hmul
  simpa only [mul_assoc, hright, mul_one] using he

/-- Turn the directional equation into an operator estimate without
requiring linearity of the separate coefficient fields. -/
private theorem pointwise_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k L : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k) (hL : 0 ≤ L)
    (D : E →L[ℝ] Matrix2) (X : Matrix2) (A B : E → Matrix2)
    (hx : ‖X‖ ≤ 1)
    (eqn : ∀ w, D w = X * A w - B w * X)
    (coeff : ∀ w, ‖A w‖ ≤ L * ‖w‖ ∧ ‖B w‖ ≤ L * ‖w‖) :
    ‖D‖ ≤ 2 * k * L := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  apply D.opNorm_le_bound (by positivity)
  intro w
  rw [eqn]
  calc
    _ ≤ ‖X * A w‖ + ‖B w * X‖ := norm_sub_le _ _
    _ ≤ k * 1 * (L * ‖w‖) + k * (L * ‖w‖) * 1 :=
      add_le_add (product_bound hk hx (coeff w).1)
        (product_bound hk (coeff w).2 hx)
    _ = _ := by ring

/-- A global diameter bound on the range handles large distances even
when the convex set is unbounded. -/
private theorem frame_modulus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 0 ≤ M)
    {K : Set E} (hK : Convex ℝ K) (G : E → Matrix2)
    (unit : ∀ x ∈ K, ‖G x‖ ≤ 1)
    (diff : ∀ x ∈ K, DifferentiableAt ℝ G x)
    (bound : ∀ x ∈ K, ‖fderiv ℝ G x‖ ≤ M)
    (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
    ‖G x - G y‖ ≤ M * dist x y ∧
    ‖G x - G y‖ ≤ (M + 2) * dist x y ^ p := by
  have lip : ‖G x - G y‖ ≤ M * dist x y := by
    rw [dist_eq_norm]
    exact hK.norm_image_sub_le_of_norm_fderiv_le diff bound hy hx
  refine ⟨lip, ?_⟩
  rcases le_total (dist x y) 1 with hs | hl
  · have hd : dist x y ≤ dist x y ^ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hs hp.le hp1
    exact lip.trans (mul_le_mul (by linarith) hd dist_nonneg (by positivity))
  · have hd : 1 ≤ dist x y ^ p := Real.one_le_rpow hl hp.le
    calc
      _ ≤ ‖G x‖ + ‖G y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (unit x hx) (unit y hy)
      _ ≤ (M + 2) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- The two products each contribute one change of frame and one
change of coefficient. Keep the same scalar modulus for both. -/
private theorem derivative_modulus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k L H d : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (D F : E →L[ℝ] Matrix2) (X Y : Matrix2)
    (A B A' B' : E → Matrix2)
    (hy : ‖Y‖ ≤ 1) (hxy : ‖X - Y‖ ≤ H * d)
    (ex : ∀ w, D w = X * A w - B w * X)
    (ey : ∀ w, F w = Y * A' w - B' w * Y)
    (bx : ∀ w, ‖A w‖ ≤ L * ‖w‖ ∧ ‖B w‖ ≤ L * ‖w‖)
    (bxy : ∀ w, ‖A w - A' w‖ ≤ L * d * ‖w‖ ∧
      ‖B w - B' w‖ ≤ L * d * ‖w‖) :
    ‖D - F‖ ≤ 2 * k * L * (H + 1) * d := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  apply (D - F).opNorm_le_bound (by positivity)
  intro w
  have left : ‖X * A w - Y * A' w‖ ≤ k * L * (H + 1) * d * ‖w‖ := by
    have expand : X * A w - Y * A' w = (X - Y) * A w + Y * (A w - A' w) := by
      rw [sub_mul, mul_sub]
      abel
    rw [expand]
    calc
      _ ≤ ‖(X - Y) * A w‖ + ‖Y * (A w - A' w)‖ := norm_add_le _ _
      _ ≤ k * (H * d) * (L * ‖w‖) + k * 1 * (L * d * ‖w‖) :=
        add_le_add (product_bound hk hxy (bx w).1)
          (product_bound hk hy (bxy w).1)
      _ = _ := by ring
  have right : ‖B w * X - B' w * Y‖ ≤ k * L * (H + 1) * d * ‖w‖ := by
    have expand : B w * X - B' w * Y = B w * (X - Y) + (B w - B' w) * Y := by
      rw [mul_sub, sub_mul]
      abel
    rw [expand]
    calc
      _ ≤ ‖B w * (X - Y)‖ + ‖(B w - B' w) * Y‖ := norm_add_le _ _
      _ ≤ k * (L * ‖w‖) * (H * d) + k * (L * d * ‖w‖) * 1 :=
        add_le_add (product_bound hk (bx w).2 hxy)
          (product_bound hk (bxy w).2 hy)
      _ = _ := by ring
  have rearrange : (D - F) w = (X * A w - Y * A' w) - (B w * X - B' w * Y) := by
    change D w - F w = _
    rw [ex, ey]
    abel
  rw [rearrange]
  calc
    _ ≤ ‖X * A w - Y * A' w‖ + ‖B w * X - B' w * Y‖ := norm_sub_le _ _
    _ ≤ k * L * (H + 1) * d * ‖w‖ + k * L * (H + 1) * d * ‖w‖ :=
      add_le_add left right
    _ = _ := by ring

theorem the_actual_relative_frame_has_one_holder_derivative_bound_independent_of_the_original_connection :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ p L : ℝ, 0 < p → p ≤ 1 → 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ K : Set E, Convex ℝ K →
    ∀ (U V : E → SU2) (R A B : E → E → Matrix2),
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ w : E, fderiv ℝ u x w = u x * R x w - A x w * u x ∧
          fderiv ℝ v x w = v x * R x w - B x w * v x) →
      (∀ x ∈ K, ∀ w : E, ‖A x w‖ ≤ L * ‖w‖ ∧ ‖B x w‖ ≤ L * ‖w‖) →
      (∀ x ∈ K, ∀ y ∈ K, ∀ w : E,
        ‖A x w - A y w‖ ≤ L * dist x y ^ p * ‖w‖ ∧
        ‖B x w - B y w‖ ≤ L * dist x y ^ p * ‖w‖) →
        (∀ x ∈ K, G x ∈ SU2 ∧ ‖G x‖ ≤ 1 ∧
          HasFDerivAt G (fderiv ℝ G x) x ∧ ‖fderiv ℝ G x‖ ≤ C ∧
          ∀ w : E, fderiv ℝ G x w = G x * A x w - B x w * G x) ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖G x - G y‖ ≤ C * dist x y ∧ ‖G x - G y‖ ≤ C * dist x y ^ p ∧
          ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * dist x y ^ p := by
  intro E _ _ p L hp hp1 hL
  let k := ‖matrixLeftMultiplication‖
  let M := 2 * k * L
  let H := M + 2
  let C := H + M * (H + 1)
  have hk : ‖matrixLeftMultiplication‖ ≤ k := le_rfl
  have hk0 : 0 ≤ k := norm_nonneg matrixLeftMultiplication
  -- M bounds both the derivative and the Lipschitz constant.
  have hm : 0 ≤ M := by
    unfold M
    exact mul_nonneg (mul_nonneg (by norm_num) hk0) hL
  -- The diameter term ensures strict positivity even for L = 0.
  have hh : 0 < H := by
    unfold H
    exact add_pos_of_nonneg_of_pos hm (by norm_num)
  have hmh : M ≤ H := by
    unfold H
    exact le_add_of_nonneg_right (by norm_num)
  -- The derivative modulus uses H before enlarging the constants.
  have hmod : 0 ≤ M * (H + 1) :=
    mul_nonneg hm (add_nonneg hh.le zero_le_one)
  have hhc : H ≤ C := by
    unfold C
    exact le_add_of_nonneg_right hmod
  have hc : 0 < C := hh.trans_le hhc
  have hmc : M ≤ C := hmh.trans hhc
  have hdc : M * (H + 1) ≤ C := by
    unfold C
    exact le_add_of_nonneg_left hh.le
  refine ⟨C, hc, ?_⟩
  intro K hK U V R A B u v G hdiff hcoeff hchange
  have point : ∀ x ∈ K, G x ∈ SU2 ∧ ‖G x‖ ≤ 1 ∧
      HasFDerivAt G (fderiv ℝ G x) x ∧
      ∀ w, fderiv ℝ G x w = G x * A x w - B x w * G x := by
    intro x hx
    obtain ⟨du, dv, eqs⟩ := hdiff x hx
    exact relative_derivative U V (R x) (A x) (B x) x u v G
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) du dv eqs
  have bound : ∀ x ∈ K, ‖fderiv ℝ G x‖ ≤ M := by
    intro x hx
    exact pointwise_bound hk hL (fderiv ℝ G x) (G x) (A x) (B x)
      (point x hx).2.1 (point x hx).2.2.2 (hcoeff x hx)
  constructor
  · intro x hx
    obtain ⟨mem, unit, deriv, eqs⟩ := point x hx
    exact ⟨mem, unit, deriv, (bound x hx).trans hmc, eqs⟩
  · intro x hx y hy
    have hd : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
    obtain ⟨lip, hol⟩ := frame_modulus hp hp1 hm hK G
      (fun z hz => (point z hz).2.1)
      (fun z hz => (point z hz).2.2.1.differentiableAt) bound x hx y hy
    have der : ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * (H + 1) * dist x y ^ p :=
      derivative_modulus hk hL hh.le hd (fderiv ℝ G x) (fderiv ℝ G y)
        (G x) (G y) (A x) (B x) (A y) (B y) (point y hy).2.1 hol
        (point x hx).2.2.2 (point y hy).2.2.2 (hcoeff x hx) (hchange x hx y hy)
    exact ⟨lip.trans (mul_le_mul_of_nonneg_right hmc dist_nonneg),
      hol.trans (mul_le_mul_of_nonneg_right hhc hd),
      der.trans (mul_le_mul_of_nonneg_right hdc hd)⟩

end KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame
