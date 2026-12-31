import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereCollarHasTheActualEvenEllipticWeakCoefficients

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B957:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_PUBLISHED_COLLAR_AND_REFLECTION"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev θ (O : OMap) (z : X) := O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • N)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))
private abbrev d (u : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)
private abbrev A (O : OMap) (z : X) : Mat := fun i j =>
  Real.sqrt (Matrix.det (G O z)) * (@Inv.inv Mat Matrix.inv (G O z)) i j
private abbrev fold (z : X) := z - (t z - |t z|) • N
private abbrev Ae (O : OMap) (z : X) : Mat := A O (fold z)
private abbrev idO : OMap := LinearIsometryEquiv.refl ℝ X

private theorem gram_data (O : OMap) :
    ContDiffOn ℝ ∞ (F O) U ∧ G O 0 = (1 : Mat) ∧
    (∀ z ∈ U, G O z n n = 1 ∧ (∀ i : Fin 4, i ≠ n → G O z i n = 0 ∧ G O z n i = 0) ∧
      0 < Matrix.det (G O z) ∧ |(D O z).toLinearMap.det| = Real.sqrt (Matrix.det (G O z))) ∧
    (∀ O' : OMap, ∀ z ∈ U, G O z = G O' z) ∧
    ∀ (Q : Set X), MeasurableSet Q → Q ⊆ U → ∀ f : X → ℝ,
      (∫ x in F O '' Q, f x ∂(volume : Measure X)) =
        ∫ z in Q, Real.sqrt (Matrix.det (G O z)) * f (F O z) ∂(volume : Measure X) := by
  obtain ⟨_, hF, _, _, _, _, _, hPoints, hZero, _, _, hAll, hChange⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O
  exact ⟨hF, hZero, fun z hz => (hPoints z hz).2.2.2.2.2, hAll, hChange⟩

private theorem U_open : IsOpen U :=
  OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.1

private theorem zero_U : (0 : X) ∈ U :=
  OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.1

private theorem F_smooth (O : OMap) : ContDiffOn ℝ ∞ (F O) U := (gram_data O).1

private theorem G_det_pos (O : OMap) {z : X} (hz : z ∈ U) : 0 < Matrix.det (G O z) :=
  ((gram_data O).2.2.1 z hz).2.2.1

private theorem A_zero (O : OMap) : A O 0 = (1 : Mat) := by
  ext i j
  change Real.sqrt (Matrix.det (G O 0)) * ((G O 0)⁻¹ : Mat) i j = _
  rw [(gram_data O).2.1, Matrix.det_one, Real.sqrt_one, inv_one, one_mul]

private theorem A_rotate (O O' : OMap) {z : X} (hz : z ∈ U) : A O z = A O' z := by
  unfold A
  rw [(gram_data O).2.2.2.1 O' z hz]

private theorem G_smooth (O : OMap) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => G O z i j) U := by
  have hD : ContDiffOn ℝ ∞ (D O) U := (F_smooth O).fderiv_of_isOpen U_open (by simp)
  exact (hD.clm_apply contDiffOn_const).inner ℝ (hD.clm_apply contDiffOn_const)

private theorem det_smooth {T : X → Mat}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) U) :
    ContDiffOn ℝ ∞ (fun z => Matrix.det (T z)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro s _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (s i) i))

private theorem A_smooth (O : OMap) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => A O z i j) U := by
  have hDet := det_smooth (G_smooth O)
  have hG (z : X) (hz : z ∈ U) := (G_det_pos O hz).ne'
  have hAdj : ContDiffOn ℝ ∞ (fun z => (Matrix.adjugate (G O z)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases h : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne h]
      exact G_smooth O a c
  change ContDiffOn ℝ ∞ (fun z => Real.sqrt (Matrix.det (G O z)) * ((G O z)⁻¹ : Mat) i j) U
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hDet.sqrt hG).mul ((hDet.inv hG).mul hAdj)

private theorem G_transpose (O : OMap) (z : X) : (G O z)ᵀ = G O z := by
  ext i j
  exact real_inner_comm (D O z (b i)) (D O z (b j))

private theorem inv_transpose (O : OMap) (z : X) :
    (((G O z)⁻¹ : Mat))ᵀ = (G O z)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, G_transpose]

private theorem A_symm (O : OMap) (z : X) (i j : Fin 4) : A O z i j = A O z j i := by
  have h := congrArg (fun M : Mat => M j i) (inv_transpose O z)
  exact congrArg (Real.sqrt (Matrix.det (G O z)) * ·) h

private theorem A_mixed (O : OMap) {z : X} (hz : z ∈ U) (i : Fin 4) (hi : i ≠ n) :
    A O z i n = 0 ∧ A O z n i = 0 := by
  let M : Mat := G O z
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (G_det_pos O hz).ne'
  have hGeom := (gram_data O).2.2.1 z hz
  have hCol (j : Fin 4) : M j n = if j = n then 1 else 0 := by
    by_cases hj : j = n
    · subst j
      rw [ite_eq_left rfl]
      exact hGeom.1
    · simp only [ite_eq_right hj]
      exact (hGeom.2.1 j hj).1
  have hInv := congrArg (fun P : Mat => P i n) (Matrix.nonsing_inv_mul M hunit)
  have hEq : (M⁻¹ : Mat) i n = 0 := by
    change ((M⁻¹ : Mat) * M) i n = (1 : Mat) i n at hInv
    simpa only [Matrix.mul_apply, hCol, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
      Matrix.one_apply, ite_eq_right hi] using hInv
  have hA : A O z i n = 0 := by
    change _ * (M⁻¹ : Mat) i n = 0
    rw [hEq, mul_zero]
  exact ⟨hA, (A_symm O z n i).trans hA⟩

private def tL : X →L[ℝ] ℝ := innerSL ℝ N
private def tangL : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - tL.smulRight N

private theorem tL_apply (z : X) : tL z = t z :=
  real_inner_comm z N

private theorem tangL_apply (z : X) : tangL z = tang z := by
  change z - tL z • N = _
  rw [tL_apply]

private abbrev onb := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem onb_apply (i : Fin 4) : onb i = b i := by
  rw [onb, EuclideanSpace.basisFun_apply]
  rfl

private theorem norm_N : ‖N‖ = 1 := by
  change ‖b n‖ = 1
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one n

private theorem tN : t N = 1 := by
  change inner ℝ N N = 1
  rw [real_inner_self_eq_norm_sq, norm_N, one_pow]

private theorem t_smul (a : ℝ) (z : X) : t (a • z) = a * t z := real_inner_smul_left ..

private theorem t_sub (z w : X) : t (z - w) = t z - t w := inner_sub_left ..

private theorem t_tang (z : X) : t (tang z) = 0 := by
  rw [tang, t_sub, t_smul, tN, mul_one, sub_self]

private theorem tang_smul_N (a : ℝ) : tang (a • N) = 0 := by
  rw [tang, t_smul, tN, mul_one, sub_self]

private theorem split (z : X) : tang z + t z • N = z := sub_add_cancel _ _

private theorem norm_split (z : X) : ‖z‖ ^ 2 = ‖tang z‖ ^ 2 + t z ^ 2 := by
  have hperp : inner ℝ (tang z) (t z • N) = 0 := by
    rw [real_inner_smul_right]
    change t z * t (tang z) = _
    rw [t_tang, mul_zero]
  calc
    ‖z‖ ^ 2 = ‖tang z + t z • N‖ ^ 2 := congrArg (fun x : X => ‖x‖ ^ 2) (split z).symm
    _ = ‖tang z‖ ^ 2 + ‖t z • N‖ ^ 2 :=
      by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hperp
    _ = _ := by rw [norm_smul, norm_N, mul_one, Real.norm_eq_abs, sq_abs]

private theorem tang_sub (z w : X) : tang (z-w) = tang z - tang w := by
  simp only [← tangL_apply, map_sub]

private theorem fold_pos (z : X) (hz : 0 ≤ t z) : fold z = z := by
  rw [fold, abs_of_nonneg hz, sub_self, zero_smul, sub_zero]

private theorem fold_neg (z : X) (hz : t z ≤ 0) :
    fold z = z - (2 * t z) • N := by
  rw [fold, abs_of_nonpos hz, show t z - -t z = 2 * t z by ring]

private theorem t_fold (z : X) : t (fold z) = |t z| := by
  by_cases hz : 0 ≤ t z
  · rw [fold_pos z hz, abs_of_nonneg hz]
  · rw [fold_neg z (le_of_not_ge hz), abs_of_neg (lt_of_not_ge hz)]
    exact (OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.1 z).2

private theorem tang_fold (z : X) : tang (fold z) = tang z := by
  rw [fold, tang_sub, tang_smul_N, sub_zero]

private theorem fold_norm (z : X) : ‖fold z‖ = ‖z‖ := by
  have h := norm_split (fold z)
  rw [tang_fold, t_fold, sq_abs, ← norm_split] at h
  nlinarith [norm_nonneg (fold z), norm_nonneg z]

private theorem fold_maps (r : ℝ) : MapsTo fold (Metric.closedBall (0 : X) r) (Metric.closedBall 0 r) := by
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right, fold_norm] using hz

private theorem fold_lip (z w : X) : ‖fold z - fold w‖ ≤ ‖z-w‖ := by
  have h₁ := norm_split (fold z - fold w)
  rw [tang_sub, tang_fold, tang_fold, ← tang_sub, t_sub, t_fold, t_fold] at h₁
  have h₂ := norm_split (z-w)
  have h₃ : (|t z| - |t w|)^2 ≤ (t (z-w))^2 := by
    rw [t_sub, ← sq_abs (|t z| - |t w|), ← sq_abs (t z - t w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (t z) (t w)) 2
  nlinarith [norm_nonneg (fold z - fold w), norm_nonneg (z-w)]

run_cmd recordBoundary "SAME_GRAM_SMOOTH_COEFFICIENTS_AND_FOLD"

private theorem choose_radius :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ U ∧
      ∀ z ∈ Metric.closedBall (0 : X) r, ∀ i j : Fin 4, |A idO z i j - (1 : Mat) i j| < 1/8 := by
  have hU : ∀ᶠ z in 𝓝 (0 : X), z ∈ U := U_open.mem_nhds zero_U
  have hNear : ∀ᶠ z in 𝓝 (0 : X), ∀ i j : Fin 4, |A idO z i j - (1 : Mat) i j| < 1/8 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hC := ((A_smooth idO i j).continuousOn 0 zero_U).continuousAt hU
    have hD := (hC.sub (continuousAt_const (y := (1 : Mat) i j))).abs
    have h0 : |A idO 0 i j - (1 : Mat) i j| < (1/8 : ℝ) := by
      rw [A_zero idO, sub_self, abs_zero]
      norm_num
    exact hD (gt_mem_nhds h0)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hU.and hNear)
  have hsmall : Metric.closedBall (0 : X) (r/2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  exact ⟨r/2, by linarith, fun z hz => (h (hsmall hz)).1, fun z hz => (h (hsmall hz)).2⟩

private theorem elliptic (C : Mat) (hC : ∀ i j : Fin 4, |C i j - (1 : Mat) i j| < 1/8)
    (ξ : Fin 4 → ℝ) :
    (1/2 : ℝ) * (∑ i : Fin 4, (ξ i)^2) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ξ i * C i j * ξ j := by
  have hOne : (∑ i : Fin 4, ∑ j : Fin 4, ξ i * (1 : Mat) i j * ξ j) =
      ∑ i : Fin 4, (ξ i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Fintype.sum_ite_eq, pow_two]
  have hEach (i j : Fin 4) :
      ξ i * (1 : Mat) i j * ξ j - ξ i * C i j * ξ j ≤ ((ξ i)^2 + (ξ j)^2)/16 := by
    have hAbs : |(1 : Mat) i j - C i j| ≤ 1/8 := (abs_sub_comm _ _).trans_le (hC i j).le
    calc
      ξ i * (1 : Mat) i j * ξ j - ξ i * C i j * ξ j
          = ξ i * ((1 : Mat) i j - C i j) * ξ j := by ring
      _ ≤ |ξ i * ((1 : Mat) i j - C i j) * ξ j| := le_abs_self _
      _ = |ξ i| * |(1 : Mat) i j - C i j| * |ξ j| := by rw [abs_mul, abs_mul]
      _ ≤ |ξ i| * (1/8 : ℝ) * |ξ j| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)) (abs_nonneg _)
      _ ≤ _ := by
        nlinarith [sq_nonneg (|ξ i| - |ξ j|), sq_abs (ξ i), sq_abs (ξ j)]
  have hUpper : (∑ i : Fin 4, ∑ j : Fin 4, ((ξ i)^2 + (ξ j)^2) / 16) =
      (1/2 : ℝ) * (∑ i : Fin 4, (ξ i)^2) := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    ring
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ => hEach i j))
  simp only [Finset.sum_sub_distrib] at h
  rw [hOne, hUpper] at h
  linarith

private theorem choose_lip (r : ℝ) (hr : 0 < r) (hK : Metric.closedBall (0 : X) r ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ z y : X, z ∈ Metric.closedBall 0 r → y ∈ Metric.closedBall 0 r → ∀ i j : Fin 4,
        |A idO z i j - A idO y i j| ≤ L * ‖z-y‖ := by
  let K := Metric.closedBall (0 : X) r
  let a (i j : Fin 4) (z : X) := A idO z i j
  have hC (i j : Fin 4) : ContinuousOn (fderiv ℝ (a i j)) K :=
    ((A_smooth idO i j).continuousOn_fderiv_of_isOpen U_open (by simp)).mono hK
  have hB (i j : Fin 4) : ∃ C : ℝ, ∀ z ∈ K, ‖fderiv ℝ (a i j) z‖ ≤ C :=
    (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn (hC i j)
  choose C hBound using hB
  have hNonneg (i j : Fin 4) : 0 ≤ C i j :=
    (norm_nonneg _).trans (hBound i j 0 (Metric.mem_closedBall_self hr.le))
  let L : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, C i j
  refine ⟨L, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hNonneg i j)), ?_⟩
  intro z y hz hy i j
  have hL : C i j ≤ L := by
    calc
      C i j ≤ ∑ k : Fin 4, C i k :=
        Finset.single_le_sum (fun k _ => hNonneg i k) (Finset.mem_univ j)
      _ ≤ L := Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => hNonneg k j))
        (Finset.mem_univ i)
  have hDiff (x : X) (hx : x ∈ K) : DifferentiableAt ℝ (a i j) x :=
    (((A_smooth idO i j) x (hK hx)).contDiffAt (U_open.mem_nhds (hK hx))).differentiableAt
      (by simp)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff
    (fun x hx => (hBound i j x hx).trans hL) (convex_closedBall (0 : X) r) hy hz
  simpa only [a, Real.norm_eq_abs] using h

private abbrev M (O : OMap) (z : X) : Mat :=
  LinearMap.toMatrix onb.toBasis onb.toBasis (D O z).toLinearMap

private theorem M_entry (O : OMap) (z : X) (i j : Fin 4) :
    M O z i j = inner ℝ (onb i) (D O z (b j)) := by
  rw [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, onb_apply j]
  exact onb.repr_apply_apply (D O z (b j)) i

private theorem gram_matrix (O : OMap) (z : X) : G O z = (M O z)ᵀ * M O z := by
  ext i j
  change inner ℝ (D O z (b i)) (D O z (b j)) = _
  rw [← onb.sum_inner_mul_inner (D O z (b i)) (D O z (b j)), Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.transpose_apply, M_entry]
  rw [real_inner_comm (onb k) (D O z (b i))]

private theorem M_det_unit (O : OMap) {z : X} (hz : z ∈ U) : IsUnit (Matrix.det (M O z)) := by
  have h := (gram_data O).2.2.1 z hz
  have hD : (D O z).toLinearMap.det ≠ 0 :=
    abs_pos.mp (h.2.2.2.symm ▸ Real.sqrt_pos.2 h.2.2.1)
  rw [M, LinearMap.det_toMatrix]
  exact isUnit_iff_ne_zero.mpr hD

private theorem matrix_cancellation (O : OMap) {z : X} (hz : z ∈ U) :
    M O z * ((G O z)⁻¹ : Mat) * (M O z)ᵀ = 1 := by
  let m := M O z
  let g := G O z
  have hm : IsUnit (Matrix.det m) := M_det_unit O hz
  have hg : IsUnit (Matrix.det g) := isUnit_iff_ne_zero.mpr (G_det_pos O hz).ne'
  change m * (g⁻¹ : Mat) * mᵀ = 1
  calc
    m * (g⁻¹ : Mat) * mᵀ = m * (g⁻¹ : Mat) * mᵀ * (m * (m⁻¹ : Mat)) := by
      rw [Matrix.mul_nonsing_inv _ hm, mul_one]
    _ = m * ((g⁻¹ : Mat) * (mᵀ * m)) * (m⁻¹ : Mat) := by
      simp only [mul_assoc]
    _ = 1 := by
      rw [← show g = mᵀ * m from gram_matrix O z, Matrix.nonsing_inv_mul _ hg, mul_one,
        Matrix.mul_nonsing_inv _ hm]

private theorem chain_columns (O : OMap) {z : X} (hz : z ∈ U) {u : X → ℝ}
    (hu : ContDiff ℝ 1 u) :
    (fun i => d (u ∘ F O) i z) = (M O z)ᵀ *ᵥ (fun i => d u i (F O z)) := by
  have hF := (((F_smooth O) z hz).contDiffAt (U_open.mem_nhds hz)).differentiableAt (by simp)
  have hu' := hu.differentiable one_ne_zero (F O z)
  have hDer := (hu'.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  funext i
  have hCols : D O z (b i) = ∑ j : Fin 4, M O z j i • b j := by
    symm
    simpa only [M_entry, onb_apply] using onb.sum_repr' (D O z (b i))
  change fderiv ℝ (u ∘ F O) z (b i) = _
  rw [hDer]
  change fderiv ℝ u (F O z) (D O z (b i)) = _
  rw [hCols, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_smul, smul_eq_mul, d]

private theorem energy_density (O : OMap) {z : X} (hz : z ∈ U) {u v : X → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∑ i : Fin 4, ∑ j : Fin 4, A O z i j * d (u ∘ F O) i z * d (v ∘ F O) j z) =
      Real.sqrt (Matrix.det (G O z)) * ∑ i : Fin 4, d u i (F O z) * d v i (F O z) := by
  let ξ : Fin 4 → ℝ := fun i => d u i (F O z)
  let η : Fin 4 → ℝ := fun i => d v i (F O z)
  let ξ0 : Fin 4 → ℝ := fun i => d (u ∘ F O) i z
  let η0 : Fin 4 → ℝ := fun i => d (v ∘ F O) i z
  let m := M O z
  let g := G O z
  let h := Real.sqrt (Matrix.det g)
  have huC : ξ0 = mᵀ *ᵥ ξ := chain_columns O hz hu
  have hvC : η0 = mᵀ *ᵥ η := chain_columns O hz hv
  change (∑ i : Fin 4, ∑ j : Fin 4, (h * (g⁻¹ : Mat) i j) * ξ0 i * η0 j) = h * (ξ ⬝ᵥ η)
  calc
    _ = h * (ξ0 ⬝ᵥ (g⁻¹ : Mat) *ᵥ η0) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = h * (ξ ⬝ᵥ η) := by
      have hM : m * (g⁻¹ : Mat) * mᵀ = 1 := matrix_cancellation O hz
      rw [huC, hvC, dotProduct_comm (mᵀ *ᵥ ξ),
        Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hM, Matrix.one_mulVec]

private theorem energy_integral (O : OMap) (Q : Set X) (hQ : MeasurableSet Q)
    (hQU : Q ⊆ U) (u v : X → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (∫ x in F O '' Q, (∑ i : Fin 4, d u i x * d v i x) ∂(volume : Measure X)) =
      ∫ z in Q, (∑ i : Fin 4, ∑ j : Fin 4, A O z i j * d (u ∘ F O) i z *
        d (v ∘ F O) j z) ∂(volume : Measure X) := by
  rw [(gram_data O).2.2.2.2 Q hQ hQU (fun x => ∑ i : Fin 4, d u i x * d v i x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hQ] with z hz
  exact (energy_density O (hQU hz) hu hv).symm

theorem the_actual_sphere_collar_weak_coefficients_are_lipschitz_and_elliptic_after_even_reflection :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let A : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j =>
      Real.sqrt (Matrix.det (G O z)) *
        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z)) i j;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let Ae : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ := fun O z => A O (fold z);
  ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
    let K := Metric.closedBall (0 : E4) r;
    K ⊆ U ∧ MapsTo fold K K ∧
    (∀ z y : E4, ‖fold z - fold y‖ ≤ ‖z - y‖) ∧
    (∀ z : E4, 0 ≤ t z → fold z = z) ∧
    (∀ z : E4, t z ≤ 0 → fold z = z - (2 * t z) • b n) ∧
    ∀ O : E4 ≃ₗᵢ[ℝ] E4,
      A O 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun z => A O z i j) U) ∧
      (∀ z ∈ K,
        (∀ i j : Fin 4, A O z i j = A O z j i ∧ Ae O z i j = Ae O z j i) ∧
        (∀ i : Fin 4, i ≠ n → A O z i n = 0 ∧ A O z n i = 0 ∧
                                    Ae O z i n = 0 ∧ Ae O z n i = 0) ∧
        (∀ ξ : Fin 4 → ℝ,
          (1 / 2 : ℝ) * (∑ i : Fin 4, (ξ i)^2) ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ξ i * A O z i j * ξ j) ∧
        (∀ ξ : Fin 4 → ℝ,
          (1 / 2 : ℝ) * (∑ i : Fin 4, (ξ i)^2) ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ξ i * Ae O z i j * ξ j)) ∧
      (∀ (z y : E4), z ∈ K → y ∈ K → ∀ i j : Fin 4,
        |A O z i j - A O y i j| ≤ L * ‖z - y‖ ∧
        |Ae O z i j - Ae O y i j| ≤ L * ‖z - y‖) ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ K →
        ∀ (u v : E4 → ℝ), ContDiff ℝ 1 u → ContDiff ℝ 1 v →
          (∫ x in F O '' Q, (∑ i : Fin 4, d u i x * d v i x) ∂(volume : Measure E4)) =
            ∫ z in Q, (∑ i : Fin 4, ∑ j : Fin 4,
              A O z i j * d (u ∘ F O) i z * d (v ∘ F O) j z) ∂(volume : Measure E4) := by
  intro E4 b₀ n₀ t₀ tang₀ U₀ θ₀ F₀ D₀ G₀ d₀ A₀ fold₀ Ae₀
  obtain ⟨r, hr, hK, hClose⟩ := choose_radius
  obtain ⟨L, hL, hLip⟩ := choose_lip r hr hK
  refine ⟨r, L, hr, hL, hK, fold_maps r, fold_lip, fold_pos, fold_neg, ?_⟩
  intro O
  refine ⟨A_zero O, A_smooth O, ?_, ?_, ?_⟩
  · intro z hz
    have hf := fold_maps r hz
    have hzu := hK hz
    have hfu := hK hf
    have hNear (x : X) (hx : x ∈ Metric.closedBall 0 r) :
        ∀ i j : Fin 4, |A O x i j - (1 : Mat) i j| < 1/8 := by
      rw [A_rotate O idO (hK hx)]
      exact hClose x hx
    exact ⟨fun i j => ⟨A_symm O z i j, A_symm O (fold z) i j⟩,
      fun i hi => ⟨(A_mixed O hzu i hi).1, (A_mixed O hzu i hi).2,
        (A_mixed O hfu i hi).1, (A_mixed O hfu i hi).2⟩,
      fun ξ => elliptic (A O z) (hNear z hz) ξ,
      fun ξ => elliptic (A O (fold z)) (hNear (fold z) hf) ξ⟩
  · intro z y hz hy i j
    change |A O z i j - A O y i j| ≤ L * ‖z-y‖ ∧
      |A O (fold z) i j - A O (fold y) i j| ≤ L * ‖z-y‖
    have hfz := fold_maps r hz
    have hfy := fold_maps r hy
    constructor
    · rw [A_rotate O idO (hK hz), A_rotate O idO (hK hy)]
      exact hLip z y hz hy i j
    · rw [A_rotate O idO (hK hfz), A_rotate O idO (hK hfy)]
      exact (hLip (fold z) (fold y) hfz hfy i j).trans
        (mul_le_mul_of_nonneg_left (fold_lip z y) hL)
  · intro Q hQ hQK u v hu hv
    exact energy_integral O Q hQ (hQK.trans hK) u v hu hv

run_cmd recordBoundary "SAME_ELLIPTIC_COEFFICIENTS_AND_ENERGY"

end KnotHolonomy.ProofExecution20261113.OriginalSphereCollarHasTheActualEvenEllipticWeakCoefficients
