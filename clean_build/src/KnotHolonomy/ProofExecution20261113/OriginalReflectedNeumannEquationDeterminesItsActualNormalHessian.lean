import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalSphereCollarCoefficientsSeparateTheirNormalPowers
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannEquationDeterminesItsActualNormalHessian

#eval IO.eprintln "B985:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev U₀ : Set X := {z | ‖tang z‖ < 1}
private abbrev θ (O : OMap) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • N)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))
private abbrev vol (O : OMap) (z : X) := Real.sqrt (G O z).det
private abbrev A (O : OMap) (z : X) : Mat := fun i j =>
  Real.sqrt (Matrix.det (G O z)) * (@Inv.inv Mat Matrix.inv (G O z)) i j
private abbrev fold (z : X) := z - (t z - |t z|) • N
private abbrev q (i j : Fin 4) : ℕ := if i = n ∧ j = n then 3 else 1
private abbrev C (O : OMap) (i j : Fin 4) (z : X) : ℝ :=
  if i = n ∧ j = n then vol O (tang z)
  else if i ≠ n ∧ j ≠ n then A O (tang z) i j
  else 0
private abbrev a (z : X) := 1 - |t z|
private abbrev sg (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
private abbrev d (u : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)
private abbrev tangentIndices : Finset (Fin 4) := Finset.univ.erase n
private abbrev Q (r : ℝ) := Metric.ball (0 : X) r
private abbrev ν (r : ℝ) := (volume : Measure X).restrict (Q r)
private abbrev L (r : ℝ) := Lp ℝ 2 (ν r)
private abbrev M (O : OMap) (i j : Fin 4) (x : X) := a x ^ q i j * C O i j x
private abbrev B (O : OMap) (i j k : Fin 4) (x : X) :=
  a x ^ q i j * d (C O i j) k x -
    (q i j : ℝ) * a x ^ (q i j - 1) * sg (t x) * inner ℝ (b k) N * C O i j x
private abbrev entry {r : ℝ} (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    (i j : Fin 4) (x : X) :=
  M O i j x * H i j x + B O i j i x * g j x

private def W (r : ℝ) (v : X → ℝ) (h : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
    ∀ i : Fin 4, (∫ x, h i x * φ x ∂(ν r)) = -(∫ x, v x * d φ i x ∂(ν r))

-- Use the same orthogonal projection calculation as the B954 collar.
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

private theorem inner_b (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  simpa only [onb_apply] using orthonormal_iff_ite.mp onb.orthonormal i j

private theorem norm_N : ‖N‖ = 1 := by
  change ‖b n‖ = 1
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one n

private theorem tN : t N = 1 := by
  change inner ℝ N N = 1
  rw [real_inner_self_eq_norm_sq, norm_N, one_pow]

private theorem t_smul (a : ℝ) (z : X) : t (a • z) = a * t z := real_inner_smul_left ..
private theorem t_add (z w : X) : t (z + w) = t z + t w := inner_add_left ..
private theorem t_sub (z w : X) : t (z - w) = t z - t w := inner_sub_left ..

private theorem t_tang (z : X) : t (tang z) = 0 := by
  rw [tang, t_sub, t_smul, tN, mul_one, sub_self]

private theorem tang_smul_N (a : ℝ) : tang (a • N) = 0 := by
  rw [tang, t_smul, tN, mul_one, sub_self]

private theorem tang_add (z w : X) : tang (z+w) = tang z + tang w := by
  simp only [← tangL_apply, map_add]

private theorem tang_tang (z : X) : tang (tang z) = tang z := by
  rw [tang, t_tang, zero_smul, sub_zero]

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

private theorem t_smooth : ContDiff ℝ ∞ t := by
  rw [show t = (tL : X → ℝ) from funext fun z => (tL_apply z).symm]
  exact tL.contDiff

private theorem norm_components (z : X) : ‖tang z‖ ≤ ‖z‖ ∧ |t z| ≤ ‖z‖ := by
  have h := norm_split z
  constructor <;> nlinarith [norm_nonneg (tang z), norm_nonneg z, sq_nonneg (t z), sq_abs (t z), abs_nonneg (t z)]

private theorem t_fold (z : X) : t (fold z) = |t z| := by
  change t (z - (t z - |t z|) • N) = _
  rw [t_sub, t_smul, tN, mul_one, sub_sub_cancel]

private theorem tang_fold (z : X) : tang (fold z) = tang z := by
  change z - (t z - |t z|) • N - t (fold z) • N = z - t z • N
  rw [t_fold, sub_sub, ← add_smul, sub_add_cancel]

private theorem ball_sub_tangent {R : ℝ} (hR : R < 1) : Q R ⊆ U₀ := by
  intro z hz
  have hz' : ‖z‖ < R := by simpa only [Q, Metric.mem_ball, dist_zero_right] using hz
  exact (norm_components z).1.trans_lt (hz'.trans hR)

private theorem ball_fold_mem {r : ℝ} (hr : r < 1) {z : X} (hz : z ∈ Q r) : fold z ∈ U := by
  have hz' : ‖z‖ < r := by simpa only [Q, Metric.mem_ball, dist_zero_right] using hz
  change ‖tang (fold z)‖ < 1 ∧ t (fold z) < 1
  rw [tang_fold, t_fold]
  exact ⟨(norm_components z).1.trans_lt (hz'.trans hr), (norm_components z).2.trans_lt (hz'.trans hr)⟩

private theorem coefficient_smooth (O : OMap) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (C O i j) U₀ :=
  (OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.1 O i j).1

private theorem coeff_normal_deriv (O : OMap) {z : X} (hz : z ∈ U₀) :
    d (C O n n) n z = 0 :=
  (OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.1 O n n).2 z hz

private theorem actual_coefficient (O : OMap) {z : X} (hz : fold z ∈ U) (i j : Fin 4) :
    A O (fold z) i j = M O i j z :=
  OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.2.2.1 O z hz i j

private theorem positive_normal (O : OMap) {z : X} (hz : fold z ∈ U) :
    0 < a z ^ 3 * C O n n z := by
  have hA : 0 < a z :=
    (OriginalSphereCollarCoefficientsSeparateTheirNormalPowers.the_same_original_sphere_collar_metric_inverse_and_reflection_separate_their_exact_normal_powers O).2 z hz |>.2.2.1
  have hzT : z ∈ U₀ := by
    change ‖tang z‖ < 1
    rw [← tang_fold z]
    exact hz.1
  have hU : tang z ∈ U :=
    OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.1 z hzT
  have hPoints :=
    (OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O).2.2.2.2.2.2.2.1
  have hDet : 0 < (G O (tang z)).det := (hPoints (tang z) hU).2.2.2.2.2.2.2.1
  have hC : C O n n z = vol O (tang z) := by simp [C]
  rw [hC]
  exact mul_pos (pow_pos hA _) (Real.sqrt_pos.2 hDet)

#eval IO.eprintln "B985:ACTUAL_FOLDED_DOMAIN_AND_POSITIVE_NORMAL_BLOCK:NOT_PASS"

private theorem component_weak_product {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    (hW : ∀ j : Fin 4, W r (g j) (fun i => H i j)) (i j : Fin 4) :
    MemLp (entry O g H i j) 2 (ν r) ∧
    ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∫ x, entry O g H i j x * φ x ∂(ν r)) =
        -(∫ x, M O i j x * g j x * d φ i x ∂(ν r)) := by
  have hc := (coefficient_smooth O i j).mono (ball_sub_tangent hR)
  obtain ⟨_, _, _, _, hRule⟩ :=
    OriginalReflectedNormalFactorsActOnTheActualWeakJet.the_reflected_normal_powers_have_their_exact_bounded_weak_product_rule
      r R (q i j) hr hrR (C O i j) hc
  obtain ⟨_, hLp, hw⟩ := hRule (g j) (fun k => H k j)
    (Lp.memLp (g j)) (fun k => Lp.memLp (H k j)) (hW j)
  exact ⟨hLp i, fun φ hφ hφC hφQ => hw φ hφ hφC hφQ i⟩

private abbrev fullDivergence {r : ℝ} (O : OMap) (g : Fin 4 → L r)
    (H : Fin 4 → Fin 4 → L r) (x : X) :=
  ∑ i : Fin 4, ∑ j : Fin 4, entry O g H i j x

private theorem divergence_eq_forcing {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (O : OMap) (f : L r) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    (hW : ∀ j : Fin 4, W r (g j) (fun i => H i j))
    (hEq : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A O (fold x) i j * g j x * d φ i x ∂(ν r)) =
        -(∫ x, f x * φ x ∂(ν r))) :
    ∀ᵐ x ∂(ν r), fullDivergence O g H x = f x := by
  have hMem (i j : Fin 4) := (component_weak_product hr hrR hR O g H hW i j).1
  have hDivLp : MemLp (fullDivergence O g H) 2 (ν r) :=
    memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => hMem i j))
  let : IsFiniteMeasure (ν r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hLoc : LocallyIntegrableOn (fun x => fullDivergence O g H x - f x) (Q r) (ν r) :=
    (((hDivLp.sub (Lp.memLp f)).integrable (by norm_num)).locallyIntegrable).locallyIntegrableOn _
  have hIntegral (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφQ : tsupport φ ⊆ Q r) :
      (∫ x, φ x • (fullDivergence O g H x - f x) ∂(ν r)) = 0 := by
    have hPhiLp : MemLp φ 2 (ν r) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφC).mono_measure Measure.restrict_le_self
    have hInt (i j : Fin 4) : Integrable (fun x => entry O g H i j x * φ x) (ν r) :=
      (hMem i j).integrable_mul hPhiLp
    have hPair (i j : Fin 4) :
        (∫ x, entry O g H i j x * φ x ∂(ν r)) =
          -(∫ x, A O (fold x) i j * g j x * d φ i x ∂(ν r)) := by
      have h := (component_weak_product hr hrR hR O g H hW i j).2 φ hφ hφC hφQ
      rw [h]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [actual_coefficient O (ball_fold_mem (hrR.trans hR) hx) i j]
    have hSum : (∫ x, fullDivergence O g H x * φ x ∂(ν r)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, entry O g H i j x * φ x ∂(ν r) := by
      simp only [fullDivergence, Finset.sum_mul]
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hInt i j))
    have hForce := hEq φ hφ hφC hφQ
    calc
      _ = ∫ x, fullDivergence O g H x * φ x - f x * φ x ∂(ν r) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change φ x • (fullDivergence O g H x - f x) =
            fullDivergence O g H x * φ x - f x * φ x
          rw [smul_eq_mul]
          ring
      _ = (∫ x, fullDivergence O g H x * φ x ∂(ν r)) - ∫ x, f x * φ x ∂(ν r) :=
        integral_sub (hDivLp.integrable_mul hPhiLp) ((Lp.memLp f).integrable_mul hPhiLp)
      _ = 0 := by rw [hSum]; simp only [hPair, Finset.sum_neg_distrib, hForce, neg_neg, sub_self]
  have hTest := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc hIntegral
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hTest] with x hx hZero
  exact sub_eq_zero.mp (hZero hx)

#eval IO.eprintln "B985:SUMMED_WEAK_PRODUCT_AND_AE_FORCING:NOT_PASS"

private theorem tangent_entry {r : ℝ} (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    (x : X) {i j : Fin 4} (hi : i ≠ n) :
    entry O g H i j x =
      a x * (C O i j x * H i j x + d (C O i j) i x * g j x) := by
  have hq : q i j = 1 := by simp [q, hi]
  have hOrth : inner ℝ (b i) N = 0 := by
    change inner ℝ (b i) (b n) = 0
    rw [inner_b, ite_eq_right hi]
  unfold entry M B
  rw [hq, hOrth]
  simp only [pow_one, mul_zero, zero_mul, sub_zero]
  ring

private theorem zero_entry {r : ℝ} (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    (i j : Fin 4) (hC : C O i j = (fun _ : X => (0 : ℝ))) (x : X) :
    entry O g H i j x = 0 := by
  have hVal : C O i j x = 0 := congrFun hC x
  have hDeriv : d (C O i j) i x = 0 := by
    rw [hC]
    simp [d]
  unfold entry B M
  rw [hVal, hDeriv]
  ring

private theorem normal_entry {r : ℝ} (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    {x : X} (hx : x ∈ U₀) :
    entry O g H n n x = (a x ^ 3 * C O n n x) * H n n x -
      3 * a x ^ 2 * sg (t x) * C O n n x * g n x := by
  have hq : q n n = 3 := by simp [q]
  have hNorm : inner ℝ (b n) N = 1 := tN
  unfold entry M B
  rw [hq, coeff_normal_deriv O hx, hNorm]
  norm_num
  ring

private abbrev tangentDivergence {r : ℝ} (O : OMap) (g : Fin 4 → L r)
    (H : Fin 4 → Fin 4 → L r) (x : X) :=
  ∑ i ∈ tangentIndices, ∑ j ∈ tangentIndices,
    a x * (C O i j x * H i j x + d (C O i j) i x * g j x)

private theorem split_divergence {r : ℝ} (O : OMap) (g : Fin 4 → L r) (H : Fin 4 → Fin 4 → L r)
    {x : X} (hx : x ∈ U₀) :
    fullDivergence O g H x = tangentDivergence O g H x +
      ((a x ^ 3 * C O n n x) * H n n x - 3 * a x ^ 2 * sg (t x) * C O n n x * g n x) := by
  have hColumn (i : Fin 4) (hi : i ≠ n) : entry O g H i n x = 0 :=
    zero_entry O g H i n (funext fun y => by simp [C, hi]) x
  have hRow (j : Fin 4) (hj : j ≠ n) : entry O g H n j x = 0 :=
    zero_entry O g H n j (funext fun y => by simp [C, hj]) x
  have hSplit (c : Fin 4 → ℝ) :
      (∑ i : Fin 4, c i) = (∑ i ∈ tangentIndices, c i) + c n :=
    (Finset.sum_erase_add _ c (Finset.mem_univ n)).symm
  unfold fullDivergence
  rw [hSplit (fun i => ∑ j : Fin 4, entry O g H i j x)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hin := (Finset.mem_erase.mp hi).1
    rw [hSplit (fun j => entry O g H i j x), hColumn i hin, add_zero]
    exact Finset.sum_congr rfl (fun j _ => tangent_entry O g H x hin)
  · rw [hSplit (fun j => entry O g H n j x)]
    have hZero : (∑ j ∈ tangentIndices, entry O g H n j x) = 0 :=
      Finset.sum_eq_zero (fun j hj => hRow j (Finset.mem_erase.mp hj).1)
    rw [hZero, zero_add]
    exact normal_entry O g H hx

set_option linter.unusedVariables false in
theorem the_same_original_reflected_equation_recovers_the_normal_normal_weak_hessian :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let inverse := fun O z => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z);
  let A := fun O z i j => vol O z * inverse O z i j;
  let U₀ : Set E4 := {z | ‖tang z‖ < 1};
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
    if i = n ∧ j = n then vol O (tang z)
    else if i ≠ n ∧ j ≠ n then A O (tang z) i j
    else 0;
  let m : Measure E4 := volume;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let sg := fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0;
  let tangential : Finset (Fin 4) := Finset.univ.erase n;
  let a := fun x : E4 => 1-|t x|;
  ∀ r : ℝ, 0 < r → r < 1 →
    let Q := Metric.ball (0 : E4) r;
    let ν := m.restrict Q;
    let JetL2 := Lp ℝ 2 ν;
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (f : JetL2) (g : Fin 4 → JetL2) (H : Fin 4 → Fin 4 → JetL2),
      (∀ j : Fin 4, ∀ φ : E4 → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        ∀ i : Fin 4, (∫ x : E4, H i j x * φ x ∂ν) = -(∫ x : E4, g j x * d φ i x ∂ν)) →
      (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A O (fold x) i j * g j x * d φ i x ∂ν) =
          -(∫ x : E4, f x * φ x ∂ν)) →
      (∀ x ∈ Q, 0 < a x ^ 3 * C O n n x) ∧
      (fun x => H n n x) =ᵐ[ν] (fun x =>
        (f x + 3 * a x ^ 2 * sg (t x) * C O n n x * g n x -
          ∑ i ∈ tangential, ∑ j ∈ tangential,
            a x * (C O i j x * H i j x + d (C O i j) i x * g j x)) /
          (a x ^ 3 * C O n n x))
:= by
  intro E4 b₀ n₀ t₀ tang₀ θ₀ F₀ D₀ G₀ vol₀ inverse₀ A₀ U₁ fold₀ C₀ m₀ d₀ sg₀ tan₀ a₀ r hr h1 Q₀ ν₀ L₀ O f g H hW hEq
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hPositive (x : X) (hx : x ∈ Q r) : 0 < a x ^ 3 * C O n n x :=
    positive_normal O (ball_fold_mem h1 hx)
  refine ⟨hPositive, ?_⟩
  have hAE := divergence_eq_forcing hr hrR hR O f g H hW hEq
  change ∀ᵐ x ∂(ν r), H n n x =
    (f x + 3 * a x ^ 2 * sg (t x) * C O n n x * g n x - tangentDivergence O g H x) /
      (a x ^ 3 * C O n n x)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hAE] with x hx hDiv
  have hxT := ball_sub_tangent h1 hx
  change fullDivergence O g H x = f x at hDiv
  rw [split_divergence O g H hxT] at hDiv
  change H n n x =
    (f x + 3 * a x ^ 2 * sg (t x) * C O n n x * g n x - tangentDivergence O g H x) /
      (a x ^ 3 * C O n n x)
  apply (eq_div_iff (hPositive x hx).ne').2
  rw [mul_comm (H n n x)]
  linarith only [hDiv]

#eval IO.eprintln "B985:RECOVERED_ACTUAL_NORMAL_NORMAL_HESSIAN:NOT_PASS"
#eval IO.eprintln "B985:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannEquationDeterminesItsActualNormalHessian
