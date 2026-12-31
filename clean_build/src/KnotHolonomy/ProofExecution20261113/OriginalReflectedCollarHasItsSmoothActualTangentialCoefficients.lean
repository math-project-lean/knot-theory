import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients

#eval IO.eprintln "B982:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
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

-- These local B957 calculations depend only on the fixed B954 chart and Mathlib.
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

private theorem F_smooth (O : OMap) : ContDiffOn ℝ ∞ (F O) U := (gram_data O).1

private theorem G_det_pos (O : OMap) {z : X} (hz : z ∈ U) : 0 < Matrix.det (G O z) :=
  ((gram_data O).2.2.1 z hz).2.2.1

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

private theorem tang_value (z : X) : tang (tang z) = tang z := by
  change tang z - t (tang z) • N = tang z
  rw [t_tang, zero_smul, sub_zero]

private theorem tangL_N : tangL N = 0 := by
  rw [tangL_apply]
  change N - t N • N = 0
  rw [tN, one_smul, sub_self]

private theorem tang_eq : tang = (tangL : X → X) :=
  funext fun z => (tangL_apply z).symm

private theorem tangent_region_open : IsOpen U₀ := by
  apply isOpen_lt _ continuous_const
  rw [tang_eq]
  exact tangL.continuous.norm

private theorem tang_maps : MapsTo tang U₀ U := by
  intro z hz
  change ‖tang (tang z)‖ < 1 ∧ t (tang z) < 1
  rw [tang_value, t_tang]
  exact ⟨hz, zero_lt_one⟩

private abbrev rawFactor (O : OMap) (i j : Fin 4) (z : X) : ℝ :=
  if i = n ∧ j = n then vol O z
  else if i ≠ n ∧ j ≠ n then A O z i j
  else 0

private abbrev C (O : OMap) (i j : Fin 4) : X → ℝ := rawFactor O i j ∘ tang

private theorem vol_smooth (O : OMap) : ContDiffOn ℝ ∞ (vol O) U :=
  (det_smooth (G_smooth O)).sqrt (fun _ hz => (G_det_pos O hz).ne')

private theorem rawFactor_smooth (O : OMap) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (rawFactor O i j) U := by
  change ContDiffOn ℝ ∞ (fun z : X =>
    if i = n ∧ j = n then vol O z
    else if i ≠ n ∧ j ≠ n then A O z i j else 0) U
  by_cases hN : i = n ∧ j = n
  · rw [show (fun z : X => if i = n ∧ j = n then vol O z
                 else if i ≠ n ∧ j ≠ n then A O z i j else 0) = vol O from
      funext (fun z => ite_eq_left hN)]
    exact vol_smooth O
  by_cases hT : i ≠ n ∧ j ≠ n
  · simp only [ite_eq_right hN, ite_eq_left hT]
    exact A_smooth O i j
  · simp only [ite_eq_right hN, ite_eq_right hT]
    exact contDiffOn_const

private theorem C_smooth (O : OMap) (i j : Fin 4) : ContDiffOn ℝ ∞ (C O i j) U₀ := by
  have hTang : ContDiff ℝ ∞ tang := tang_eq ▸ tangL.contDiff
  exact (rawFactor_smooth O i j).comp hTang.contDiffOn tang_maps

private theorem normal_derivative (O : OMap) (i j : Fin 4) {z : X} (hz : z ∈ U₀) :
    fderiv ℝ (C O i j) z N = 0 := by
  have hOuter := (((rawFactor_smooth O i j) (tang z) (tang_maps hz)).contDiffAt
    (U_open.mem_nhds (tang_maps hz))).differentiableAt (by simp)
  have hTang : HasFDerivAt tang tangL z := tang_eq ▸ tangL.hasFDerivAt
  have h := (hOuter.hasFDerivAt.comp z hTang).fderiv
  change fderiv ℝ (rawFactor O i j ∘ tang) z N = 0
  rw [h, ContinuousLinearMap.comp_apply, tangL_N, map_zero]

private theorem orientation_independence (O O' : OMap) (i j : Fin 4) :
    EqOn (C O i j) (C O' i j) U₀ := by
  intro z hz
  have h := (gram_data O).2.2.2.1 O' (tang z) (tang_maps hz)
  change rawFactor O i j (tang z) = rawFactor O' i j (tang z)
  unfold rawFactor vol A
  rw [h]

#eval IO.eprintln "B982:SMOOTH_TANGENTIAL_COEFFICIENTS_AND_ZERO_NORMAL_DERIVATIVE:NOT_PASS"

private theorem factorization (O : OMap) (z : X) (hz : fold z ∈ U) (i j : Fin 4) :
    A O (fold z) i j = (1 - |t z|) ^ q i j * C O i j z := by
  obtain ⟨_, _, _, hTangent, hMixed, hNormal⟩ :=
    (OriginalSphereCollarCoefficientsSeparateTheirNormalPowers.the_same_original_sphere_collar_metric_inverse_and_reflection_separate_their_exact_normal_powers O).2 z hz
  change A O (fold z) i j =
    (1 - |t z|) ^ q i j * rawFactor O i j (tang z)
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n
    · subst j
      have hq : q n n = 3 := by simp [q]
      have hC : rawFactor O n n (tang z) = vol O (tang z) := by simp [rawFactor]
      rw [hq, hC]
      exact hNormal
    · have hC : rawFactor O n j (tang z) = 0 := by simp [rawFactor, hj]
      rw [hC, mul_zero]
      exact (hMixed j hj).2
  · by_cases hj : j = n
    · subst j
      have hC : rawFactor O i n (tang z) = 0 := by simp [rawFactor, hi]
      rw [hC, mul_zero]
      exact (hMixed i hi).1
    · have hq : q i j = 1 := by simp [q, hi]
      have hC : rawFactor O i j (tang z) = A O (tang z) i j := by simp [rawFactor, hi, hj]
      rw [hq, pow_one, hC]
      exact hTangent i j hi hj

#eval IO.eprintln "B982:EXACT_B979_FACTOR_INTERVAL_AND_MIXED_ZERO:NOT_PASS"

private theorem iterated_continuous (O : OMap) (i j : Fin 4) (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k (C O i j)) U₀ := by
  have h := (C_smooth O i j).continuousOn_iteratedFDerivWithin
    (m := k) (by simp) tangent_region_open.uniqueDiffOn
  exact h.congr (fun z hz =>
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := C O i j) k tangent_region_open hz).symm)

private theorem common_bound {R : ℝ} (hR : Metric.closedBall (0 : X) R ⊆ U₀) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (O : OMap) (i j : Fin 4) (z : X),
      z ∈ Metric.closedBall (0 : X) R → ‖iteratedFDeriv ℝ k (C O i j) z‖ ≤ M := by
  let I : OMap := LinearIsometryEquiv.refl ℝ X
  have hb (ij : Fin 4 × Fin 4) : ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : X) R,
      ‖iteratedFDeriv ℝ k (C I ij.1 ij.2) z‖ ≤ M :=
    (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
      ((iterated_continuous I ij.1 ij.2 k).mono hR)
  choose L hL using hb
  let M : ℝ := ∑ ij : Fin 4 × Fin 4, max (L ij) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun ij _ => le_max_right (L ij) 0)
  refine ⟨M, hM, ?_⟩
  intro O i j z hz
  have hGerm : C O i j =ᶠ[𝓝 z] C I i j := by
    filter_upwards [tangent_region_open.mem_nhds (hR hz)] with y hy
    exact orientation_independence O I i j hy
  have hDeriv : iteratedFDeriv ℝ k (C O i j) z = iteratedFDeriv ℝ k (C I i j) z :=
    (hGerm.iteratedFDeriv ℝ k).self_of_nhds
  rw [hDeriv]
  exact (hL (i,j) z hz).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun ij => max (L ij) 0)
      (fun ij _ => le_max_right (L ij) 0) (Finset.mem_univ (i,j))))

theorem the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order :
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
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let inverse := fun O z => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z);
  let A := fun O z i j => vol O z * inverse O z i j;
  let U₀ : Set E4 := {z | ‖tang z‖ < 1};
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let q := fun (i j : Fin 4) => if i = n ∧ j = n then 3 else (1 : ℕ);
  let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
    if i = n ∧ j = n then vol O (tang z)
    else if i ≠ n ∧ j ≠ n then A O (tang z) i j
    else 0;
  IsOpen U₀ ∧
  (∀ z ∈ U₀, tang z ∈ U) ∧
  (∀ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i j : Fin 4,
    ContDiffOn ℝ ∞ (C O i j) U₀ ∧
    ∀ z ∈ U₀, fderiv ℝ (C O i j) z (b n) = 0) ∧
  (∀ (O O' : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4), EqOn (C O i j) (C O' i j) U₀) ∧
  (∀ (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4), fold z ∈ U → ∀ i j : Fin 4,
    A O (fold z) i j = (1-|t z|) ^ q i j * C O i j z) ∧
  ∀ (R : ℝ), 0 < R → Metric.closedBall (0 : E4) R ⊆ U₀ →
    ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4), z ∈ Metric.closedBall (0 : E4) R →
        ‖iteratedFDeriv ℝ k (C O i j) z‖ ≤ M
:= by
  intro E4 b₀ n₀ t₀ tang₀ U' θ₀ F₀ D₀ G₀ vol₀ inverse₀ A₀ U₁ fold₀ q₀ C₀
  refine ⟨tangent_region_open, fun z hz => tang_maps hz, ?_, orientation_independence,
    factorization, ?_⟩
  · intro O i j
    exact ⟨C_smooth O i j, fun z hz => normal_derivative O i j hz⟩
  · intro R _hR hK k
    exact common_bound hK k

#eval IO.eprintln "B982:COMPACT_ALL_ORDER_COMMON_BOUND:NOT_PASS"
#eval IO.eprintln "B982:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients
