import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroUnitBallFieldsHaveFullH1Control
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroAdjointBallHasItsActualH1Control

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
def ballVolume : Measure E4 := (volume : Measure E4).restrict (Metric.ball (0 : E4) 1)
abbrev H := Lp V 2 ballVolume
abbrev Values := Fin 4 → H
abbrev Jets := Fin 4 → Fin 4 → H

def smoothRepresentative (u : Values) (J : Jets) (a : Fin 4 → E4 → V) : Prop :=
  (∀ i, ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧
    (fun x : E4 => u i x) =ᵐ[ballVolume] a i) ∧
  (∀ k i, (fun x : E4 => J k i x) =ᵐ[ballVolume]
    fun x : E4 => fderiv ℝ (a i) x (S4StereographicMetric.basis k)) ∧
  ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Fin 4, x i • a i x) = 0

def divCurlBound (u : Values) (J : Jets) : Prop :=
  (∑ i : Fin 4, ‖u i‖ ^ 2) + (∑ k : Fin 4, ∑ i : Fin 4, ‖J k i‖ ^ 2) ≤
    (70 : ℝ) * ((1 / 2 : ℝ) * (∑ k : Fin 4, ∑ i : Fin 4, ‖J k i - J i k‖ ^ 2) +
      ‖∑ i : Fin 4, J i i‖ ^ 2)

def ExpectedActualAdjointH1Smooth : Prop :=
  ∀ (u : Values) (J : Jets) (a : Fin 4 → E4 → V),
    smoothRepresentative u J a → divCurlBound u J

def ExpectedActualAdjointH1StrongLimit : Prop :=
  ∀ (u : Values) (J : Jets) (uₙ : ℕ → Values) (Jₙ : ℕ → Jets)
    (aₙ : ℕ → Fin 4 → E4 → V),
    (∀ n, smoothRepresentative (uₙ n) (Jₙ n) (aₙ n)) →
    Tendsto uₙ atTop (𝓝 u) → Tendsto Jₙ atTop (𝓝 J) → divCurlBound u J

open Module

open OriginalNormalZeroUnitBallFieldsHaveFullH1Control
  (the_same_original_normal_zero_field_has_full_H1_div_curl_control)

private abbrev Direction := Fin 4
private abbrev Color := Fin (finrank ℝ V)
private abbrev basis := S4StereographicMetric.basis

private def fiberBasis : OrthonormalBasis Color ℝ V := stdOrthonormalBasis ℝ V

private def project (c : Color) : V →L[ℝ] ℝ := innerSL ℝ (fiberBasis c)

private theorem basis_eq (i : Direction) :
    basis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  simp only [basis, S4StereographicMetric.basis, EuclideanSpace.basisFun_apply]

private def scalarField (a : Direction → E4 → V) (c : Color) (x : E4) : E4 :=
  ∑ i : Direction, project c (a i x) • basis i

private theorem scalarField_smooth {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (c : Color) :
    ContDiff ℝ ∞ (scalarField a c) :=
  ContDiff.sum fun i _ => ((project c).contDiff.comp (ha i)).smul contDiff_const

private theorem scalarField_coord (a : Direction → E4 → V) (c : Color) (x : E4) (i : Direction) :
    inner ℝ (scalarField a c x) (basis i) = project c (a i x) := by
  simp only [scalarField, sum_inner, real_inner_smul_left, basis_eq,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal]
  simp

private theorem scalarField_normal_zero {a : Direction → E4 → V}
    (ha : ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Direction, x i • a i x) = 0)
    (c : Color) (x : E4) (hx : x ∈ Metric.sphere (0 : E4) 1) :
    inner ℝ (scalarField a c x) x = 0 := by
  calc
    inner ℝ (scalarField a c x) x = ∑ i : Direction, project c (a i x) * x i := by
      simp only [scalarField, sum_inner, real_inner_smul_left, basis_eq, EuclideanSpace.basisFun_inner]
    _ = project c (∑ i : Direction, x i • a i x) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = 0 := by rw [ha x hx, map_zero]

private def derivative (a : Direction → E4 → V) (k i : Direction) (x : E4) : V :=
  fderiv ℝ (a i) x (basis k)

private def skew (a : Direction → E4 → V) (k i : Direction) (x : E4) : V :=
  derivative a k i x - derivative a i k x

private def divergence (a : Direction → E4 → V) (x : E4) : V :=
  ∑ i : Direction, derivative a i i x

private theorem derivative_continuous {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (k i : Direction) : Continuous (derivative a k i) := by
  have h1 : ContDiff ℝ 1 (a i) := (ha i).of_le (by simp)
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem skew_continuous {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (k i : Direction) : Continuous (skew a k i) :=
  (derivative_continuous ha k i).sub (derivative_continuous ha i k)

private theorem divergence_continuous {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : Continuous (divergence a) :=
  continuous_finsetSum Finset.univ fun i _ => derivative_continuous ha i i

private theorem scalarField_derivative {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (c : Color) (x : E4) (k i : Direction) :
    inner ℝ (fderiv ℝ (scalarField a c) x (basis k)) (basis i) =
      project c (derivative a k i x) := by
  let L : E4 →L[ℝ] ℝ := innerSL ℝ (basis i)
  have hEq : L ∘ scalarField a c = project c ∘ a i := by
    funext y
    exact (real_inner_comm (scalarField a c y) (basis i)).trans (scalarField_coord a c y i)
  have hl := L.hasFDerivAt.comp x
    (((scalarField_smooth ha c).differentiable (by simp)) x).hasFDerivAt
  have hr := (project c).hasFDerivAt.comp x (((ha i).differentiable (by simp)) x).hasFDerivAt
  have h := congrArg (fun f : E4 → ℝ => fderiv ℝ f x (basis k)) hEq
  rw [hl.fderiv, hr.fderiv] at h
  change inner ℝ (basis i) (fderiv ℝ (scalarField a c) x (basis k)) =
    project c (derivative a k i x) at h
  exact (real_inner_comm (basis i) (fderiv ℝ (scalarField a c) x (basis k))).trans h

private theorem integrable_on_ball_of_continuous {f : E4 → ℝ} (hf : Continuous f) :
    Integrable f ballVolume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 1)).mono_set
    Metric.ball_subset_closedBall

private def coordinateEnergy (c : Color) (g : E4 → V) : ℝ :=
  ∫ x, (project c (g x)) ^ 2 ∂ballVolume

private def normEnergy (g : E4 → V) : ℝ :=
  ∫ x, ‖g x‖ ^ 2 ∂ballVolume

private theorem coordinate_integrable (c : Color) {g : E4 → V} (hg : Continuous g) :
    Integrable (fun x => (project c (g x)) ^ 2) ballVolume :=
  integrable_on_ball_of_continuous (((project c).continuous.comp hg).pow 2)

private theorem integrated_parseval {g : E4 → V} (hg : Continuous g) :
    (∑ c : Color, coordinateEnergy c g) = normEnergy g := by
  unfold coordinateEnergy normEnergy
  rw [← integral_finsetSum Finset.univ (fun c _ => coordinate_integrable c hg)]
  exact integral_congr_ae (Eventually.of_forall fun x => (fiberBasis.sum_sq_inner_right (g x)))

private theorem integral_coordinate_sum {ι : Type} [Fintype ι] (c : Color)
    (g : ι → E4 → V) (hg : ∀ i, Continuous (g i)) :
    (∫ x, ∑ i, (project c (g i x)) ^ 2 ∂ballVolume) = ∑ i, coordinateEnergy c (g i) :=
  integral_finsetSum Finset.univ fun i _ => coordinate_integrable c (hg i)

private theorem integrate_coordinate_array (c : Color) (g : Direction → Direction → E4 → V)
    (hg : ∀ k i, Continuous (g k i)) :
    (∫ x, ∑ k : Direction, ∑ i : Direction, (project c (g k i x)) ^ 2 ∂ballVolume) =
      ∑ k : Direction, ∑ i : Direction, coordinateEnergy c (g k i) := by
  rw [integral_finsetSum Finset.univ (fun k _ =>
    integrable_finsetSum Finset.univ (fun i _ => coordinate_integrable c (hg k i)))]
  exact Finset.sum_congr rfl (fun k _ => integral_coordinate_sum c (g k) (hg k))

private theorem coordinate_bound {a : Direction → E4 → V}
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hNormal : ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Direction, x i • a i x) = 0) (c : Color) :
    (∑ i : Direction, coordinateEnergy c (a i)) +
        (∑ k : Direction, ∑ i : Direction, coordinateEnergy c (derivative a k i)) ≤
      (70 : ℝ) * ((1 / 2 : ℝ) *
        (∑ k : Direction, ∑ i : Direction, coordinateEnergy c (skew a k i)) +
        coordinateEnergy c (divergence a)) := by
  have hSmooth : ContDiff ℝ 2 (scalarField a c) :=
    (scalarField_smooth ha c).of_le (by simp)
  have hScalar :=
    (the_same_original_normal_zero_field_has_full_H1_div_curl_control
      Set.univ isOpen_univ (Set.subset_univ _) (scalarField a c) hSmooth.contDiffOn
      (scalarField_normal_zero hNormal c)).2.2
  have hNorm (x : E4) :
      ‖scalarField a c x‖ ^ 2 = ∑ i : Direction, (project c (a i x)) ^ 2 := by
    calc
      _ = ∑ i : Direction, (inner ℝ (scalarField a c x) (basis i)) ^ 2 := by
        simpa only [basis_eq] using
          ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_sq_inner_left (scalarField a c x)).symm
      _ = _ := by simp_rw [scalarField_coord]
  have hLeft (x : E4) :
      ‖scalarField a c x‖ ^ 2 +
        (∑ k : Direction, ∑ i : Direction,
          (inner ℝ (fderiv ℝ (scalarField a c) x (basis k)) (basis i)) ^ 2) =
      (∑ i : Direction, (project c (a i x)) ^ 2) +
        (∑ k : Direction, ∑ i : Direction, (project c (derivative a k i x)) ^ 2) := by
    simp_rw [hNorm, scalarField_derivative ha]
  have hRight (x : E4) :
      (1 / 2 : ℝ) * (∑ k : Direction, ∑ i : Direction,
        (inner ℝ (fderiv ℝ (scalarField a c) x (basis k)) (basis i) -
          inner ℝ (fderiv ℝ (scalarField a c) x (basis i)) (basis k)) ^ 2) +
        (∑ i : Direction, inner ℝ (fderiv ℝ (scalarField a c) x (basis i)) (basis i)) ^ 2 =
      (1 / 2 : ℝ) * (∑ k : Direction, ∑ i : Direction, (project c (skew a k i x)) ^ 2) +
        (project c (divergence a x)) ^ 2 := by
    simp_rw [scalarField_derivative ha]
    simp only [skew, divergence, map_sub, map_sum]
  change (∫ x, ‖scalarField a c x‖ ^ 2 +
      (∑ k : Direction, ∑ i : Direction,
        (inner ℝ (fderiv ℝ (scalarField a c) x (basis k)) (basis i)) ^ 2) ∂ballVolume) ≤
    (70 : ℝ) * (∫ x, (1 / 2 : ℝ) * (∑ k : Direction, ∑ i : Direction,
      (inner ℝ (fderiv ℝ (scalarField a c) x (basis k)) (basis i) -
        inner ℝ (fderiv ℝ (scalarField a c) x (basis i)) (basis k)) ^ 2) +
      (∑ i : Direction, inner ℝ (fderiv ℝ (scalarField a c) x (basis i)) (basis i)) ^ 2 ∂ballVolume)
    at hScalar
  simp_rw [hLeft, hRight] at hScalar
  have valueInt := integrable_finsetSum Finset.univ
    (fun i _ => coordinate_integrable c (ha i).continuous)
  have jetInt := integrable_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ (fun i _ => coordinate_integrable c (derivative_continuous ha k i))
  have skewInt := integrable_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ (fun i _ => coordinate_integrable c (skew_continuous ha k i))
  rw [integral_add valueInt jetInt, integral_add (skewInt.const_mul (1 / 2 : ℝ))
      (coordinate_integrable c (divergence_continuous ha)),
    integral_const_mul, integral_coordinate_sum c a (fun i => (ha i).continuous),
    integrate_coordinate_array c (derivative a) (derivative_continuous ha),
    integrate_coordinate_array c (skew a) (skew_continuous ha)] at hScalar
  exact hScalar

private theorem sum_integrated_parseval {ι : Type} [Fintype ι]
    (g : ι → E4 → V) (hg : ∀ i, Continuous (g i)) :
    (∑ c : Color, ∑ i, coordinateEnergy c (g i)) = ∑ i, normEnergy (g i) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => integrated_parseval (hg i))

private theorem sum_array_parseval (g : Direction → Direction → E4 → V)
    (hg : ∀ k i, Continuous (g k i)) :
    (∑ c : Color, ∑ k : Direction, ∑ i : Direction, coordinateEnergy c (g k i)) =
      ∑ k : Direction, ∑ i : Direction, normEnergy (g k i) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => sum_integrated_parseval (g k) (hg k))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem norm_energy_of_rep (v : H) {g : E4 → V}
    (h : (fun x : E4 => v x) =ᵐ[ballVolume] g) :
    ‖v‖ ^ 2 = normEnergy g := by
  calc
    ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
    _ = ∫ x : E4, inner ℝ (v x) (v x) ∂ballVolume :=
      L2.inner_def (𝕜 := ℝ) (α := E4) (E := V) (μ := ballVolume) v v
    _ = normEnergy g := integral_congr_ae (h.mono fun x hx =>
      (real_inner_self_eq_norm_sq (v x)).trans (congrArg (fun z : V => ‖z‖ ^ 2) hx))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem the_same_smooth_normal_zero_adjoint_ball_field_has_its_actual_div_curl_bound :
    ExpectedActualAdjointH1Smooth := by
  intro u J a h
  obtain ⟨hValue, hJet, hNormal⟩ := h
  have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i => (hValue i).1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Color))
    (fun c _ => coordinate_bound ha hNormal c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_integrated_parseval a (fun i => (ha i).continuous),
    sum_array_parseval (derivative a) (derivative_continuous ha),
    sum_array_parseval (skew a) (skew_continuous ha),
    integrated_parseval (divergence_continuous ha)] at hsum
  have huv (i : Direction) : ‖u i‖ ^ 2 = normEnergy (a i) :=
    norm_energy_of_rep _ (hValue i).2.2
  have hJv (k i : Direction) : ‖J k i‖ ^ 2 = normEnergy (derivative a k i) :=
    norm_energy_of_rep _ (hJet k i)
  have hC (k i : Direction) : ‖J k i - J i k‖ ^ 2 = normEnergy (skew a k i) :=
    norm_energy_of_rep _ ((Lp.coeFn_sub (J k i) (J i k)).trans ((hJet k i).sub (hJet i k)))
  have hDiv : ‖∑ i : Direction, J i i‖ ^ 2 = normEnergy (divergence a) := by
    apply norm_energy_of_rep
    have hRows : ∀ᵐ x ∂ballVolume, ∀ i : Direction, J i i x = derivative a i i x :=
      ae_all_iff.2 (fun i => hJet i i)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Direction => J i i), hRows] with x hx hDx
    exact hx.trans (Finset.sum_congr rfl fun i _ => hDx i)
  unfold divCurlBound
  simp_rw [huv, hJv, hC, hDiv]
  exact hsum

private theorem jet_slot_continuous (k i : Direction) : Continuous (fun J : Jets => J k i) := by
  have hk : Continuous (fun J : Jets => J k) := continuous_apply k
  have hi : Continuous (fun v : Values => v i) := continuous_apply i
  exact hi.comp hk

private theorem norm_sq_continuous : Continuous (fun v : H => ‖v‖ ^ 2) := by
  have h : Continuous (fun v : H => ‖v‖) := continuous_norm (E := H)
  exact h.pow 2

private theorem left_energy_continuous :
    Continuous (fun p : Values × Jets =>
      (∑ i : Direction, ‖p.1 i‖ ^ 2) + (∑ k : Direction, ∑ i : Direction, ‖p.2 k i‖ ^ 2)) := by
  have hVal (i : Direction) : Continuous (fun p : Values × Jets => p.1 i) :=
    (show Continuous (fun v : Values => v i) from continuous_apply i).comp continuous_fst
  have hJet (k i : Direction) : Continuous (fun p : Values × Jets => p.2 k i) :=
    (jet_slot_continuous k i).comp continuous_snd
  exact (continuous_finsetSum Finset.univ fun i _ => norm_sq_continuous.comp (hVal i)).add
    (continuous_finsetSum Finset.univ fun k _ => continuous_finsetSum Finset.univ fun i _ =>
      norm_sq_continuous.comp (hJet k i))

private theorem right_energy_continuous :
    Continuous (fun J : Jets => (70 : ℝ) * ((1 / 2 : ℝ) *
      (∑ k : Direction, ∑ i : Direction, ‖J k i - J i k‖ ^ 2) + ‖∑ i : Direction, J i i‖ ^ 2)) := by
  have hCurl : Continuous (fun J : Jets =>
      ∑ k : Direction, ∑ i : Direction, ‖J k i - J i k‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun k _ => continuous_finsetSum Finset.univ fun i _ =>
      norm_sq_continuous.comp ((jet_slot_continuous k i).sub (jet_slot_continuous i k))
  have hDiv : Continuous (fun J : Jets => ∑ i : Direction, J i i) :=
    continuous_finsetSum Finset.univ fun i _ => jet_slot_continuous i i
  exact (((hCurl.const_mul (1 / 2 : ℝ)).add (norm_sq_continuous.comp hDiv)).const_mul 70)

theorem the_same_normal_zero_h1_bound_passes_to_its_actual_strong_graph_limit :
    ExpectedActualAdjointH1StrongLimit := by
  intro u J uₙ Jₙ aₙ hRep hu hJ
  exact le_of_tendsto_of_tendsto
    (left_energy_continuous.tendsto (u, J) |>.comp (hu.prodMk_nhds hJ))
    (right_energy_continuous.tendsto J |>.comp hJ)
    (Eventually.of_forall (fun n =>
      the_same_smooth_normal_zero_adjoint_ball_field_has_its_actual_div_curl_bound
        (uₙ n) (Jₙ n) (aₙ n) (hRep n)))

#print axioms the_same_smooth_normal_zero_adjoint_ball_field_has_its_actual_div_curl_bound
#print axioms the_same_normal_zero_h1_bound_passes_to_its_actual_strong_graph_limit


end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroAdjointBallHasItsActualH1Control
