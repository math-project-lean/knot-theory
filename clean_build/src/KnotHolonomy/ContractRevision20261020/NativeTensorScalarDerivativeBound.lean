import KnotHolonomy.ContractRevision20261020.NativeTensorMultiplierCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Quantitative scalar multiplication on the literal native tensor
derivative. Both Leibniz terms are retained, and all norms are the original
metric coefficient norms. Powers use the actual scalar manifold derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeTensorScalarDerivativeBound
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorMultiplierCalculus

theorem nativeScalarDerivative_frame_sum_bound {I D W : Type*} [Fintype I] [Fintype D]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : ℝ) (ds : D → ℝ) (a : I → W) (da : D → I → W) :
    (∑ d : D, ∑ i : I, ‖s • da d i + ds d • a i‖^2) ≤
      2 * s^2 * (∑ d : D, ∑ i : I, ‖da d i‖^2) +
        2 * (∑ d : D, (ds d)^2) * (∑ i : I, ‖a i‖^2) := by
  have hp (d : D) (i : I) : ‖s • da d i + ds d • a i‖^2 ≤
      2 * s^2 * ‖da d i‖^2 + 2 * (ds d)^2 * ‖a i‖^2 := by
    have ht := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (s • da d i) (ds d • a i))
    have h : ‖s • da d i + ds d • a i‖^2 ≤
        2 * ‖s • da d i‖^2 + 2 * ‖ds d • a i‖^2 := by
      nlinarith [sq_nonneg (‖s • da d i‖-‖ds d • a i‖)]
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] using h
  calc
    _ ≤ ∑ d : D, ∑ i : I,
        (2 * s^2 * ‖da d i‖^2 + 2 * (ds d)^2 * ‖a i‖^2) :=
      Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun i _ => hp d i))
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeScalarMvfderiv_pow (phi : M → ℝ) (q : M) (m : ℕ)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ,ℝ) phi q) (v : TangentSpace (𝓡 n) q) :
    mvfderiv (𝓡 n) (fun x => phi x ^ m) q v =
      (m : ℝ) * phi q ^ (m-1) * mvfderiv (𝓡 n) phi q v := by
  have hp := hasDerivAt_pow m (phi q)
  change mvfderiv (𝓡 n) ((fun s : ℝ => s ^ m) ∘ phi) q v = _
  rw [mvfderiv_comp q hp.differentiableAt.mdifferentiableAt hphi]
  change mvfderiv 𝓘(ℝ,ℝ) (fun s : ℝ => s ^ m) (phi q)
    (mvfderiv (𝓡 n) phi q v) = _
  rw [mvfderiv_eq_fderiv,hp.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 n) phi q v * ((m : ℝ) * phi q ^ (m-1)) = _
  ring

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 n) F V)

theorem nativeCovariantScalarTensor_norm_sq_bound {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (phi : M → ℝ) (hphi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ phi) (q : M) :
    ‖weightedTensor F g basis (fun _ => 1)
      (nativeCovariantTensor F g A (fun x => phi x • T x)
        (smoothTensor_smul F T hT phi hphi)) q‖^2 ≤
      2 * (phi q)^2 * ‖weightedTensor F g basis (fun _ => 1)
        (nativeCovariantTensor F g A T hT) q‖^2 +
      2 * (∑ i : Fin n, (mvfderiv (𝓡 n) phi q (metricFrame g q i))^2) *
        ‖weightedTensor F g basis (fun _ => 1) T q‖^2 := by
  rw [nativeWeightedTensor_firstSlot_norm_sq F g basis,
    nativeWeightedTensor_firstSlot_norm_sq F g basis,actualWeightedTensor_norm_sq F g basis]
  simp_rw [nativeCovariantTensor_scalar_apply F g A T hT phi hphi]
  simpa only [Fin.cons_zero,Fin.cons_succ] using nativeScalarDerivative_frame_sum_bound
    (phi q) (fun i : Fin n => mvfderiv (𝓡 n) phi q (metricFrame g q i))
    (fun index : Fin p → Fin n => T q (fun j => metricFrame g q (index j)))
    (fun i : Fin n => fun index : Fin p → Fin n =>
      nativeCovariantTensor F g A T hT q
        (Fin.cons (metricFrame g q i) (fun j => metricFrame g q (index j))))

end KnotHolonomy.ContractRevision20261020.NativeTensorScalarDerivativeBound
