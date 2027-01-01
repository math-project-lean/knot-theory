import KnotHolonomy.ContractRevision20261020.NativeTensorEnergyDifferential
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorFirstBound

/-!
Kato's inequality for every rank of the SAME original tensor and its SAME
native first tensor derivative. Scalar regularization is bounded by the
original tensor norm and its entire metric gradient is bounded by the
original first-jet energy, uniformly in the regularization parameter.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates

theorem nativeFiniteTensorPairing_sq_le {I W : Type*} [Fintype I]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a b : I → W) :
    (∑ i : I, ⟪a i,b i⟫_ℝ)^2 ≤ (∑ i : I, ‖a i‖^2) * (∑ i : I, ‖b i‖^2) := by
  have h : |∑ i : I, ⟪a i,b i⟫_ℝ| ≤ ∑ i : I, ‖a i‖ * ‖b i‖ := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => abs_real_inner_le_norm (a i) (b i)))
  have hs := (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr h
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I => ‖a i‖) (fun i : I => ‖b i‖)
  have hs' : (∑ i : I, ⟪a i,b i⟫_ℝ)^2 ≤ (∑ i : I, ‖a i‖ * ‖b i‖)^2 := by
    simpa only [sq_abs] using hs
  exact hs'.trans hc

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The exact derivative of the regularized intrinsic tensor norm, for
the original scalar norm and original native tensor derivative. -/
theorem nativeTensorRegularizedNorm_derivative {p : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (nativeTensorRegularizedNorm E J g basis epsilon T) q v =
        nativeTensorDerivativePair g q (T q)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT q) v /
            Real.sqrt (epsilon^2 + ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖^2) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT q v
  let energy : ASDGeometry.Complement G → ℝ := fun x =>
    ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖^2
  have hn : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) energy q :=
    ((nativeAdjointTensorEnergy_contMDiff E J g basis T hT) q).mdifferentiableAt (by simp)
  let N : ASDGeometry.Complement G → ℝ := fun x => epsilon^2 + energy x
  have hN : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) N q := mdifferentiableAt_const.add hn
  have hp : 0 < N q := by dsimp only [N,energy]; positivity
  have hsqrt := Real.hasDerivAt_sqrt hp.ne'
  have hrho : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (Real.sqrt ∘ N) q :=
    hsqrt.differentiableAt.mdifferentiableAt.comp q hN
  let P := nativeTensorDerivativePair g q (T q)
    (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT q)
  have hNd : mvfderiv (𝓡 4) N q v = 2 * P v := by
    change mvfderiv (𝓡 4) (fun x => epsilon^2+energy x) q v = _
    rw [mvfderiv_fun_add mdifferentiableAt_const hn,mvfderiv_const]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,zero_add]
    exact nativeAdjointTensorEnergy_mvfderiv E J g basis Aref Dref T hT q v
  change mvfderiv (𝓡 4) (fun x => (Real.sqrt ∘ N) x - epsilon) q v = _
  rw [mvfderiv_fun_sub hrho mdifferentiableAt_const,mvfderiv_const]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,sub_zero]
  rw [mvfderiv_comp q hsqrt.differentiableAt.mdifferentiableAt hN]
  change mvfderiv 𝓘(ℝ,ℝ) Real.sqrt (N q) (mvfderiv (𝓡 4) N q v) = _
  rw [mvfderiv_eq_fderiv,hsqrt.hasFDerivAt.fderiv,hNd]
  change (2 * P v) * (1 / (2 * Real.sqrt (N q))) = P v / Real.sqrt (N q)
  have hroot : Real.sqrt (N q) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hroot]

/-- Pointwise squared Kato inequality in every actual tangent direction.
The right side contains the actual first tensor with that SAME direction. -/
theorem nativeTensorRegularizedNorm_kato_sq {p : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      (mvfderiv (𝓡 4) (nativeTensorRegularizedNorm E J g basis epsilon T) q v)^2 ≤
        ∑ index : Fin p → Fin 4,
          ‖nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT q
            (Fin.cons v (fun j => metricFrame g q (index j)))‖^2 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT q v
  let DT := nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT
  let B : ℝ := ∑ index : Fin p → Fin 4,
    ‖DT q (Fin.cons v (fun j => metricFrame g q (index j)))‖^2
  let N : ℝ := ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpair : (nativeTensorDerivativePair g q (T q) (DT q) v)^2 ≤ B * N^2 := by
    have h := nativeFiniteTensorPairing_sq_le
      (fun index : Fin p → Fin 4 => DT q (Fin.cons v (fun j => metricFrame g q (index j))))
      (fun index : Fin p → Fin 4 => T q (fun j => metricFrame g q (index j)))
    change (nativeTensorDerivativePair g q (T q) (DT q) v)^2 ≤ B *
      (∑ index : Fin p → Fin 4, ‖T q (fun j => metricFrame g q (index j))‖^2) at h
    simpa only [N,actualWeightedTensor_norm_sq] using h
  rw [nativeTensorRegularizedNorm_derivative E J g basis Aref Dref epsilon hepsilon T hT q v,div_pow]
  have hroot : 0 < Real.sqrt (epsilon^2+N^2) := Real.sqrt_pos.mpr (by positivity)
  change (nativeTensorDerivativePair g q (T q) (DT q) v)^2 /
    (Real.sqrt (epsilon^2+N^2))^2 ≤ B
  apply (div_le_iff₀ (pow_pos hroot 2)).mpr
  rw [Real.sq_sqrt (by positivity : 0 ≤ epsilon^2+N^2)]
  exact hpair.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg epsilon)) hB)

/-- The full metric gradient of the original scalar regularization is
controlled by the SAME original first-jet norm, with constant one in every
rank and uniformly for every positive regularization parameter. -/
theorem nativeTensorRegularizedNorm_metric_gradient_sq_bound {p : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      (∑ i : Fin 4, (mvfderiv (𝓡 4) (nativeTensorRegularizedNorm E J g basis epsilon T) q
        (metricFrame g q i))^2) ≤
      ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT) q‖^2 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT q
  rw [nativeWeightedTensor_firstSlot_norm_sq ASDAdjoint.AdjointModel g basis]
  apply Finset.sum_le_sum
  intro i _
  exact nativeTensorRegularizedNorm_kato_sq E J g basis Aref Dref epsilon hepsilon T hT q
    (metricFrame g q i)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
