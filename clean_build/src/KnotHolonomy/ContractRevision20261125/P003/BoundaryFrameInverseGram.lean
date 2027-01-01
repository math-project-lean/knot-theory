import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! Every actual orthonormal frame contracts to the inverse of the same
metric Gram. This finite-dimensional algebra is used to read the original
physical frame norm in the smooth full-chart metric coordinates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Matrix
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFrameInverseGram
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open NativeFiniteJets

variable {d : ℕ}

theorem metric_pairing_expansion (g : NativeE d →L[ℝ] NativeE d →L[ℝ] ℝ)
    (v w : NativeE d) :
    g v w = ∑ i : Fin d, ∑ j : Fin d,
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr v i *
        metricGram (EuclideanSpace.basisFun (Fin d) ℝ).toBasis g i j *
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr w j := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  calc
    g v w = g (∑ i, b.repr v i • b i) (∑ j, b.repr w j • b j) := by
      rw [b.sum_repr,b.sum_repr]
    _ = _ := by
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change b.repr w j * (b.repr v i * g (b i) (b j)) = _
      dsimp [metricGram,b]
      ring

theorem frame_matrix_orthogonal (g : NativeE d →L[ℝ] NativeE d →L[ℝ] ℝ)
    (e : Fin d → NativeE d)
    (horth : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) :
    (Matrix.of (orderedFrameCoordinates e))ᵀ *
      metricGram (EuclideanSpace.basisFun (Fin d) ℝ).toBasis g *
      Matrix.of (orderedFrameCoordinates e) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rw [← horth i j,metric_pairing_expansion]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul,orderedFrameCoordinates]
  rw [Finset.sum_comm]

theorem frame_inverseGram (g : NativeE d →L[ℝ] NativeE d →L[ℝ] ℝ)
    (e : Fin d → NativeE d)
    (horth : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (j k : Fin d) :
    (∑ s : Fin d, orderedFrameCoordinates e j s * orderedFrameCoordinates e k s) =
      (metricGram (EuclideanSpace.basisFun (Fin d) ℝ).toBasis g)⁻¹ j k := by
  let R : Matrix (Fin d) (Fin d) ℝ := orderedFrameCoordinates e
  let G := metricGram (EuclideanSpace.basisFun (Fin d) ℝ).toBasis g
  have hmat : Rᵀ * G * R = 1 := frame_matrix_orthogonal g e horth
  have hdet := congrArg Matrix.det hmat
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hdet
  have hR : R.det ≠ 0 := by
    intro h
    rw [h,zero_mul,mul_zero] at hdet
    exact zero_ne_one hdet
  have hunit : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hR
  have hright : G * (R * Rᵀ) = 1 := by
    calc
      G * (R * Rᵀ) = ((Rᵀ)⁻¹ * Rᵀ) * G * (R * Rᵀ) := by
        rw [Matrix.nonsing_inv_mul _ hunit,one_mul]
      _ = (Rᵀ)⁻¹ * (Rᵀ * G * R) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmat,mul_one,Matrix.nonsing_inv_mul _ hunit]
  have hinv : G⁻¹ = R * Rᵀ := Matrix.inv_eq_right_inv hright
  have h := congrArg (fun Q : Matrix (Fin d) (Fin d) ℝ => Q j k) hinv
  simpa only [Matrix.mul_apply,Matrix.transpose_apply] using h.symm

#print axioms frame_inverseGram
end KnotHolonomy.ContractRevision20261125.P003.BoundaryFrameInverseGram
