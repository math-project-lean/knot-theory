import KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateConnection
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-! The literal original cone volume density differentiated in the SAME
original complement coordinate directions. Actual LC metric compatibility
and the determinant differential supply the identity; no volume-divergence
normal form is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateDensity
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryCoordinateConnection

private def detRows : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin 3 → ℝ) ℝ :=
  { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }

private theorem detRows_mul (A C : Matrix (Fin 3) (Fin 3) ℝ) :
    detRows.linearDeriv A (C*A) = A.det * Matrix.trace C := by
  rw [detRows.linearDeriv_apply]
  calc
    (∑ k : Fin 3, (A.updateRow k ((C*A) k)).det) = ∑ k : Fin 3, C k k * A.det := by
      apply Finset.sum_congr rfl
      intro k _
      have hr : (C*A) k = ∑ l : Fin 3, C k l • A l := by
        ext j
        simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [hr,Matrix.det_updateRow_sum,smul_eq_mul]
    _ = _ := by
      change (∑ k : Fin 3, C k k * A.det) = A.det * ∑ k : Fin 3, C k k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem detRows_trace (A H : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A.det) :
    detRows.linearDeriv A H = A.det * Matrix.trace (H*A⁻¹) := by
  have hfactor : (H*A⁻¹)*A = H := by
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul A hA,Matrix.mul_one]
  rw [← hfactor,detRows_mul]
  rw [hfactor]

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
include hnu

theorem actualBoundaryCoordinateGram_det_pos (p : Complement K) :
    0 < (patchedConeCoordinateGram K nu z₀ p).det := by
  have h := nativeConeCoordinateDensity_pos K hnu z₀ p
  rw [nativeConeCoordinateDensity_eq_sqrt_det] at h
  exact Real.sqrt_pos.mp h

/-- The determinant of the actual original coordinate Gram matrix has
its actual trace-connection derivative. -/
theorem actualBoundaryCoordinateGram_det_derivative (p : Complement K) (i : Fin 3) :
    mvfderiv (𝓡 3) (fun q => (patchedConeCoordinateGram K nu z₀ q).det) p
      (actualBoundaryCoordinateField K z₀ i p) =
      2 * (patchedConeCoordinateGram K nu z₀ p).det *
        ∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i k := by
  letI : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedSpace
  let B := patchedConeCoordinateGram K nu z₀
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    fun r s => actualBoundaryCoordinateChristoffel K hnu z₀ p r i s
  let v := actualBoundaryCoordinateField K z₀ i p
  have hB : MDifferentiableAt (𝓡 3) 𝓘(ℝ,Matrix (Fin 3) (Fin 3) ℝ) B p :=
    (contMDiffAt_pi_space.mpr (fun r => contMDiffAt_pi_space.mpr
      (fun s => actualBoundaryCoordinateGram_contMDiff K z₀ r s p))).mdifferentiableAt (by simp)
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ,Matrix (Fin 3) (Fin 3) ℝ) B p v
  have hentry (r s : Fin 3) : H r s =
      mvfderiv (𝓡 3) (fun q => B q r s) p v := by
    let P : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj s : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj r : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ))
    have hh := mvfderiv_comp_apply p P.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hB v
    simp only [mvfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hh
    exact hh.symm
  have hH : H = Cᵀ * B p + B p * C := by
    ext r s
    rw [hentry,actualBoundaryCoordinateGram_derivative K hnu z₀ p i r s]
    rfl
  have hu : IsUnit (B p).det :=
    isUnit_iff_ne_zero.mpr (actualBoundaryCoordinateGram_det_pos K hnu z₀ p).ne'
  have htrace : Matrix.trace ((Cᵀ * B p + B p * C) * (B p)⁻¹) = 2 * Matrix.trace C := by
    have hleft : Cᵀ * B p * (B p)⁻¹ = Cᵀ := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv (B p) hu,Matrix.mul_one]
    have hright : Matrix.trace (B p * C * (B p)⁻¹) = Matrix.trace C := by
      rw [Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul (B p) hu,Matrix.one_mul]
    rw [Matrix.add_mul,Matrix.trace_add,hleft,hright,Matrix.trace_transpose]
    ring
  have hdet := mvfderiv_comp_apply p
    (detRows.hasFDerivAt (B p)).hasMFDerivAt.mdifferentiableAt hB v
  simp only [mvfderiv_eq_fderiv,(detRows.hasFDerivAt (B p)).fderiv] at hdet
  change mvfderiv (𝓡 3) (fun q => (B q).det) p v = _
  calc
    _ = detRows.linearDeriv (B p) H := hdet
    _ = (B p).det * Matrix.trace (H * (B p)⁻¹) := detRows_trace _ _ hu
    _ = (B p).det * (2 * Matrix.trace C) := by rw [hH,htrace]
    _ = _ := by
      change (B p).det * (2 * Matrix.trace C) = 2 * (B p).det * Matrix.trace C
      ring

/-- The original density is differentiated directly, using its original
sqrt-det identity and positivity. -/
theorem actualBoundaryCoordinateDensity_derivative (p : Complement K) (i : Fin 3) :
    mvfderiv (𝓡 3) (nativeConeCoordinateDensity K nu z₀) p
      (actualBoundaryCoordinateField K z₀ i p) =
      nativeConeCoordinateDensity K nu z₀ p *
        ∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i k := by
  let rho := nativeConeCoordinateDensity K nu z₀
  let B := patchedConeCoordinateGram K nu z₀
  let v := actualBoundaryCoordinateField K z₀ i p
  have hsq (q : Complement K) : rho q * rho q = (B q).det := by
    change nativeConeCoordinateDensity K nu z₀ q * nativeConeCoordinateDensity K nu z₀ q = _
    rw [nativeConeCoordinateDensity_eq_sqrt_det]
    simpa only [pow_two] using Real.sq_sqrt (actualBoundaryCoordinateGram_det_pos K hnu z₀ q).le
  have hf : (fun q => rho q * rho q) = (fun q => (B q).det) := funext hsq
  have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) rho p :=
    (nativeConeCoordinateDensity_contMDiff K hnu z₀ p).mdifferentiableAt (by simp)
  have hd := congrArg (fun f : Complement K → ℝ => mvfderiv (𝓡 3) f p v) hf
  change mvfderiv (𝓡 3) (rho*rho) p v = mvfderiv (𝓡 3) (fun q => (B q).det) p v at hd
  rw [mvfderiv_mul hr hr] at hd
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hd
  rw [actualBoundaryCoordinateGram_det_derivative K hnu z₀ p i,← hsq p] at hd
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (nativeConeCoordinateDensity_pos K hnu z₀ p).ne')
  change (2 * rho p) * mvfderiv (𝓡 3) rho p v =
    (2 * rho p) * (rho p * ∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i k)
  nlinarith [hd]

#print axioms actualBoundaryCoordinateGram_det_derivative
#print axioms actualBoundaryCoordinateDensity_derivative
end KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateDensity
end
