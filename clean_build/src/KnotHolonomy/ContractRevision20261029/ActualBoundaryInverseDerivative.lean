import KnotHolonomy.ContractRevision20261029.ActualBoundaryRaisedCoordinates
import KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateDensity

/-! The derivative of the SAME original inverse coordinate metric.
Its smoothness comes from the original sharp operation, and its derivative
from differentiating the proved exact inverse identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryInverseDerivative
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates ActualBoundaryCoordinateDensity

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

theorem actualBoundary_mvfderiv_sum (p : Complement K)
    (f : Fin 3 → Complement K → ℝ)
    (hf : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (f k) p)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => ∑ k : Fin 3, f k q) p v =
      ∑ k : Fin 3, mvfderiv (𝓡 3) (f k) p v := by
  have hs : (fun q => ∑ k : Fin 3, f k q) = f 0 + f 1 + f 2 := by
    funext q
    simp only [Fin.sum_univ_three,Pi.add_apply]
  rw [hs,Fin.sum_univ_three,mvfderiv_add ((hf 0).add (hf 1)) (hf 2),
    mvfderiv_add (hf 0) (hf 1)]
  rfl

include hnu in

/-- Differentiation of the original Gram times original raised-coordinate
matrix. All the functions are actual native smooth fields. -/
theorem actualBoundaryInverse_product_derivative (p : Complement K) (i j : Fin 3)
    (v : TangentSpace (𝓡 3) p) :
    (∑ k : Fin 3,
      mvfderiv (𝓡 3) (fun q => patchedConeCoordinateGram K nu z₀ q i k) p v *
        actualBoundaryRaisedGram K nu z₀ p k j) +
    (∑ k : Fin 3, patchedConeCoordinateGram K nu z₀ p i k *
      mvfderiv (𝓡 3) (fun q => actualBoundaryRaisedGram K nu z₀ q k j) p v) = 0 := by
  let B := patchedConeCoordinateGram K nu z₀
  let H := actualBoundaryRaisedGram K nu z₀
  have hB (r s : Fin 3) := (actualBoundaryCoordinateGram_contMDiff K (nu := nu) z₀ r s p).mdifferentiableAt (by simp)
  have hH (r s : Fin 3) := (actualBoundaryRaisedGram_contMDiff K nu z₀ hnu r s p).mdifferentiableAt (by simp)
  have he : (fun q => ∑ k : Fin 3, B q i k * H q k j) =
      (fun _ : Complement K => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    funext q
    exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j)
      (actualBoundaryRaisedGram_right_inverse K nu z₀ hnu q)
  have hd : mvfderiv (𝓡 3) (fun q => ∑ k : Fin 3, B q i k * H q k j) p v = 0 := by
    rw [he,mvfderiv_const]
    rfl
  rw [actualBoundary_mvfderiv_sum K p (fun k q => B q i k * H q k j)
    (fun k => (hB i k).mul (hH k j)) v] at hd
  have hterm (k : Fin 3) :
      mvfderiv (𝓡 3) (fun q => B q i k * H q k j) p v =
        mvfderiv (𝓡 3) (fun q => B q i k) p v * H p k j +
          B p i k * mvfderiv (𝓡 3) (fun q => H q k j) p v := by
    have hh := congrArg (fun A : TangentSpace (𝓡 3) p →L[ℝ] ℝ => A v)
      (mvfderiv_mul (hB i k) (hH k j))
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hh
    exact hh.trans (by ring)
  simp only [hterm,Finset.sum_add_distrib] at hd
  exact hd

/-- The actual inverse Gram derivative has exactly the two original
connection terms. No Christoffel or regularity premise is added. -/
theorem actualBoundaryInverse_derivative (p : Complement K) (direction i j : Fin 3) :
    mvfderiv (𝓡 3) (fun q => actualBoundaryRaisedGram K nu z₀ q i j) p
      (actualBoundaryCoordinateField K z₀ direction p) =
      -(∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p i direction k *
        actualBoundaryRaisedGram K nu z₀ p k j) -
      ∑ k : Fin 3, actualBoundaryRaisedGram K nu z₀ p i k *
        actualBoundaryCoordinateChristoffel K hnu z₀ p j direction k := by
  let B := patchedConeCoordinateGram K nu z₀ p
  let H := actualBoundaryRaisedGram K nu z₀ p
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    fun r s => actualBoundaryCoordinateChristoffel K hnu z₀ p r direction s
  let v := actualBoundaryCoordinateField K z₀ direction p
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun r s =>
    mvfderiv (𝓡 3) (fun q => patchedConeCoordinateGram K nu z₀ q r s) p v
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun r s =>
    mvfderiv (𝓡 3) (fun q => actualBoundaryRaisedGram K nu z₀ q r s) p v
  have hBH : B*H = 1 := actualBoundaryRaisedGram_right_inverse K nu z₀ hnu p
  have hHB : H*B = 1 := mul_eq_one_comm.mp hBH
  have hprod : A*H + B*D = 0 := by
    ext r s
    exact actualBoundaryInverse_product_derivative K hnu z₀ p r s v
  have hA : A = Cᵀ*B + B*C := by
    ext r s
    exact actualBoundaryCoordinateGram_derivative K hnu z₀ p direction r s
  have hzero : H*A*H + D = 0 := by
    calc
      _ = H*(A*H+B*D) := by
        rw [Matrix.mul_add,← Matrix.mul_assoc H B D,hHB,Matrix.one_mul,Matrix.mul_assoc]
      _ = 0 := by rw [hprod,Matrix.mul_zero]
  have hD : D = -(H*A*H) := by
    calc
      D = (H*A*H+D)-H*A*H := by abel
      _ = _ := by rw [hzero,zero_sub]
  have hcontract : H*(Cᵀ*B+B*C)*H = H*Cᵀ+C*H := by
    rw [Matrix.mul_add,Matrix.add_mul]
    congr 1
    · calc
        H*(Cᵀ*B)*H = H*Cᵀ*(B*H) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBH,Matrix.mul_one]
    · calc
        H*(B*C)*H = (H*B)*(C*H) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hHB,Matrix.one_mul]
  rw [hA,hcontract] at hD
  have hentry := congrArg (fun R : Matrix (Fin 3) (Fin 3) ℝ => R i j) hD
  change D i j = _
  rw [hentry]
  simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,H,C]
  ring

#print axioms actualBoundaryInverse_product_derivative
#print axioms actualBoundaryInverse_derivative
end KnotHolonomy.ContractRevision20261029.ActualBoundaryInverseDerivative
end
