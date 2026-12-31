import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianFirstOrderExpansion
import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing

/-! Full first-order expression of the original native Hessian in the actual
physical frame and in the genuine single complement coordinate chart. All
principal and zeroth-order matrices are derived from the original operator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle Module
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SU2HilbertTrace
open SphereIntegration GaugeGeometry ManifoldConnections SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The literal three-coordinate expansion of the physical Clifford action. -/
theorem nativeCliffordVector_eq_sum (xi : Spatial) (v : RealForm) :
    cliffordVector xi v = ∑ j : Fin 3, xi j •
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) v := by
  ext i
  fin_cases i <;>
    simp [clifford_apply, cliffordVector, Fin.sum_univ_three,
      EuclideanSpace.basisFun_apply] <;> module

/-- Contraction of an actual finite physical basis against the three genuine
derivative values, without choosing new norms or changing physical carriers. -/
theorem nativeClifford_basis_contraction {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ RealForm) (q : Fin 3 → RealForm) :
    (∑ i, cliffordVector (WithLp.toLp 2 (fun j => b.coord i (q j))) (b i)) =
      ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (q j) := by
  classical
  simp_rw [nativeCliffordVector_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i, b.coord i (q j) • clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (b i)) = _
  have h := congrArg (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)) (b.sum_repr (q j))
  simpa only [map_sum, map_smul, Basis.coord_apply] using h

/-- The entire original smooth Hessian, exactly expressed by the derivatives
of its actual physical coefficient function in the actual patched cone frame. -/
theorem nativeHessian_physical_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p =
      (∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (mvfderiv (𝓡 3) (fieldCoordinates K nu z₀ (smoothNativeField K u)) p
          (patchedConeFrame K nu z₀ p j))) +
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p) := by
  classical
  let b := Module.finBasis ℝ RealForm
  let F := fieldCoordinates K nu z₀ (smoothNativeField K u)
  have hz := congrArg (nativeHessianZerothCoefficient K hnu z₀ A hA hreg p)
    (b.sum_repr (F p))
  simp only [map_sum, map_smul] at hz
  change (∑ i, nativeBasisScalar K nu z₀ b u i p •
    nativeHessianZerothCoefficient K hnu z₀ A hA hreg p (b i)) =
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p (F p) at hz
  have hp : (∑ i, cliffordVector (patchedConeCovectorL2Coordinates K nu z₀ p
      (mvfderiv (𝓡 3) (nativeBasisScalar K nu z₀ b u i) p)) (b i)) =
      ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (mvfderiv (𝓡 3) F p (patchedConeFrame K nu z₀ p j)) := by
    calc
      _ = ∑ i, cliffordVector (WithLp.toLp 2 (fun j =>
          b.coord i (mvfderiv (𝓡 3) F p (patchedConeFrame K nu z₀ p j)))) (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        ext j
        exact nativeBasisScalar_mvfderiv K hnu z₀ b u i p (patchedConeFrame K nu z₀ p j)
      _ = _ := nativeClifford_basis_contraction b _
  rw [nativeHessian_basis_coordinates K hnu z₀ A hA hreg b u p,
    Finset.sum_add_distrib, hz, hp, add_comm]

/-- Actual principal matrix multiplying the j-th true coordinate derivative.
It is the physical Clifford matrix contracted with the true coordinate frame
transition, not a separately assumed model operator. -/
def nativeHessianCoordinatePrincipal (K : Representative) (nu : ℝ) (z₀ : Circle)
    (j : Fin 3) (p : Complement K) : RealForm →L[ℝ] RealForm :=
  ∑ i : Fin 3, nativeCoordinateCovector K z₀ p j (patchedConeFrame K nu z₀ p i) •
    clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)

@[simp] theorem nativeHessianCoordinatePrincipal_apply (K : Representative)
    (nu : ℝ) (z₀ : Circle) (j : Fin 3) (p : Complement K) (v : RealForm) :
    nativeHessianCoordinatePrincipal K nu z₀ j p v =
      ∑ i : Fin 3, nativeCoordinateCovector K z₀ p j (patchedConeFrame K nu z₀ p i) •
        clifford (EuclideanSpace.basisFun (Fin 3) ℝ i) v := by
  simp only [nativeHessianCoordinatePrincipal, sum_apply, smul_apply]

theorem nativeHessianCoordinatePrincipal_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm →L[ℝ] RealForm) ∞
      (nativeHessianCoordinatePrincipal K nu z₀ j) := by
  apply ContMDiff.sum
  intro i _
  exact (nativeConeRaisedCoordinateCoefficient_contMDiff K hnu z₀ j i).smul contMDiff_const

/-- The full actual coordinate first-order formula on the original smooth
carrier, with both principal matrices and the original zeroth-order term. -/
theorem nativeHessian_coordinate_expression (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p =
      (∑ j : Fin 3, nativeHessianCoordinatePrincipal K nu z₀ j p
        (mvfderiv (𝓡 3) (fieldCoordinates K nu z₀ (smoothNativeField K u)) p
          (complementCoordinateFrame K z₀ p (Pi.single j 1)))) +
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p) := by
  let D := mvfderiv (𝓡 3) (fieldCoordinates K nu z₀ (smoothNativeField K u)) p
  have hd (i : Fin 3) : D (patchedConeFrame K nu z₀ p i) =
      ∑ j : Fin 3, nativeCoordinateCovector K z₀ p j (patchedConeFrame K nu z₀ p i) •
        D (complementCoordinateFrame K z₀ p (Pi.single j 1)) := by
    have h := congrArg D (nativeCoordinateFrame_expansion K z₀ p (patchedConeFrame K nu z₀ p i))
    simp only [map_sum, map_smul] at h
    exact h.symm
  rw [nativeHessian_physical_coordinates K hnu z₀ A hA hreg u p]
  congr 1
  change (∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (D (patchedConeFrame K nu z₀ p i))) = _
  simp only [hd, map_sum, map_smul, nativeHessianCoordinatePrincipal_apply]
  exact Finset.sum_comm

end KnotHolonomy.Dots.Development.FixedConeBridge
