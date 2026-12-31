import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularHardy
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHessianRows
import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialClifford

/-!
# Actual native polar Clifford rows and the moving-frame rotation

These identities start from the original smooth native Hessian and its proved
tube rows. They do not assert a second-order operator identity, integration by
parts, or an energy estimate. The angular form rotation is retained explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The infinitesimal rotation of the radial/angular covector pair. -/
def nativeAngularRotationVector (u : RealForm) : RealForm :=
  WithLp.toLp 2 ![0, 0, -u 3, u 2]

theorem nativeAngularRotationVector_add (u v : RealForm) :
    nativeAngularRotationVector (u + v) = nativeAngularRotationVector u + nativeAngularRotationVector v := by
  ext j
  fin_cases j <;> simp [nativeAngularRotationVector, add_comm]

theorem nativeAngularRotationVector_smul (c : ℝ) (u : RealForm) :
    nativeAngularRotationVector (c • u) = c • nativeAngularRotationVector u := by
  ext j
  fin_cases j <;> simp [nativeAngularRotationVector]

theorem nativeAngularRotationVector_norm_le (u : RealForm) :
    ‖nativeAngularRotationVector u‖ ≤ ‖u‖ := by
  have hj : ‖nativeAngularRotationVector u‖ ^ 2 = ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 := by
    simp [nativeAngularRotationVector, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, add_comm]
  have hu : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, add_assoc]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]

/-- A genuine continuous linear map on the unchanged physical four-slot Hilbert space. -/
def nativeAngularRotation : RealForm →L[ℝ] RealForm :=
  LinearMap.mkContinuous
    { toFun := nativeAngularRotationVector
      map_add' := nativeAngularRotationVector_add
      map_smul' := nativeAngularRotationVector_smul }
    1 (fun u => by
      change ‖nativeAngularRotationVector u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using nativeAngularRotationVector_norm_le u)

@[simp] theorem nativeAngularRotation_apply (u : RealForm) :
    nativeAngularRotation u = nativeAngularRotationVector u := rfl

theorem nativeAngularRotation_skew (u v : RealForm) :
    ⟪nativeAngularRotation u, v⟫_ℝ = -⟪u, nativeAngularRotation v⟫_ℝ := by
  simp [nativeAngularRotation_apply, nativeAngularRotationVector, PiLp.inner_apply,
    Fin.sum_univ_four]
  ring

/-- The actual existing signed Clifford map in one tube-frame direction. -/
def nativeCliffordAxis (j : Fin 3) : RealForm →L[ℝ] RealForm :=
  SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)

theorem nativeAngularRotation_clifford_longitude (u : RealForm) :
    nativeAngularRotation (nativeCliffordAxis 0 u) = nativeCliffordAxis 0 (nativeAngularRotation u) := by
  ext j
  fin_cases j <;> simp [nativeCliffordAxis, SpatialHessian.cliffordVector,
    EuclideanSpace.basisFun_apply, nativeAngularRotationVector]

theorem nativeAngularRotation_clifford_radial (u : RealForm) :
    nativeAngularRotation (nativeCliffordAxis 1 u) - nativeCliffordAxis 1 (nativeAngularRotation u) =
      nativeCliffordAxis 2 u := by
  ext j
  fin_cases j <;> simp [nativeCliffordAxis, SpatialHessian.cliffordVector,
    EuclideanSpace.basisFun_apply, nativeAngularRotationVector]

theorem nativeAngularRotation_clifford_angular (u : RealForm) :
    nativeAngularRotation (nativeCliffordAxis 2 u) - nativeCliffordAxis 2 (nativeAngularRotation u) =
      -nativeCliffordAxis 1 u := by
  ext j
  fin_cases j <;> simp [nativeCliffordAxis, SpatialHessian.cliffordVector,
    EuclideanSpace.basisFun_apply, nativeAngularRotationVector]

theorem nativeCliffordAngular_rotation (u : RealForm) :
    nativeCliffordAxis 2 (nativeAngularRotation u) = WithLp.toLp 2 ![u 2, u 3, 0, 0] := by
  ext j
  fin_cases j <;> simp [nativeCliffordAxis, SpatialHessian.cliffordVector,
    EuclideanSpace.basisFun_apply, nativeAngularRotationVector]

/-- Literal physical Hilbert coefficients of an actual native smooth extended field. -/
def nativeExtendedTubeCoefficients (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (x : nativeTubeSourceOpen K) : RealForm :=
  WithLp.toLp 2 ![u.1 (nativeTubeParam K x), nativeTubeOneFormCoefficient K nu u.2 0 x,
    nativeTubeOneFormCoefficient K nu u.2 1 x, nativeTubeOneFormCoefficient K nu u.2 2 x]

/-- The actual original-A color derivative of each moving-frame scalar coefficient. -/
def nativeExtendedTubeDerivative (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (i : Fin 3) : RealForm :=
  WithLp.toLp 2 (fun j => nativeTubeCoefficientDerivative K nu A hA
    (fun y => nativeExtendedTubeCoefficients K nu u y j) x i)

/-- Exact assembly of all four original native Hessian rows, with the true
angular covector rotation and the actual geometric inverse radius. -/
theorem nativeExtendedTubeCoefficients_hessian_clifford (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeExtendedTubeCoefficients K nu (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) x =
      nativeCliffordAxis 0 (nativeExtendedTubeDerivative K nu A hA u x 0) +
      nativeCliffordAxis 1 (nativeExtendedTubeDerivative K nu A hA u x 1) +
      nativeCliffordAxis 2 (nativeExtendedTubeDerivative K nu A hA u x 2 +
        ‖x.1.2‖⁻¹ • nativeAngularRotation (nativeExtendedTubeCoefficients K nu u x)) := by
  have hz (i : Fin 3) :
      nativeTubeCoefficientDerivative K nu A hA (fun y => u.1 (nativeTubeParam K y)) x i =
        hilbertNativeAdjointConnection (𝓡 3) A hA u.1 (nativeTubeParam K x)
          (nativeTubeConeFrame K nu x i) := by
    simpa only [Function.comp_def] using nativeTubeCoefficientDerivative_section K nu A hA u.1 x i
  have ho (i j : Fin 3) :
      nativeTubeCoefficientDerivative K nu A hA
        (fun y => u.2 (nativeTubeParam K y) (nativeTubeConeFrame K nu y j)) x i =
        hilbertNativeAdjointConnection (𝓡 3) A hA
          (fun q => u.2 q (nativeTubeConeVectorField K nu j q))
          (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) := by
    have he : (fun y => u.2 (nativeTubeParam K y) (nativeTubeConeFrame K nu y j)) =
        nativeTubeOneFormCoefficient K nu u.2 j := by
      funext y
      exact (nativeTubeOneFormPullback_frame K nu u.2 y j).symm
    rw [he]
    exact nativeTubeCoefficientDerivative_oneForm K nu A hA u.2 x i j
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [nativeExtendedTubeCoefficients, nativeExtendedTubeDerivative,
      nativeCliffordAxis, SpatialHessian.clifford_apply, SpatialHessian.cliffordVector,
      EuclideanSpace.basisFun_apply, nativeAngularRotationVector,
      nativeTubeOneFormCoefficient, nativeTubeOneFormPullback_frame, hz, ho]
  · exact (nativeConeExtendedHessian_tube_gauge_row K hnu z₀ A hA hreg u.1 u.2 x hx).trans (by abel)
  · exact (nativeConeExtendedHessian_tube_longitude_row K hnu z₀ A hA hreg u.1 u.2 x hx).trans (by abel)
  · exact (nativeConeExtendedHessian_tube_radial_row K hnu z₀ A hA hreg u.1 u.2 x hx).trans (by abel)
  · exact (nativeConeExtendedHessian_tube_angular_row K hnu z₀ A hA hreg u.1 u.2 x hx).trans (by abel)

end KnotHolonomy.Dots.Development.FixedConeBridge
