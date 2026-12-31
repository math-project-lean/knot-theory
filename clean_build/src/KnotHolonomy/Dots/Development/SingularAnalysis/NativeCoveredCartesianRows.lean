import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianHessian
import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialClifford

/-! A literal assembly of the proved native Cartesian rows, with genuine
full-SU2 covariance. These are coefficient identities, not a new realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The exact positive-divergence and cyclic positive-curl four rows. -/
def cartesianRowVector (d : Fin 3 → Fin 4 → HilbertSU2) : RealForm :=
  WithLp.toLp 2 ![d 0 1 + d 1 2 + d 2 3,
    -d 0 0 + (d 1 3 - d 2 2),
    -d 1 0 + (d 2 1 - d 0 3),
    -d 2 0 + (d 0 2 - d 1 1)]

/-- The actual four-coefficient SU2 action respects the literal row algebra. -/
theorem extendedGauge_cartesianRowVector (g : SU2) (d : Fin 3 → Fin 4 → HilbertSU2) :
    extendedGauge g (cartesianRowVector d) =
      cartesianRowVector (fun i j => gaugeIsometry g (d i j)) := by
  ext i
  fin_cases i <;> simp [cartesianRowVector, extendedGauge_apply]

/-- The four rows use the genuine native connection along the actual source
Cartesian frame, whose longitude still contains the true speed. -/
def nativeCartesianRows (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  cartesianRowVector (fun i j => hilbertNativeAdjointConnection sourceModel C hC
    (fun y => f y j) x (nativeTubeCartesianFrame K x i))

/-- Actual native gauge covariance of the assembled rows has explicit genuine
coefficient differentiability, rather than a totalized derivative assumption. -/
theorem nativeCartesianRows_gauge (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (g : nativeTubeSourceOpen K → SU2)
    (hg : MDifferentiable sourceModel 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)))
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : ∀ j : Fin 4, MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) (fun y => f y j) x) :
    nativeCartesianRows K (manifoldGaugeTransform sourceModel C g)
      (fun p v => manifoldGaugeTransform_mem_su2 sourceModel C g p v (hC p v) (hg p))
      (fun y => extendedGauge (g y) (f y)) x =
      extendedGauge (g x) (nativeCartesianRows K C hC f x) := by
  have hd (i : Fin 3) (j : Fin 4) :=
    hilbertNativeAdjointConnection_gauge_covariance sourceModel C hC g hg
      (fun y => f y j) x (nativeTubeCartesianFrame K x i) (hf j)
  rw [nativeCartesianRows, nativeCartesianRows, extendedGauge_cartesianRowVector]
  congr 1
  funext i j
  exact hd i j

/-- Exact assembly of the metric owner's four literal original-A native B rows. -/
theorem coveredExtendedCoefficients_hessian (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    coveredExtendedCoefficients K n
      (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg u)) x =
      nativeCartesianRows K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
        (coveredExtendedCoefficients K n (smoothNativeField K u)) x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact nativeConeExtendedHessian_cartesian_gauge_row K hn z₀ A hA hreg u.1 u.2 x hx
  · exact nativeConeExtendedHessian_cartesian_longitude_row K hn z₀ A hA hreg u.1 u.2 x hx
  · exact nativeConeExtendedHessian_cartesian_one_row K hn z₀ A hA hreg u.1 u.2 x hx
  · exact nativeConeExtendedHessian_cartesian_two_row K hn z₀ A hA hreg u.1 u.2 x hx

/-- Literal full covered/gauged native B identity on the actual four physical
coefficients, with every original connection coefficient retained. -/
theorem regularCoverCoefficients_hessian (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    regularCoverCoefficients K n ell
      (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg u)) x =
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K u)) x := by
  rw [regularCoverCoefficients, coveredExtendedCoefficients_hessian K hn z₀ A hA hreg u x hx]
  exact (nativeCartesianRows_gauge K (nativeTubeCoveredMatrix K n A)
    (nativeTubeCoveredMatrix_su2 K n A hA) (nativeRegularGauge K ell)
    ((nativeRegularGauge_contMDiff K ell).mdifferentiable (by simp))
    (coveredExtendedCoefficients K n (smoothNativeField K u)) x
    (fun j => (coveredExtendedCoefficients_component_contMDiff K n u j).mdifferentiable (by simp) x)).symm

/-- The assembled derivatives use exactly the already sealed physical spatial
Clifford matrices, retaining the positive divergence convention. -/
theorem cartesianRowVector_eq_clifford_sum (d : Fin 3 → Fin 4 → HilbertSU2) :
    cartesianRowVector d = ∑ i : Fin 3,
      SpatialHessian.cliffordVector (EuclideanSpace.basisFun (Fin 3) ℝ i) (WithLp.toLp 2 (d i)) := by
  ext j
  fin_cases j <;>
    simp [cartesianRowVector, SpatialHessian.cliffordVector, Fin.sum_univ_three,
      EuclideanSpace.basisFun_apply] <;> module

/-- Exact output norm transport for the genuine original-A block, expressed in
the actual regular-gauge Cartesian derivative rows. -/
theorem nativeRegularRows_hessian_norm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    ‖nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (regularCoverCoefficients K n ell (smoothNativeField K u)) x‖ =
      ‖fieldCoordinates K (n : ℝ) z₀
        (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg u))
        (nativeTubeCoveredParam K n x)‖ := by
  rw [← regularCoverCoefficients_hessian K hn ell z₀ A hA hreg u x hx]
  exact regularCoverCoefficients_norm K hn ell z₀ _ x hx.le

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
