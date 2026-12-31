import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianSupport
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual smooth compact-core values and the genuine native Hessian graph
inside the unchanged fixed-cone H. The closure is a relation until closability
and the intended extension have been proved separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

abbrev SmoothExtended (K : Representative) := ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2

def smoothNativeField (K : Representative) (u : SmoothExtended K) : NativeField K :=
  fun p => (u.1 p, u.2 p)

/-- Continuity of genuine Hilbert coefficients follows from native smooth sections and the actual frame. -/
theorem smoothNativeField_coordinates_continuous (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : SmoothExtended K) : Continuous (fieldCoordinates K nu z₀ (smoothNativeField K u)) := by
  have hzero : Continuous (fun p => u.1 p) :=
    ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff).continuous
  have hone (i : Fin 3) : Continuous (fun p => u.2 p (patchedConeFrame K nu z₀ p i)) := by
    let s := coneSmoothOneFormEvaluate K (fun p => patchedConeFrame K nu z₀ p i)
      (patchedConeFrame_contMDiff K hnu z₀ i) u.2
    exact ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp s.contMDiff).continuous
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => HilbertSU2)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hzero
  · exact hone 0
  · exact hone 1
  · exact hone 2

/-- Every actual compact smooth core field has an L2 value in the fixed physical H. -/
theorem smoothNativeField_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    NativeMemL2 K nu z₀ (smoothNativeField K u) := by
  let := patchedConeMeasure_isFinite K hnu
  exact (smoothNativeField_coordinates_continuous K hnu.ne' z₀ u).memLp_of_hasCompactSupport hu

/-- Genuine output L2 admission uses the proved locality of the actual native block. -/
theorem compactHessian_output_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    NativeMemL2 K nu z₀
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) := by
  apply smoothNativeField_memL2 K hnu
  exact nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu

/-- Literal compact-core graph in H times H, using the original A and native smooth B. -/
def compactHessianGraph (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) : Set (H K nu × H K nu) :=
  {v | ∃ u : SmoothExtended K, ∃ hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)),
    v = (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu))}

/-- Actual graph closure as a closed relation. No maximal/minimal or self-adjoint domain equality is built in. -/
def closedCompactHessianGraph (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) : Set (H K nu × H K nu) :=
  closure (compactHessianGraph K hnu z₀ A hA hreg)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
