import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExteriorCurvature
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

/-!
# The existing curvature action on the native smooth linear differentials

This identifies the previously proved genuine native exterior square with the
new native smooth linear maps, on the same actual complement and su2 carrier.
No new curvature tensor or flatness input is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Native D1 after native D0 acts by the genuine existing su2 curvature
coefficient on every smooth section and every actual tangent pair. -/
theorem nativeSmoothD1_D0_curvature_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) p u w =
      ⁅(⟨complementCurvature K A p u w, complementCurvature_mem_su2 K A hA hreg p u w⟩ : su2), σ p⁆ := by
  exact nativeCovariantExteriorDerivative_square_su2 K A hA hreg σ
    ((contMDiff_trivial_section_iff (𝓡 3) su2 σ).mp σ.contMDiff) p u w

/-- The same action is literally the original matrix commutator, with the
existing elementwise matrix norm and actual su2 inclusion unchanged. -/
theorem nativeSmoothD1_D0_curvature_matrix (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) p u w : Matrix2) =
      complementCurvature K A p u w * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p u w :=
  congrArg (fun X : su2 => (X : Matrix2)) (nativeSmoothD1_D0_curvature_su2 K A hA hreg σ p u w)

end KnotHolonomy.Dots.Development.GaugeGeometry
