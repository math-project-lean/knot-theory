import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeCutoffConnection
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyDomain

/-!
# Actual bounded perturbation for the native regular remainder

The displayed bound is on the same-residue physical coefficient in the
patched cone frame.  The resulting L2 map is constructed by the existing
spatial commutator multiplier, and its values are transported from the genuine
compact core to every element of the original minimal graph.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A₀ A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA₀ : ∀ p v, A₀ p v ∈ su2) (hA : ∀ p v, A p v ∈ su2)
  (hreg₀ : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A₀ z.proj z.2))
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (C : ℝ)
  (hb : ∀ᵐ p ∂patchedConeMeasure K nu,
    ‖nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀ p‖ ≤ C)

/-- The actual commutator multiplier of the actual native regular remainder. -/
def nativeDifferenceMultiplier : H K nu →L[ℝ] H K nu :=
  nativeSpatialMultiplier K nu
    (nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀)
    (nativeDifferenceCoefficient_continuous K A₀ A hA₀ hA hreg₀ hreg hnu.ne' z₀).aestronglyMeasurable
    C hb

theorem nativeDifferenceMultiplier_norm_le (hC : 0 ≤ C) :
    ‖nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb‖ ≤ 4 * C :=
  nativeSpatialMultiplier_norm_le K nu _ _ C hC hb

/-- Exact original compact-core output difference, with the real native
commutator signs in all four physical rows. -/
theorem nativeDifferenceMultiplier_core (u : compactSmoothCore K nu z₀) :
    compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A₀ hA₀ hreg₀ u) +
        nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb
          (compactCoreToH K z₀ hnu u) :=
  nativeHessian_core_bounded_difference K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb u

include C hb in
/-- The actual bound on the regular remainder supplies literal equality of
the pre-existing domains; no domain equality is assumed. -/
theorem nativeDifferenceMultiplier_domain_eq :
    (minimalHessian K hnu z₀ A hA hreg).domain =
      (minimalHessian K hnu z₀ A₀ hA₀ hreg₀).domain :=
  native_minimal_domain_eq_of_core_bounded_difference K hnu z₀ A₀ hA₀ hreg₀ A hA hreg
    (nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb)
    (nativeDifferenceMultiplier_core K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb)

/-- The exact native multiplier identity holds on every point of the actual
closed minimal graph, not only on smooth test sections. -/
theorem nativeDifferenceMultiplier_minimal (x : H K nu)
    (hx₀ : x ∈ (minimalHessian K hnu z₀ A₀ hA₀ hreg₀).domain)
    (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain) :
    minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ =
      minimalHessian K hnu z₀ A₀ hA₀ hreg₀ ⟨x,hx₀⟩ +
        nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb x :=
  native_minimal_output_of_core_bounded_difference K hnu z₀ A₀ hA₀ hreg₀ A hA hreg
    (nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb)
    (nativeDifferenceMultiplier_core K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb) x hx₀ hx

/-- Scalar interpolation of the real physical remainder induces scalar
interpolation of its actual native `H → H` multiplier. -/
theorem nativeDifferenceMultiplier_affine (c : ℝ) :
    nativeDifferenceMultiplier K hnu z₀ A₀ (nativeAffineConnection K A₀ A c) hA₀
      (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
      (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) (|c| * C)
      (nativeDifferenceCoefficient_affine_bound K A₀ A hA₀ hA hreg₀ hreg nu z₀ C hb c) =
    c • nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb := by
  apply nativeSpatialMultiplier_eq_smul
  exact Eventually.of_forall (nativeDifferenceCoefficient_affine K A₀ A hA₀ hA hreg₀ hreg nu z₀ c)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
