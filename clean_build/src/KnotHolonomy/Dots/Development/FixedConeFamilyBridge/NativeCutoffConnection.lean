import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeCoefficientMultiplier
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianBlockVariation

/-!
# The actual affine cutoff connection and its native coefficient

The formula is `A₀ + c • (A - A₀)`.  Substituting `c = 1 - χ t`
gives the requested default time cutoff.  The full longitude term is retained.
All coefficient identities are identities in the original patched physical
frame and in the original Hilbert color coordinates.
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
attribute [local instance] LieRing.ofAssociativeRing

variable (K : Representative)
  (A₀ A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA₀ : ∀ p v, A₀ p v ∈ su2) (hA : ∀ p v, A p v ∈ su2)
  (hreg₀ : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A₀ z.proj z.2))
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The actual native connection used by the default cutoff family. -/
def nativeAffineConnection (c : ℝ) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  A₀ + c • (A - A₀)

include hA₀ hA in
theorem nativeAffineConnection_mem_su2 (c : ℝ) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    nativeAffineConnection K A₀ A c p v ∈ su2 :=
  su2.add_mem (hA₀ p v) (su2.smul_mem c (su2.sub_mem (hA p v) (hA₀ p v)))

include hreg₀ hreg in
theorem nativeAffineConnection_contMDiff (c : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        nativeAffineConnection K A₀ A c z.proj z.2) := by
  exact hreg₀.add (((c • ContinuousLinearMap.id ℝ Matrix2).contDiff).comp_contMDiff
    (hreg.sub hreg₀))

@[simp] theorem nativeAffineConnection_zero : nativeAffineConnection K A₀ A 0 = A₀ := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change A₀ p v + (0 : ℝ) • (A p v - A₀ p v) = A₀ p v
  simp

@[simp] theorem nativeAffineConnection_one : nativeAffineConnection K A₀ A 1 = A := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change A₀ p v + (1 : ℝ) • (A p v - A₀ p v) = A p v
  simp

@[simp] theorem nativeAffineConnection_self (c : ℝ) :
    nativeAffineConnection K A₀ A₀ c = A₀ := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change A₀ p v + c • (A₀ p v - A₀ p v) = A₀ p v
  simp

/-- Common residue is preserved and the full longitudinal coefficient is
affinely interpolated, without a zero-period restriction. -/
theorem nativeAffineConnection_collar (omega c : ℝ)
    (beta₀ beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hc₀ : NativeCollarNormalForm K A₀ omega beta₀ R)
    (hc : NativeCollarNormalForm K A omega beta R) :
    NativeCollarNormalForm K (nativeAffineConnection K A₀ A c) omega
      (beta₀ + c • (beta - beta₀)) R := by
  intro x hx v
  change nativeTubeMatrixPullback K A₀ x v +
    c • (nativeTubeMatrixPullback K A x v - nativeTubeMatrixPullback K A₀ x v) = _
  rw [hc₀ x hx v, hc x hx v]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  module

/-- Faithful color coordinates preserve the actual affine remainder. -/
theorem nativeMatrixOneForm_affine_difference (c : ℝ) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    nativeMatrixOneForm K (nativeAffineConnection K A₀ A c)
        (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) p v -
      nativeMatrixOneForm K A₀ hA₀ p v =
    c • (nativeMatrixOneForm K A hA p v - nativeMatrixOneForm K A₀ hA₀ p v) := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix _ = toMatrix _
  rw [map_sub, map_smul, map_sub, nativeMatrixOneForm_toMatrix,
    nativeMatrixOneForm_toMatrix, nativeMatrixOneForm_toMatrix]
  change A₀ p v + c • (A p v - A₀ p v) - A₀ p v = c • (A p v - A₀ p v)
  abel

/-- This is exactly the coefficient expression specified by the Pro2 contract. -/
def nativeDifferenceCoefficient (nu : ℝ) (z₀ : Circle) : Complement K → RealForm :=
  fieldCoordinates K nu z₀
    (smoothNativeField K (nativeDifferenceExtended K A A₀ hA hA₀ hreg hreg₀))

theorem nativeDifferenceCoefficient_continuous {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    Continuous (nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀) :=
  smoothNativeField_coordinates_continuous K hnu z₀ _

/-- Equality at birth annihilates the actual physical remainder. -/
theorem nativeDifferenceCoefficient_eq_zero (nu : ℝ) (z₀ : Circle)
    (heq : A = A₀) (p : Complement K) :
    nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀ p = 0 := by
  subst A
  unfold nativeDifferenceCoefficient
  rw [nativeDifferenceExtended_coordinates]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp

/-- The actual physical cutoff coefficient is scalar multiplication of the
actual same-residue remainder, including every native spatial row. -/
theorem nativeDifferenceCoefficient_affine (nu : ℝ) (z₀ : Circle) (c : ℝ)
    (p : Complement K) :
    nativeDifferenceCoefficient K A₀ (nativeAffineConnection K A₀ A c) hA₀
      (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
      (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) nu z₀ p =
    c • nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀ p := by
  unfold nativeDifferenceCoefficient
  rw [nativeDifferenceExtended_coordinates, nativeDifferenceExtended_coordinates]
  apply PiLp.ext
  intro j
  fin_cases j
  · simp
  all_goals exact nativeMatrixOneForm_affine_difference K A₀ A hA₀ hA c p _

/-- The precise native spatial bound for the actual affine remainder. -/
theorem nativeDifferenceCoefficient_affine_bound (nu : ℝ) (z₀ : Circle)
    (C : ℝ)
    (hb : ∀ᵐ p ∂patchedConeMeasure K nu,
      ‖nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀ p‖ ≤ C)
    (c : ℝ) :
    ∀ᵐ p ∂patchedConeMeasure K nu,
      ‖nativeDifferenceCoefficient K A₀ (nativeAffineConnection K A₀ A c) hA₀
        (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
        (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) nu z₀ p‖ ≤ |c| * C := by
  filter_upwards [hb] with p hp
  rw [nativeDifferenceCoefficient_affine K A₀ A hA₀ hA hreg₀ hreg nu z₀ c p,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg c)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
