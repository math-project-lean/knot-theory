import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import Mathlib.LinearAlgebra.LinearPMap

/-! The actual smooth compact native core as a linear domain, with its physical
H inclusion and the original smooth Hessian preserving that core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) (nu : ℝ) (z₀ : Circle)

theorem smoothCoordinates_zero : fieldCoordinates K nu z₀ (smoothNativeField K (0 : SmoothExtended K)) = 0 := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem smoothCoordinates_add (u v : SmoothExtended K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (u+v)) =
      fieldCoordinates K nu z₀ (smoothNativeField K u) + fieldCoordinates K nu z₀ (smoothNativeField K v) := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem smoothCoordinates_smul (c : ℝ) (u : SmoothExtended K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (c • u)) =
      c • fieldCoordinates K nu z₀ (smoothNativeField K u) := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The genuine compact smooth native domain before graph closure. -/
def compactSmoothCore : Submodule ℝ (SmoothExtended K) where
  carrier := {u | HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))}
  zero_mem' := by
    change HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K 0))
    rw [smoothCoordinates_zero]
    exact HasCompactSupport.zero
  add_mem' := by
    intro u v hu hv
    change HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (u+v)))
    rw [smoothCoordinates_add]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    change HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (c • u)))
    rw [smoothCoordinates_smul]
    exact hu.smul_left

variable {nu} (hnu : 0 < nu)

/-- Exact real-linear inclusion of actual compact smooth native fields into H. -/
def compactCoreToH : compactSmoothCore K nu z₀ →ₗ[ℝ] H K nu where
  toFun u := toH K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [toH_ae K nu z₀ (smoothNativeField K (u+v).val)
      (smoothNativeField_memL2 K hnu z₀ (u+v).val (u+v).property),
      toH_ae K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property),
      toH_ae K nu z₀ (smoothNativeField K v.val) (smoothNativeField_memL2 K hnu z₀ v.val v.property),
      Lp.coeFn_add (toH K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property))
        (toH K nu z₀ (smoothNativeField K v.val) (smoothNativeField_memL2 K hnu z₀ v.val v.property))] with p hp hu hv ha
    rw [hp, ha]
    simp only [Pi.add_apply]
    rw [hu, hv]
    exact congrFun (smoothCoordinates_add K nu z₀ u.val v.val) p
  map_smul' c u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [toH_ae K nu z₀ (smoothNativeField K (c • u).val)
      (smoothNativeField_memL2 K hnu z₀ (c • u).val (c • u).property),
      toH_ae K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property),
      Lp.coeFn_smul c (toH K nu z₀ (smoothNativeField K u.val) (smoothNativeField_memL2 K hnu z₀ u.val u.property))] with p hp hu hc
    rw [hp, hc]
    simp only [Pi.smul_apply]
    rw [hu]
    exact congrFun (smoothCoordinates_smul K nu z₀ c u.val) p

/-- The original native smooth Hessian genuinely acts linearly on the compact native core. -/
def compactCoreHessian (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    compactSmoothCore K nu z₀ →ₗ[ℝ] compactSmoothCore K nu z₀ where
  toFun u := ⟨nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val,
    nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u.val u.property⟩
  map_add' u v := Subtype.ext (map_add _ u.val v.val)
  map_smul' c u := Subtype.ext (map_smul _ c u.val)

/-- Image of the literal native compact graph map, now as an actual submodule of H times H. -/
def compactHessianGraphSubmodule (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) : Submodule ℝ (H K nu × H K nu) :=
  LinearMap.range ((compactCoreToH K z₀ hnu).prod
    ((compactCoreToH K z₀ hnu).comp (compactCoreHessian K z₀ hnu A hA hreg)))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
