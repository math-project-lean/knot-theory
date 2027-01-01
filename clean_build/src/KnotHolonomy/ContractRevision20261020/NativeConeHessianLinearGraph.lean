import KnotHolonomy.ContractRevision20261020.NativeConeCoreLinearCoordinates
import Mathlib.Topology.Algebra.Module.Basic

/-! The literal original compact Hessian graph is the range of an actual
linear map, so its literal closure is an actual closed linear subspace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

def nativeCompactCoreCoordinateMap :
    nativeCompactSmoothCore K nu z₀ →ₗ[ℝ] (Complement K → RealForm) :=
  (nativeSmoothCoordinateMap K nu z₀).comp (nativeCompactSmoothCore K nu z₀).subtype

theorem nativeCompactCoreCoordinateMap_apply (u : nativeCompactSmoothCore K nu z₀) :
    nativeCompactCoreCoordinateMap K z₀ u =
      fieldCoordinates K nu z₀ (smoothNativeField K u.val) := rfl

include hnu in
theorem nativeCompactCoreCoordinateMap_memLp (u : nativeCompactSmoothCore K nu z₀) :
    MemLp (nativeCompactCoreCoordinateMap K z₀ u) 2 (patchedConeMeasure K nu) := by
  rw [nativeCompactCoreCoordinateMap_apply]
  exact smoothNativeField_memL2 K hnu z₀ u.val (nativeCompactSmoothCore_mem K nu z₀ u)

def nativeCompactCoreValueMap : nativeCompactSmoothCore K nu z₀ →ₗ[ℝ] H K nu :=
  nativeLinearL2Realization (D := nativeCompactSmoothCore K nu z₀)
    (X := Complement K) (F := RealForm) (patchedConeMeasure K nu)
    (nativeCompactCoreCoordinateMap K z₀) (nativeCompactCoreCoordinateMap_memLp K hnu z₀)

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

def nativeCompactCoreHessianCoordinateMap :
    nativeCompactSmoothCore K nu z₀ →ₗ[ℝ] (Complement K → RealForm) :=
  (nativeSmoothCoordinateMap K nu z₀).comp
    ((nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg).comp
      (nativeCompactSmoothCore K nu z₀).subtype)

theorem nativeCompactCoreHessianCoordinateMap_apply (u : nativeCompactSmoothCore K nu z₀) :
    nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg u =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val)) := rfl

theorem nativeCompactCoreHessianCoordinateMap_memLp (u : nativeCompactSmoothCore K nu z₀) :
    MemLp (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg u)
      2 (patchedConeMeasure K nu) := by
  rw [nativeCompactCoreHessianCoordinateMap_apply]
  exact compactHessian_output_memL2 K hnu z₀ A hA hreg u.val
    (nativeCompactSmoothCore_mem K nu z₀ u)

def nativeCompactCoreHessianMap : nativeCompactSmoothCore K nu z₀ →ₗ[ℝ] H K nu :=
  nativeLinearL2Realization (D := nativeCompactSmoothCore K nu z₀)
    (X := Complement K) (F := RealForm) (patchedConeMeasure K nu)
    (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg)
    (nativeCompactCoreHessianCoordinateMap_memLp K hnu z₀ A hA hreg)

def nativeCompactCoreGraphMap :
    nativeCompactSmoothCore K nu z₀ →ₗ[ℝ] (H K nu × H K nu) :=
  (nativeCompactCoreValueMap K hnu z₀).prod (nativeCompactCoreHessianMap K hnu z₀ A hA hreg)

theorem nativeCompactCoreGraphMap_apply (u : nativeCompactSmoothCore K nu z₀) :
    nativeCompactCoreGraphMap K hnu z₀ A hA hreg u =
      (toH K nu z₀ (smoothNativeField K u.val)
        (smoothNativeField_memL2 K hnu z₀ u.val u.property),
       toH K nu z₀ (smoothNativeField K
         (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u.val u.property)) := rfl

theorem nativeCompactCoreGraphMap_range :
    Set.range (nativeCompactCoreGraphMap K hnu z₀ A hA hreg) =
      compactHessianGraph K hnu z₀ A hA hreg := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,u.property,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩

def nativeCompactHessianGraphSubmodule : Submodule ℝ (H K nu × H K nu) :=
  (nativeCompactCoreGraphMap K hnu z₀ A hA hreg).range

theorem nativeCompactHessianGraphSubmodule_coe :
    (nativeCompactHessianGraphSubmodule K hnu z₀ A hA hreg : Set (H K nu × H K nu)) =
      compactHessianGraph K hnu z₀ A hA hreg :=
  nativeCompactCoreGraphMap_range K hnu z₀ A hA hreg

def nativeClosedHessianGraphSubmodule : Submodule ℝ (H K nu × H K nu) :=
  (nativeCompactHessianGraphSubmodule K hnu z₀ A hA hreg).topologicalClosure

theorem nativeClosedHessianGraphSubmodule_coe :
    (nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg : Set (H K nu × H K nu)) =
      closedCompactHessianGraph K hnu z₀ A hA hreg := by
  rw [nativeClosedHessianGraphSubmodule,Submodule.topologicalClosure_coe,
    nativeCompactHessianGraphSubmodule_coe]
  rfl

theorem nativeClosedHessianGraphSubmodule_isClosed :
    IsClosed (nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg : Set (H K nu × H K nu)) :=
  Submodule.isClosed_topologicalClosure _

end KnotHolonomy.ContractRevision20261020.NativeFredholm
