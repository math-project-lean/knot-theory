import BoundaryDensityGram
import BoundaryDensityMeasureTools
import BoundaryDensityPhysical
import Lean.Util.CollectAxioms

/-! Actual regular-chart Jacobian for the original patched boundary metric.
The tangent map is the derivative of the original retained inverse chart,
followed by the original complement coordinates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff

namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas
local notation "E3" => BoundaryI01Atlas.E3

def rawRegularCoordinates (K : Representative) (z₀ : Circle) (p : Complement K) (x : E3) : R3 :=
  complementCoordinates K z₀ ((regularChart K p).symm x)

def rawRegularCoordinateDerivative (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : E3) : E3 →L[ℝ] R3 :=
  (complementCoordinateDerivativeEquiv K z₀ ((regularChart K p).symm x)).toContinuousLinearMap.comp
    (BoundaryOriginalMetric.chartVelocity K p x)

theorem rawRegularCoordinates_contDiffOn (K : Representative) (z₀ : Circle)
    (p : Complement K) :
    ContDiffOn ℝ ∞ (rawRegularCoordinates K z₀ p) (regularChart K p).target :=
  ((complementCoordinates_contMDiff K z₀).comp_contMDiffOn
    (regularChartPartial K p).contMDiffOn_invFun).contDiffOn

theorem rawRegularCoordinates_injOn (K : Representative) (z₀ : Circle)
    (p : Complement K) : InjOn (rawRegularCoordinates K z₀ p) (regularChart K p).target := by
  intro x hx y hy he
  apply (regularChart K p).symm.injOn hx hy
  apply (complementCoordinateDiffeomorph K z₀).injective
  apply Subtype.ext
  exact he

theorem rawRegularCoordinates_hasFDerivAt (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : E3) (hx : x ∈ (regularChart K p).target) :
    HasFDerivAt (rawRegularCoordinates K z₀ p) (rawRegularCoordinateDerivative K z₀ p x) x := by
  have hc := (complementCoordinates_contMDiff K z₀).mdifferentiable (by simp)
  have hr := ((regularChartPartial K p).contMDiffOn_invFun.contMDiffAt
    ((regularChart K p).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := (rawRegularCoordinates_contDiffOn K z₀ p).contDiffAt
    ((regularChart K p).open_target.mem_nhds hx)
  have hchain := mfderiv_comp x (hc ((regularChart K p).symm x)) hr
  have he : fderiv ℝ (rawRegularCoordinates K z₀ p) x =
      rawRegularCoordinateDerivative K z₀ p x := by
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ (fun y : E3 => complementCoordinates K z₀ ((regularChart K p).symm y)) x) v = _
    have he' := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) hchain
    have he'' := congrArg
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (complementCoordinates K z₀ ((regularChart K p).symm x))) he'
    simpa only [rawRegularCoordinates, Function.comp_def, mfderiv_eq_fderiv,
      rawRegularCoordinateDerivative, ContinuousLinearMap.comp_apply,
      BoundaryOriginalMetric.chartVelocity, ContinuousLinearEquiv.coe_coe,
      complementCoordinateDerivativeEquiv_apply, mvfderiv,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      using he''
  rw [← he]
  exact (hd.differentiableAt (by simp)).hasFDerivAt

#print axioms rawRegularCoordinates_hasFDerivAt

def coordinateEuclideanEquiv : E3 ≃L[ℝ] R3 := EuclideanSpace.equiv (Fin 3) ℝ

def regularCoordinates (K : Representative) (z₀ : Circle) (p : Complement K) (x : E3) : E3 :=
  coordinateEuclideanEquiv.symm (rawRegularCoordinates K z₀ p x)

def regularCoordinateDerivative (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : E3) : E3 →L[ℝ] E3 :=
  coordinateEuclideanEquiv.symm.toContinuousLinearMap.comp
    (rawRegularCoordinateDerivative K z₀ p x)

theorem regularCoordinates_hasFDerivAt (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : E3) (hx : x ∈ (regularChart K p).target) :
    HasFDerivAt (regularCoordinates K z₀ p) (regularCoordinateDerivative K z₀ p x) x :=
  coordinateEuclideanEquiv.symm.hasFDerivAt.comp x
    (rawRegularCoordinates_hasFDerivAt K z₀ p x hx)

def patchedCoordinateBilinear (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) : LinearMap.BilinForm ℝ E3 :=
  LinearMap.BilinForm.comp (BoundaryOriginalMetric.nativeBilinear K nu p)
    ((complementCoordinateFrame K z₀ p).toLinearMap.comp coordinateEuclideanEquiv.toLinearMap)
    ((complementCoordinateFrame K z₀ p).toLinearMap.comp coordinateEuclideanEquiv.toLinearMap)

theorem regularCoordinateFrame_reconstruct (K : Representative) (z₀ : Circle)
    (p : Complement K) (x v : E3) :
    complementCoordinateFrame K z₀ ((regularChart K p).symm x)
      (coordinateEuclideanEquiv (regularCoordinateDerivative K z₀ p x v)) =
        BoundaryOriginalMetric.chartVelocity K p x v := by
  simp only [regularCoordinateDerivative, rawRegularCoordinateDerivative,
    ContinuousLinearMap.comp_apply, complementCoordinateFrame, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem regularGram_jacobian (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (x : E3) :
    Real.sqrt (Matrix.det (fun i j => BoundaryOriginalMetric.tensor K nu p x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))) =
      |(regularCoordinateDerivative K z₀ p x).det| *
        Real.sqrt (patchedConeCoordinateGram K nu z₀ ((regularChart K p).symm x)).det := by
  have h := gram_pullback_density (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (patchedCoordinateBilinear K nu z₀ ((regularChart K p).symm x))
    (regularCoordinateDerivative K z₀ p x).toLinearMap
  change Real.sqrt (Matrix.det (fun i j => patchedCoordinateBilinear K nu z₀ ((regularChart K p).symm x)
    (regularCoordinateDerivative K z₀ p x (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (regularCoordinateDerivative K z₀ p x (EuclideanSpace.basisFun (Fin 3) ℝ j)))) =
      |(regularCoordinateDerivative K z₀ p x).det| *
        Real.sqrt (Matrix.det (fun i j => patchedCoordinateBilinear K nu z₀ ((regularChart K p).symm x)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))) at h
  have hleft : (fun i j => patchedCoordinateBilinear K nu z₀ ((regularChart K p).symm x)
      (regularCoordinateDerivative K z₀ p x (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (regularCoordinateDerivative K z₀ p x (EuclideanSpace.basisFun (Fin 3) ℝ j))) =
      (fun i j => BoundaryOriginalMetric.tensor K nu p x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    ext i j
    change patchedConeInner K nu ((regularChart K p).symm x)
      (complementCoordinateFrame K z₀ ((regularChart K p).symm x)
        (coordinateEuclideanEquiv (regularCoordinateDerivative K z₀ p x
          (EuclideanSpace.basisFun (Fin 3) ℝ i))))
      (complementCoordinateFrame K z₀ ((regularChart K p).symm x)
        (coordinateEuclideanEquiv (regularCoordinateDerivative K z₀ p x
          (EuclideanSpace.basisFun (Fin 3) ℝ j)))) = _
    rw [regularCoordinateFrame_reconstruct, regularCoordinateFrame_reconstruct]
    rfl
  have hright : (fun i j => patchedCoordinateBilinear K nu z₀ ((regularChart K p).symm x)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      patchedConeCoordinateGram K nu z₀ ((regularChart K p).symm x) := by
    ext i j
    simp [patchedCoordinateBilinear, patchedConeCoordinateGram, coordinateEuclideanEquiv,
      BoundaryOriginalMetric.nativeBilinear, EuclideanSpace.basisFun_apply,
      EuclideanSpace.equiv, PiLp.continuousLinearEquiv, PiLp.ofLp_single]
  rw [hleft, hright] at h
  exact h

#print axioms regularGram_jacobian
#print axioms regularCoordinates_hasFDerivAt

end P038.BoundaryDensity
