import BoundaryFibreCoordinates
import BoundaryDensityNativeReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets P038Geometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open P038.BoundaryCoordinates P038.BoundaryDensity
namespace P038.BoundaryPhysicalFrames
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber

def tangentCoframe (i : (A).Chart) (x : E) : E ≃L[ℝ] NativeE 3 :=
  coframeField ((A).domain i) ((g).tensor i) ((g).symmetric i) ((g).positive i)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis x

def frame (i : (A).Chart) (x : E) : F ≃L[ℝ] NativeE 12 :=
  ((ContinuousLinearEquiv.refl ℝ HilbertSU2).prodCongr
    ((tangentCoframe S hS side i x).arrowCongr (ContinuousLinearEquiv.refl ℝ HilbertSU2))).trans readout

theorem frame_apply (i : (A).Chart) (x : E) (v : F) :
    frame S hS side i x v = readout (v.1,v.2.comp (tangentCoframe S hS side i x).symm.toContinuousLinearMap) := rfl

theorem frame_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fun x => (frame S hS side i x).toContinuousLinearMap) ((A).domain i) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have hc : ContDiffOn ℝ ∞ (fun x => (tangentCoframe S hS side i x).symm.toContinuousLinearMap)
      ((A).domain i) :=
    coframeField_inverse_smooth ((A).domain i) ((g).tensor i) ((g).symmetric i) ((g).positive i)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ((g).smooth i)
  have hv : ContDiffOn ℝ ∞ (fun x => v.2.comp (tangentCoframe S hS side i x).symm.toContinuousLinearMap)
      ((A).domain i) := contDiffOn_const.clm_comp hc
  have hp : ContDiffOn ℝ ∞ (fun x => (v.1,v.2.comp (tangentCoframe S hS side i x).symm.toContinuousLinearMap))
      ((A).domain i) := contDiffOn_const.prodMk hv
  exact readout.contDiff.comp_contDiffOn hp

theorem frame_inverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fun x => (frame S hS side i x).symm.toContinuousLinearMap) ((A).domain i) := by
  intro x hx
  have h := (contDiffAt_map_inverse (frame S hS side i x)).comp_contDiffWithinAt x
    (frame_smooth S hS side i x hx)
  have he : (ContinuousLinearMap.inverse ∘ (fun y => (frame S hS side i y).toContinuousLinearMap)) =
      (fun y => (frame S hS side i y).symm.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv (frame S hS side i y)
  rwa [he] at h

/-- Scalar and true metric-orthonormal covector slots, using the original su2 trace metric. -/
theorem frame_norm_sq (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) (v : F) :
    ‖frame S hS side i x v‖^2 = ‖v.1‖^2 +
      ∑ j : Fin 3, ‖v.2 (actualTangentFrame g i x j)‖^2 := by
  rw [frame_apply,readout_norm_sq,Fin.sum_univ_succ]
  simp only [slots_zero,slots_succ,LinearIsometryEquiv.norm_map,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (tangentCoframe S hS side i x).symm (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      actualTangentFrame g i x j from
    coframeField_inverse_basis ((A).domain i) ((g).tensor i) ((g).symmetric i) ((g).positive i)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis x hx j]

def density (i : (A).Chart) : E → ℝ := originalBoundaryDensity S hS side i

theorem density_positive (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) :
    0 < density S hS side i x := by
  have ho : (0:ℝ) < (A).order i := by exact_mod_cast (A).order_pos i
  exact mul_pos (inv_pos.mpr ho) (I06956.metricDensity_positive g i x hx)

theorem density_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (density S hS side i) ((A).domain i) :=
  contDiffOn_const.mul (I06956.metricDensity_smooth g i)

def halfDensity (i : (A).Chart) (x : E) : ℝ := Real.sqrt (density S hS side i x)

theorem halfDensity_positive (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) :
    0 < halfDensity S hS side i x := Real.sqrt_pos.mpr (density_positive S hS side i x hx)

theorem halfDensity_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (halfDensity S hS side i) ((A).domain i) :=
  (density_smooth S hS side i).sqrt (fun x hx => (density_positive S hS side i x hx).ne')

def physical (i : (A).Chart) (x : E) : F →L[ℝ] NativeE 12 :=
  halfDensity S hS side i x • (frame S hS side i x).toContinuousLinearMap

def physicalInverse (i : (A).Chart) (x : E) : NativeE 12 →L[ℝ] F :=
  (halfDensity S hS side i x)⁻¹ • (frame S hS side i x).symm.toContinuousLinearMap

theorem physical_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (physical S hS side i) ((A).domain i) :=
  by
    apply contDiffOn_clm_apply.mpr
    intro v
    change ContDiffOn ℝ ∞ (fun x => halfDensity S hS side i x • frame S hS side i x v) ((A).domain i)
    exact (halfDensity_smooth S hS side i).smul
      ((frame_smooth S hS side i).clm_apply contDiffOn_const)

theorem physicalInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (physicalInverse S hS side i) ((A).domain i) :=
  by
    apply contDiffOn_clm_apply.mpr
    intro v
    change ContDiffOn ℝ ∞ (fun x => (halfDensity S hS side i x)⁻¹ • (frame S hS side i x).symm v) ((A).domain i)
    exact ((halfDensity_smooth S hS side i).inv
      (fun x hx => (halfDensity_positive S hS side i x hx).ne')).smul
        ((frame_inverse_smooth S hS side i).clm_apply contDiffOn_const)

theorem inverse_physical (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) (v : F) :
    physicalInverse S hS side i x (physical S hS side i x v) = v := by
  simp only [physicalInverse,physical,ContinuousLinearMap.smul_apply,map_smul,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,smul_smul]
  simp only [mul_inv_cancel₀ (halfDensity_positive S hS side i x hx).ne',
    inv_mul_cancel₀ (halfDensity_positive S hS side i x hx).ne',one_smul]

theorem physical_inverse (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) (v : NativeE 12) :
    physical S hS side i x (physicalInverse S hS side i x v) = v := by
  simp only [physicalInverse,physical,ContinuousLinearMap.smul_apply,map_smul,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,smul_smul]
  simp only [mul_inv_cancel₀ (halfDensity_positive S hS side i x hx).ne',
    inv_mul_cancel₀ (halfDensity_positive S hS side i x hx).ne',one_smul]

theorem physical_norm_sq (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) (v : F) :
    ‖physical S hS side i x v‖^2 = density S hS side i x *
      (‖v.1‖^2 + ∑ j : Fin 3, ‖v.2 (actualTangentFrame g i x j)‖^2) := by
  change ‖halfDensity S hS side i x • frame S hS side i x v‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,halfDensity,
    Real.sq_sqrt (density_positive S hS side i x hx).le,frame_norm_sq S hS side i x hx]

end P038.BoundaryPhysicalFrames
