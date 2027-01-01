import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPolarInteriorSeed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG01.IncomingSign
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "I2" => 𝓡 2
local notation "I1" => (modelWithCornersSelf ℝ ℝ)
local notation "A" => SurfaceAngleTimeModel

def ct08PolarPlaneTime : E2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun z => z 0
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
def ct08PolarPlaneAngle : E2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun z => -(z 1)
    map_add' := by intro u v; change -(u 1 + v 1) = -(u 1) + -(v 1); ring
    map_smul' := by intro c u; change -(c * u 1) = c * -(u 1); ring }
def ct08PolarPlaneCenter : E2 :=
  WithLp.toLp 2 ![(ct08ActualIncomingPolarSeed x d).2.val,0]

def ct08PolarPlaneTimeLift (z : E2) : negativeSeamTimeOpen d.disk := by
  classical
  exact if h : ct08PolarPlaneTime z ∈ negativeSeamTimeOpen d.disk then
    ⟨ct08PolarPlaneTime z,h⟩ else (ct08ActualIncomingPolarSeed x d).2

def ct08PolarPlaneParameter (z : E2) : ℝ × negativeSeamTimeOpen d.disk :=
  (ct08PolarPlaneAngle z,ct08PolarPlaneTimeLift x d z)

theorem ct08_polar_plane_parameter_center :
    ct08PolarPlaneParameter x d (ct08PolarPlaneCenter x d) = ct08ActualIncomingPolarSeed x d := by
  apply Prod.ext
  · simp [ct08PolarPlaneParameter,ct08PolarPlaneAngle,ct08PolarPlaneCenter,ct08ActualIncomingPolarSeed]
  · apply Subtype.ext
    unfold ct08PolarPlaneParameter ct08PolarPlaneTimeLift
    have h : ct08PolarPlaneTime (ct08PolarPlaneCenter x d) ∈ negativeSeamTimeOpen d.disk :=
      (ct08ActualIncomingPolarSeed x d).2.property
    simp [h]
    rfl

private theorem ct08_polar_plane_time_germ :
    ((Subtype.val : ↥(negativeSeamTimeOpen d.disk) → ℝ) ∘ ct08PolarPlaneTimeLift x d)
      =ᶠ[𝓝 (ct08PolarPlaneCenter x d)] ct08PolarPlaneTime := by
  have h : ct08PolarPlaneTime (ct08PolarPlaneCenter x d) ∈ negativeSeamTimeOpen d.disk :=
    (ct08ActualIncomingPolarSeed x d).2.property
  have o := (negativeSeamTimeOpen d.disk).isOpen.preimage ct08PolarPlaneTime.continuous
  filter_upwards [o.mem_nhds h] with z hz
  change ct08PolarPlaneTime z ∈ negativeSeamTimeOpen d.disk at hz
  simp [ct08PolarPlaneTimeLift,hz]

private theorem ct08_polar_plane_time_smooth :
    ContMDiffAt I2 I1 ∞ (ct08PolarPlaneTimeLift x d) (ct08PolarPlaneCenter x d) := by
  apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
  exact (ct08PolarPlaneTime.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (ct08_polar_plane_time_germ x d)

theorem ct08_polar_plane_parameter_smooth :
    ContMDiffAt I2 A ∞ (ct08PolarPlaneParameter x d) (ct08PolarPlaneCenter x d) :=
  (ct08PolarPlaneAngle.contDiff.contMDiff.contMDiffAt).prodMk (ct08_polar_plane_time_smooth x d)

private theorem ct08_polar_plane_time_derivative :
    mfderiv I2 I1 (ct08PolarPlaneTimeLift x d) (ct08PolarPlaneCenter x d) = ct08PolarPlaneTime := by
  let C := ct08PolarPlaneCenter x d
  let K := ct08PolarPlaneTimeLift x d
  have p := ct08_polar_plane_time_smooth x d
  have sv : ContMDiff I1 I1 ∞ (Subtype.val : ↥(negativeSeamTimeOpen d.disk) → ℝ) :=
    contMDiff_subtype_val
  have h := mfderiv_comp C ((sv _).mdifferentiableAt (by simp)) (p.mdifferentiableAt (by simp))
  have eq := (ct08_polar_plane_time_germ x d).mfderiv_eq (I:=I2) (I':=I1)
  rw [eq] at h
  have tDer : mfderiv I2 I1 ct08PolarPlaneTime C = ct08PolarPlaneTime := by
    ext u
    rw [mfderiv_eq_fderiv,ct08PolarPlaneTime.fderiv]
    rfl
  rw [tDer] at h
  have idL : mfderiv I1 I1 (Subtype.val : ↥(negativeSeamTimeOpen d.disk) → ℝ) (K C) =
      ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext (actualOpenTime_mfderiv_val _ _)
  rw [idL] at h
  ext u
  have hu := congrArg (fun T : E2 →L[ℝ] ℝ => T u) h
  change ct08PolarPlaneTime u = mfderiv I2 I1 K C u at hu
  exact hu.symm

theorem ct08_polar_plane_parameter_derivative_frame (i : Fin 2) :
    mfderiv I2 A (ct08PolarPlaneParameter x d) (ct08PolarPlaneCenter x d)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) = originalSurfaceTimeAngularFrame i := by
  have aSmooth : ContMDiffAt I2 I1 ∞ ct08PolarPlaneAngle (ct08PolarPlaneCenter x d) :=
    ct08PolarPlaneAngle.contDiff.contMDiff.contMDiffAt
  have aDer : mfderiv I2 I1 ct08PolarPlaneAngle (ct08PolarPlaneCenter x d) = ct08PolarPlaneAngle := by
    ext u
    rw [mfderiv_eq_fderiv,ct08PolarPlaneAngle.fderiv]
    rfl
  unfold ct08PolarPlaneParameter
  rw [mfderiv_prodMk (aSmooth.mdifferentiableAt (by simp))
    ((ct08_polar_plane_time_smooth x d).mdifferentiableAt (by simp)),ct08_polar_plane_time_derivative,aDer]
  change (ct08PolarPlaneAngle (EuclideanSpace.basisFun (Fin 2) ℝ i),
    ct08PolarPlaneTime (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
  fin_cases i <;> simp [ct08PolarPlaneAngle,ct08PolarPlaneTime,originalSurfaceTimeAngularFrame]

#print axioms ct08_polar_plane_parameter_center
#print axioms ct08_polar_plane_parameter_smooth
#print axioms ct08_polar_plane_parameter_derivative_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
