import P030IncomingOriginalMetric

/-! The incoming positive orientation is the original physical four-volume
pulled through the genuine open-ball inclusion. Its native chart coefficient
is one even on the full source axis. No branching derivative is used there. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open SourceActualIncomingUnknotCollar001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem incomingOriginalTangent_physical_slots (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) (v : E4) :
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4)
      (incomingOriginalChart center z) (incomingOriginalTangent center z hz v) = v := by
  let e := incomingOriginalChart center
  have hv : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) (e z) :=
    (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : incomingCapBall → E4)).contMDiffAt.mdifferentiableAt (by simp)
  have hgerm : (fun w : E4 => (e w).val) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact (openInclusionPartialDiffeomorph_apply (𝓡 4) incomingCapBall center (e w)).symm.trans
      (e.left_inv hw)
  have hm := hgerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hc : (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) (e z)).comp
      (mfderiv (𝓡 4) (𝓡 4) e z) = ContinuousLinearMap.id ℝ E4 := by
    calc
      _ = mfderiv (𝓡 4) (𝓡 4) (fun w : E4 => (e w).val) z :=
        (mfderiv_comp z hv (e.mdifferentiableAt (by simp) hz)).symm
      _ = _ := by
        rw [hm, mfderiv_id]
        rfl
  change ((mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) (e z)).comp
    (incomingOriginalTangent center z hz).toContinuousLinearMap) v = v
  rw [incomingOriginalTangent_coe, hc]
  rfl

theorem originalStandardPhysicalVolume :
    physicalFourVolume (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hBasis : e = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) :=
    EuclideanSpace.basisFun_toBasis (ι := Fin 4) (𝕜 := ℝ)
  have he (k : Fin 4) : e k = incoming909PhysicalBasis k := by
    calc
      e k = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) k :=
        congrArg (fun F : Module.Basis (Fin 4) ℝ E4 => F k) hBasis
      _ = PiLp.single (2 : ENNReal) k (1 : ℝ) :=
        PiLp.basisFun_apply (2 : ENNReal) ℝ (Fin 4) k
      _ = incoming909PhysicalBasis k := by
        change PiLp.single (2 : ENNReal) k (1 : ℝ) =
          WithLp.toLp (2 : ENNReal) (Pi.single (M := fun _ : Fin 4 => ℝ) k (1 : ℝ))
        exact (PiLp.toLp_single (p := (2 : ENNReal)) (β := fun _ : Fin 4 => ℝ) k (1 : ℝ)).symm
  have hId : physicalFourVolume
      (fun k => (ContinuousLinearMap.id ℝ E4) (incoming909PhysicalBasis k)) =
      (ContinuousLinearMap.id ℝ E4).toLinearMap.det := incoming909_frame_jacobian _
  change physicalFourVolume (e : Fin 4 → E4) = 1
  rw [show (e : Fin 4 → E4) = (fun k => incoming909PhysicalBasis k) from funext he]
  simpa using hId

def incomingOriginalNativeOrientation (y : incomingCapBall) :
    TangentSpace (𝓡 4) y [⋀^Fin 4]→L[ℝ] ℝ :=
  physicalFourVolume.compContinuousLinearMap
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) y)

def incomingOriginalNativeBasis (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (incomingOriginalChart center z)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (incomingOriginalTangent center z hz).toLinearEquiv

theorem incomingOriginalNativeOrientation_coefficient (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    incomingOriginalNativeOrientation (incomingOriginalChart center z)
      (incomingOriginalNativeBasis center z hz) = 1 := by
  change physicalFourVolume (fun j =>
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4) (incomingOriginalChart center z)
      (incomingOriginalTangent center z hz (EuclideanSpace.basisFun (Fin 4) ℝ j))) = 1
  simp only [incomingOriginalTangent_physical_slots]
  exact originalStandardPhysicalVolume

theorem incomingOriginalNativeOrientation_nonzero (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    incomingOriginalNativeOrientation (incomingOriginalChart center z) ≠ 0 := by
  intro h
  have hv := incomingOriginalNativeOrientation_coefficient center z hz
  rw [h] at hv
  change (0 : ℝ) = 1 at hv
  exact zero_ne_one hv

theorem incomingOriginalNativeOrientation_sign (center : incomingCapBall) (z : E4)
    (hz : z ∈ (incomingOriginalChart center).source) :
    nativeScalarOrientationSign
      (incomingOriginalNativeOrientation (incomingOriginalChart center z)
        (incomingOriginalNativeBasis center z hz)) = 1 := by
  rw [incomingOriginalNativeOrientation_coefficient]
  norm_num [nativeScalarOrientationSign]

#print axioms incomingOriginalTangent_physical_slots
#print axioms incomingOriginalNativeOrientation_coefficient
#print axioms incomingOriginalNativeOrientation_nonzero
#print axioms incomingOriginalNativeOrientation_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
