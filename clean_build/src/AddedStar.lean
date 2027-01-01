import CoreArrow
import ProjectionMove
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 10300

open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace Knot036.Added
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualEndHodgeTransport
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P026OriginalContext P030ExactHodge GG28Construction P026Hodge P037Hodge P037BandFields
open Knot036.Cutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
  (V : D.native.Chart → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
local notation "H" => selectedHodgeTwo x d n S hn g D M V

theorem selected_star (i : D.native.Chart) (z : E4)
    (A : E4 [⋀^Fin 2]→L[ℝ] V i) :
    (H).star i z A = calibratedHodge nativeBasis (M.metric.tensor i z) 1 A := by
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [calibratedHodge_coefficients]
  have h := selectedStar_coefficients x d n S hn g D M V i z A
  change actualTwoFormFrameCoefficient ((H).star i z A) nativeBasis =
      tensorHodgeCoefficients nativeBasis (M.metric.tensor i z) A at h
  rw [h]
  unfold tensorHodgeCoefficients calibratedCoefficients inverseGramHodge
  simp only [one_mul]

variable (D' : GG07Data x d n S hn) (M' : GG08Data x d n S hn g D')
  (W : D'.native.Chart → Type*) [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]
local notation "H'" => selectedHodgeTwo x d n S hn g D' M' W

theorem selected_copy (i : D.native.Chart) (z : E4) (j : D'.native.Chart) (y : E4)
    (L : E4 ≃L[ℝ] E4) (J : W j ≃ₗᵢ[ℝ] V i)
    (ht : 0 < L.toLinearMap.det)
    (hm : ∀ a b, M'.metric.tensor j y (L a) (L b) = M.metric.tensor i z a b) :
    StarCopy (H) i z (H') j y L J := by
  intro t
  rw [selected_star,selected_star]
  exact calibrated_copy (M.metric.tensor i z) (M'.metric.tensor j y) L J ht hm t

theorem derivative_univ {X : Type*} [TopologicalSpace X] (A : NativeAtlasData X)
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    (A.derivative a z).toContinuousLinearMap = fderiv ℝ (A.arrow a) z :=
  (A.derivative_eq a z hz).trans (fderivWithin_of_isOpen (A.arrowDomain_open a) hz)

theorem slope_arrow {X : Type*} [TopologicalSpace X] (A : NativeAtlasData X)
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a)
    (k l : A.Chart) (hk : A.sourceChart a = k) (hl : A.targetChart a = l)
    (y : A.Model) (hy : A.arrow a z = y)
    (f : X → ℝ) (h : DifferentiableAt ℝ (fun r => f (A.projection l r)) y) (v : A.Model) :
    fderiv ℝ (fun r => f (A.projection l r)) y (A.derivative a z v) =
      fderiv ℝ (fun r => f (A.projection k r)) z v := by
  subst k l y
  have hZ := (A.arrowDomain_open a).mem_nhds hz
  have hφ := ((A.arrow_smooth a).contDiffAt hZ).differentiableAt (by simp)
  have hh : (fun r => f (A.projection (A.sourceChart a) r)) =ᶠ[𝓝 z]
      (fun r => f (A.projection (A.targetChart a) r)) ∘ A.arrow a := by
    filter_upwards [hZ] with b hb
    exact congrArg f (A.arrow_projection a b hb).symm
  rw [hh.fderiv_eq, fderiv_comp z h hφ, ← derivative_univ A a z hz]
  rfl

#print axioms selected_star
#print axioms selected_copy
#print axioms derivative_univ
#print axioms slope_arrow
end Knot036.Added
end
