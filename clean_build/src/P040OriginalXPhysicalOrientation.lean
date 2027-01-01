import P040GP02GlobalSmoothOrientation
import P040SmoothOrientationPositiveBasis
import P040OriginalXActualTube

universe uRaw36

/-! The actual original GP02 physical orientation, on the exact original
X quotient atlas used by its new GC02/DG02 tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 P040Orientation
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold

/-- Same quotient, same physical positive ray, realized by the original
three local orientation patches and an actual smooth partition of unity. -/
def originalXPhysicalTopForm : SmoothOrientation (n:=4) XX :=
  Classical.choose (P040OriginalXOrientation.actualSmoothOrientation_exists x d raw.completion
    (actualGP01 x d n raw))

lemma originalXPhysicalTopForm_positive (p : XX) (v : Fin 4 → E4) :
    0 < (originalXPhysicalTopForm x d n raw).topForm p v ↔
      positiveQuotientFrame x d raw.completion p v :=
  Classical.choose_spec (P040OriginalXOrientation.actualSmoothOrientation_exists x d raw.completion
    (actualGP01 x d n raw)) p v

def originalXPhysicalOrientation : TauCeti.Manifold.Orientation I4 XX (Fin 4) :=
  topFormManifoldOrientation (originalXPhysicalTopForm x d n raw)

lemma originalXPhysicalOrientation_at (p : XX) :
    (originalXPhysicalOrientation x d n raw).toVectorBundleOrientation p =
      topFormOrientationAt (originalXPhysicalTopForm x d n raw) p :=
  topFormManifoldOrientation_at (originalXPhysicalTopForm x d n raw) p

lemma originalXPhysicalOrientation_positive_coordinates (p : XX)
    (L : E4 ≃L[ℝ] TangentSpace I4 p)
    (positive : positiveQuotientFrame x d raw.completion p
      (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i))) :
    Orientation.map (Fin 4) L.symm.toLinearEquiv
      ((originalXPhysicalOrientation x d n raw).toVectorBundleOrientation p) =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
  topFormManifoldOrientation_positive_coordinates (originalXPhysicalTopForm x d n raw) p L
    ((originalXPhysicalTopForm_positive x d n raw p _).mpr positive)

lemma originalXModelOrientation_eq_AD08 :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
      SourceActualCapTangentThomOfModel.capModelOrientation := rfl

#print axioms originalXPhysicalTopForm_positive
#print axioms originalXPhysicalOrientation
#print axioms originalXPhysicalOrientation_positive_coordinates
#print axioms originalXModelOrientation_eq_AD08
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
