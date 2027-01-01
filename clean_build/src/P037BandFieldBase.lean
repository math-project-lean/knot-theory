import P037ActualBandCoordinates
import P037OriginalSignedFlat

/-! Literal exact-band scalar, source-one-form, and genuine SD2 fields.
The coefficient fibre remains the original initial fibre; the same actual
base reflection acts in every tangent slot. The dependent field inverse is
restricted to the actual partial diffeomorphism's source and target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
open P037BandCoordinates P037BandMaps P037BandPoints P037Matching P037Hodge
open P037OutgoingCalibration P037ProductCalibration P037OriginalFlat
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity

/-- The fixed standard native basis, shared with the original native Hodge port. -/
def nativeBasis : Module.Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

universe u v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Packet (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) (σ : ℝ) :=
  V × (E4 →L[ℝ] V) × {A : E4 [⋀^Fin 2]→L[ℝ] V // calibratedHodge nativeBasis g σ A=A}

abbrev Coefficients := V × (E4 →L[ℝ] V) × (E4 [⋀^Fin 2]→L[ℝ] V)

def coefficients {g : E4 →L[ℝ] E4 →L[ℝ] ℝ} {σ : ℝ} (s : Packet (V:=V) g σ) : Coefficients (V:=V) :=
  (s.1,s.2.1,s.2.2.val)

def literalPullback (s : Coefficients (V:=V)) : Coefficients (V:=V) :=
  (s.1,oneFormTransport tangentReflection (LinearIsometryEquiv.refl ℝ V) s.2.1,
    P030GG42Retained.alternatingPullbackEquiv 2 tangentReflection (LinearIsometryEquiv.refl ℝ V) s.2.2)


#print axioms literalPullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
