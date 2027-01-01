import TE09NormalDensity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualNormal

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion


open GP031067Consumer GP041070


open TE09PhysicalNormal TE09NormalDensity GP041071 GP041073 GP031059
local instance : IsManifold (𝓡 2) ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1

/-- The original normal quotient receives a positive smooth atlas from the proved
fixed-complement frames and the existing tangent-first area calibration. -/
def atlasFor (P : GP03Data x d n S hn D7) :
    TE09.OrientedBundleAtlas
      (physicalNormalFiber x d n S : OriginalSigma x d S.completion → Type _) :=
  (actualFrameCover x d n S hn D7 P).orientedAtlas
    (actualNormalForm x d n S hn D7 P)
    (actualNormalForm_ne_zero x d n S hn D7 P)
    (actualFrameCover_volume_continuous x d n S hn D7 P)
    (TE09.positiveBaseAtlas (actualSurfaceOrientation x d n S hn D7 P))

/-- The atlas is instantiated by the original GP03 producer, with no new geometry hypothesis. -/
def normalAtlas : TE09.OrientedBundleAtlas
    (physicalNormalFiber x d n S : OriginalSigma x d S.completion → Type _) :=
  atlasFor x d n S hn D7 (GP03.actual x d n S hn D7)

theorem atlasFor_calibrated (P : GP03Data x d n S hn D7)
    (i : (atlasFor x d n S hn D7 P).Index) (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((atlasFor x d n S hn D7 P).chart i).base.source) :
    0 < actualNormalForm x d n S hn D7 P y
      (TE09.LocalFrame.basis (((atlasFor x d n S hn D7 P).chart i).frame y)) :=
  (actualFrameCover x d n S hn D7 P).orientedAtlas_calibrated
    (actualNormalForm x d n S hn D7 P)
    (actualNormalForm_ne_zero x d n S hn D7 P)
    (actualFrameCover_volume_continuous x d n S hn D7 P)
    (TE09.positiveBaseAtlas (actualSurfaceOrientation x d n S hn D7 P)) i y hy

theorem normalAtlas_calibrated
    (i : (normalAtlas x d n S hn D7).Index) (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((normalAtlas x d n S hn D7).chart i).base.source) :
    0 < actualNormalForm x d n S hn D7 (GP03.actual x d n S hn D7) y
      (TE09.LocalFrame.basis (((normalAtlas x d n S hn D7).chart i).frame y)) :=
  atlasFor_calibrated x d n S hn D7 (GP03.actual x d n S hn D7) i y hy

/-- Any original positive tangent basis followed by a produced normal basis is
positive for the original ambient top form. -/
theorem positive_ambient_adaptedBasis
    (i : (normalAtlas x d n S hn D7).Index) (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((normalAtlas x d n S hn D7).chart i).base.source)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    0 < (actualAmbientOrientation x d n S hn D7 (GP03.actual x d n S hn D7)).topForm y.val
      (adaptedBasis x d n S hn D7 (GP03.actual x d n S hn D7) y b
        (TE09.LocalFrame.basis (((normalAtlas x d n S hn D7).chart i).frame y))) := by
  rw [← actualNormalForm_calibration]
  exact mul_pos
    ((actualSurfaceOrientation_ray x d n S hn D7 (GP03.actual x d n S hn D7) y b).mpr hb)
    (normalAtlas_calibrated x d n S hn D7 i y hy)

/-- Direct readback to the literal physical quotient-frame orientation. -/
theorem positive_physical_quotient_frame
    (i : (normalAtlas x d n S hn D7).Index) (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((normalAtlas x d n S hn D7).chart i).base.source)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    positiveQuotientFrame x d S.completion y.val
      (adaptedBasis x d n S hn D7 (GP03.actual x d n S hn D7) y b
        (TE09.LocalFrame.basis (((normalAtlas x d n S hn D7).chart i).frame y))) :=
  (actualAmbientOrientation_ray x d n S hn D7 (GP03.actual x d n S hn D7) y.val _).mp
    (positive_ambient_adaptedBasis x d n S hn D7 i y hy b hb)

/-- The base coordinates of the physical normal atlas are positive in the original surface. -/
theorem normalAtlas_base_calibrated
    (i : (normalAtlas x d n S hn D7).Index) (y : OriginalSigma x d S.completion)
    (hy : y ∈ ((normalAtlas x d n S hn D7).chart i).base.source) :
    actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y
      (fun k => (TE09.SmoothBaseChart.tangentFrame
        (⟨((normalAtlas x d n S hn D7).chart i).base,
          ((normalAtlas x d n S hn D7).chart i).base_smooth⟩ :
            TE09.SmoothBaseChart (OriginalSigma x d S.completion)) y).symm
            (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
  apply (actualSurfaceOrientation_ray x d n S hn D7 (GP03.actual x d n S hn D7) y _).mp
  exact (actualFrameCover x d n S hn D7 (GP03.actual x d n S hn D7)).orientedAtlas_base_calibrated
    (actualNormalForm x d n S hn D7 (GP03.actual x d n S hn D7))
    (actualNormalForm_ne_zero x d n S hn D7 (GP03.actual x d n S hn D7))
    (actualFrameCover_volume_continuous x d n S hn D7 (GP03.actual x d n S hn D7))
    (actualSurfaceOrientation x d n S hn D7 (GP03.actual x d n S hn D7)) i y hy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualNormal

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualNormal.normalAtlas
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualNormal.positive_physical_quotient_frame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09ActualNormal.normalAtlas_base_calibrated
