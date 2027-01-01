import GP031059ClockedChartVelocityContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane

def capAngleRaw (p : ℝ × capAttachmentTimeOpen x d) : S := (literalOuterAngleCap x d G p).val
theorem capAngleRaw_smooth : ContMDiff J boundaryModel ∞ (capAngleRaw x d G) :=
  contMDiff_subtype_val.comp (literalOuterAngleCap_smooth x d G)
def angleChartMap (e : SC) : ℝ × capAttachmentTimeOpen x d → Plane := (e.extend boundaryModel) ∘ capAngleRaw x d G
def swapAxes : Plane →L[ℝ] ℝ×ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun z => (z 1,z 0)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }
def angleChartMatrix (e : SC) (p : ℝ × capAttachmentTimeOpen x d) : Plane →L[ℝ] Plane :=
  (mfderiv J I2 (angleChartMap x d G e) p).comp swapAxes
def angleChartDensity (e : SC) (p : ℝ × capAttachmentTimeOpen x d) : ℝ :=
  LinearMap.det (angleChartMatrix x d G e p).toLinearMap
theorem angleChartMatrix_at (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    angleChartMatrix x d G e p = (seifertChartCol x e (capAngleRaw x d G p)).comp
      ((mfderiv J boundaryModel (capAngleRaw x d G) p).comp swapAxes) := by
  unfold angleChartMatrix angleChartMap seifertChartCol
  rw [mfderiv_comp p ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).mdifferentiableAt (by simp)) ((capAngleRaw_smooth x d G p).mdifferentiableAt (by simp))]
  rfl
theorem angleChartDensity_cont (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    ContinuousAt (angleChartDensity x d G e) p := by
  have hf : ContMDiffAt J I2 ∞ (angleChartMap x d G e) p :=
    (OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).comp p (capAngleRaw_smooth x d G p)
  have col (v : Plane) (i : Fin 2) : ContinuousAt (fun q => (angleChartMatrix x d G e q v) i) p :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) : Plane →L[ℝ] ℝ).continuous.continuousAt.comp (clockedVelocity_continuousAt x d _ p (swapAxes v) hf)
  unfold angleChartDensity
  simp_rw [det_eq_coordinate_formula]
  exact ((col _ _).mul (col _ _)).sub ((col _ _).mul (col _ _))
theorem angleChartDensity_change (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source ∩ f.source) :
    ∃ r > (0:ℝ), angleChartDensity x d G f p = r * angleChartDensity x d G e p := by
  let T := transitionDerivative e f ((e.extend boundaryModel) (capAngleRaw x d G p))
  obtain ⟨pos,eq⟩ := trueChartChain x e f he hf _ hp
  refine ⟨LinearMap.det T.toLinearMap,pos,?_⟩
  have ec : angleChartMatrix x d G f p = T.comp (angleChartMatrix x d G e p) := by
    rw [angleChartMatrix_at x d G e he p hp.1, angleChartMatrix_at x d G f hf p hp.2]
    ext1 v; exact eq _
  unfold angleChartDensity
  rw [ec]; exact LinearMap.det_comp _ _
#print axioms angleChartDensity_cont
#print axioms angleChartDensity_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
