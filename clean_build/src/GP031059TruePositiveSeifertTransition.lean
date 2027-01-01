import GP031059ActualCapGeneratorSign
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
def seifertChartCol (e : SC) (z : S) : Plane →L[ℝ] Plane :=
  mfderiv boundaryModel I2 (e.extend boundaryModel) z
theorem trueChartChain (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts) (z : S) (hz : z ∈ e.source ∩ f.source) :
    let y := (e.extend boundaryModel) z
    0 < LinearMap.det (transitionDerivative e f y).toLinearMap ∧
    ∀ v, seifertChartCol x f z v = transitionDerivative e f y (seifertChartCol x e z v) := by
  let O := (sourceCapSurface x).core.orientation
  let U := e.source ∩ f.source
  let E := e.extend boundaryModel
  let F := f.extend boundaryModel
  let D := boundaryModel.extendCoordChange e f
  have op : IsOpen U := e.open_source.inter f.open_source
  have hu : U ∈ 𝓝 z := op.mem_nhds hz
  have hE {p : S} (hp : p ∈ e.source) : p ∈ E.source := by simpa only [E,OpenPartialHomeomorph.extend_source] using hp
  have hF {p : S} (hp : p ∈ f.source) : p ∈ F.source := by simpa only [F,OpenPartialHomeomorph.extend_source] using hp
  have ds (p : S) (hp : p ∈ U) : E p ∈ D.source := by
    refine ⟨E.map_source (hE hp.1),?_⟩
    change E.symm (E p) ∈ F.source
    rw [E.left_inv (hE hp.1)]; exact hF hp.2
  have eq : (F : S → Plane) =ᶠ[𝓝 z] (D ∘ E) := by
    filter_upwards [hu] with p hp
    change F p = F (E.symm (E p))
    rw [E.left_inv (hE hp.1)]
  have d1 : ContDiffOn ℝ ∞ D D.source := boundaryModel.contDiffOn_extendCoordChange (O.smooth he) (O.smooth hf)
  have du : MDifferentiableWithinAt I2 I2 D D.source (E z) :=
    ((contMDiffOn_iff_contDiffOn.mpr d1) _ (ds z hz)).mdifferentiableWithinAt (by simp)
  have de : MDifferentiableAt boundaryModel I2 E z := (OpenPartialHomeomorph.contMDiffAt_extend (O.smooth he) hz.1).mdifferentiableAt (by simp)
  have chain := mfderivWithin_comp z du de.mdifferentiableWithinAt ds (op.uniqueMDiffOn z hz)
  rw [mfderivWithin_of_mem_nhds hu,mfderivWithin_of_mem_nhds hu] at chain
  have hd : (mfderivWithin I2 I2 D D.source (E z) : Plane →L[ℝ] Plane) = transitionDerivative e f (E z) := mfderivWithin_eq_fderivWithin
  rw [hd] at chain
  have eq' := eq.mfderiv_eq (I:=boundaryModel) (I':=I2)
  refine ⟨O.positive e he f hf (E z) (ds z hz),?_⟩
  intro v
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) (eq'.trans chain)
#print axioms trueChartChain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
