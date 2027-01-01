import P053E29OriginalPhysicalCylinderOrbitTypes
import P053E29OriginalQuotientAtlasAllRefinement
import P053E29OriginalRefinedDeckOrientation
import P053E29OriginalIncomingCylinderOrientation
import P037ProductOriented
/-! The literal original incoming physical cylinder, using precisely
P037's positive boundary/time charts restricted to true finite orbit
windows. Original coordinates and physical orientation are retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCylinderAtlas
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open P043PhysicalCylinderProjection.Incoming

def oldCharts := P037OrientedGeometry.charts SphereTimeModel
  incomingCylinderChartE4 incomingCylinderData

theorem oldCharts_cover : ∀p : IncomingCylinder,∃i,p∈(oldCharts i).source :=
  P037OrientedGeometry.charts_cover SphereTimeModel incomingCylinderChartE4
    incomingCylinderData incomingCylinderCharts_cover

variable (n : ℕ) [NeZero n]
local notation "F" => incomingCylinderFiniteDiffeomorph n

/-- Existing positive physical cylinder coordinates, with source restricted
to a full-axis invariant neighborhood or a regular single sheet. -/
def charts := P043QuotientAtlasAllRefinement.charts SphereTimeModel oldCharts F
  (action_zero n) (action_add n) (orbit_type n)

abbrev ChartIndex := P043QuotientAtlasAllRefinement.Index SphereTimeModel oldCharts

def oldChartIndex (p : ChartIndex) :=
  P043QuotientAtlasAllRefinement.oldIndex SphereTimeModel oldCharts p

theorem chart_original (p : ChartIndex) (q : IncomingCylinder) :
    charts n p q=oldCharts (oldChartIndex p) q := rfl

theorem inverse_original (p : ChartIndex) (z : NativeE 4) :
    (charts n p).symm z=(oldCharts (oldChartIndex p)).symm z := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (gamma : ℝ) (hgamma : 0<gamma) (hwidth : gamma≤capAttachmentWidth x d)

include x d gamma hgamma hwidth in
/-- The preserved actual physical orientation, read through the original
P037 sign refinement. No orientation of a reparametrized cap is used. -/
theorem oldCharts_orientation : ∀k i j z,
    z∈(globalDeckChange SphereTimeModel oldCharts F k i j).source →
      0<(fderiv ℝ (globalDeckChange SphereTimeModel oldCharts F k i j) z).det := by
  refine P043RotationRefinedDeckOrientation.positive SphereTimeModel incomingCylinderChartE4
    incomingCylinderData.sign incomingCylinderData.locally_constant F ?_
  intro k i j p hi hj
  have hleft : (incomingCylinderChartE4 i).symm.toPartialEquiv
      ((incomingCylinderChartE4 i).toPartialEquiv p) = p :=
    (incomingCylinderChartE4 i).left_inv hi
  have hz : incomingCylinderChartE4 i p∈
      (globalDeckChange SphereTimeModel incomingCylinderChartE4 F k i j).source := by
    refine ⟨⟨(incomingCylinderChartE4 i).map_source hi,mem_univ _⟩,?_⟩
    change F k ((incomingCylinderChartE4 i).symm (incomingCylinderChartE4 i p))∈
      (incomingCylinderChartE4 j).source
    rw [hleft]
    exact hj
  have h := P037IncomingCylinderOrientation.global_chart x d gamma hgamma hwidth n k i j
    (incomingCylinderChartE4 i p) hz
  change 0 < incomingCylinderSign j
      (incomingCylinderChartE4 j (F k ((incomingCylinderChartE4 i).symm (incomingCylinderChartE4 i p)))) *
      (fderiv ℝ (globalDeckChange SphereTimeModel incomingCylinderChartE4 F k i j)
        (incomingCylinderChartE4 i p)).det * incomingCylinderSign i (incomingCylinderChartE4 i p) at h
  rw [hleft] at h
  exact h

def coverData : P043LocalQuotientAtlas.CoverData SphereTimeModel (charts n) F (UnitS3×ℝ) :=
  P043QuotientAtlasAllRefinement.data SphereTimeModel oldCharts F
    oldCharts_cover (action_zero n) (action_add n) (orbit_type n)
    (projection n) (projection_continuous n) (projection_open n) (projection_surjective n)
    (projection_deck n) (projection_fibres n)
    (oldCharts_orientation n x d gamma hgamma hwidth)

def atlas : NativeAtlasData (UnitS3×ℝ) :=
  P043LocalQuotientAtlas.atlas SphereTimeModel (charts n) F (coverData n x d gamma hgamma hwidth)

def laws : NativeAtlasLaws (atlas n x d gamma hgamma hwidth) :=
  P043LocalQuotientAtlas.laws SphereTimeModel (charts n) F (coverData n x d gamma hgamma hwidth)

theorem projection_original (p : ChartIndex) (z : NativeE 4) :
    (atlas n x d gamma hgamma hwidth).projection p z=
      projection n ((oldCharts (oldChartIndex p)).symm z) := rfl

#print axioms oldCharts_orientation
#print axioms coverData
#print axioms laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCylinderAtlas
