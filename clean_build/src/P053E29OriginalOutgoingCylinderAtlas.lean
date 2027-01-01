import P053E29OriginalPhysicalCylinderOrbitTypes
import P053E29OriginalQuotientAtlasAllRefinement
import P053E29OriginalRefinedDeckOrientation
import P037OutgoingDeckOrientation
import P037ProductOriented
/-! The literal outgoing physical cylinder in the original positive P037
boundary/time charts. Only chart sources are restricted to the proved
finite orbit windows; every coordinate function and orientation persists. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCylinderAtlas
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open P043PhysicalCylinderProjection.Outgoing

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "C" => outgoingCylinderChartE4 x d n hn
local notation "A" => outgoingCylinderData x d n hn

def oldCharts := P037OrientedGeometry.charts OutgoingNativeProductModel C A

theorem oldCharts_cover : ∀p : OutgoingCylinder x d n,∃i,p∈(oldCharts x d n hn i).source :=
  P037OrientedGeometry.charts_cover OutgoingNativeProductModel C A
    (outgoingCylinderCharts_cover x d hn)

def charts := P043QuotientAtlasAllRefinement.charts OutgoingNativeProductModel
  (oldCharts x d n hn) F
    (action_zero x d n hn) (action_add x d n hn) (orbit_type x d n hn)

abbrev ChartIndex := P043QuotientAtlasAllRefinement.Index OutgoingNativeProductModel (oldCharts x d n hn)

def oldChartIndex (p : ChartIndex x d n hn) :=
  P043QuotientAtlasAllRefinement.oldIndex OutgoingNativeProductModel (oldCharts x d n hn) p

theorem chart_original (p : ChartIndex x d n hn) (q : OutgoingCylinder x d n) :
    charts x d n hn p q=oldCharts x d n hn (oldChartIndex x d n hn p) q := rfl

theorem inverse_original (p : ChartIndex x d n hn) (z : NativeE 4) :
    (charts x d n hn p).symm z=(oldCharts x d n hn (oldChartIndex x d n hn p)).symm z := rfl

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

include S hS anchor B in
theorem oldCharts_orientation : ∀k i j z,
    z∈(globalDeckChange OutgoingNativeProductModel (oldCharts x d n hn) F k i j).source →
      0<(fderiv ℝ (globalDeckChange OutgoingNativeProductModel (oldCharts x d n hn) F k i j) z).det := by
  refine P043RotationRefinedDeckOrientation.positive OutgoingNativeProductModel C (A).sign (A).locally_constant F ?_
  intro k i j p hi hj
  have hleft : (C i).symm.toPartialEquiv ((C i).toPartialEquiv p) = p :=
    (C i).left_inv hi
  have hz : C i p∈(globalDeckChange OutgoingNativeProductModel C F k i j).source := by
    refine ⟨⟨(C i).map_source hi,mem_univ _⟩,?_⟩
    change F k ((C i).symm (C i p))∈(C j).source
    rw [hleft]
    exact hj
  have h := P037OutgoingDeckOrientation.cylinder_global_chart x d n hn S anchor B hS
    k i j (C i p) hz
  change 0 < outgoingCylinderSign x d n hn j (C j (F k ((C i).symm (C i p)))) *
      (fderiv ℝ (globalDeckChange OutgoingNativeProductModel C F k i j) (C i p)).det *
      outgoingCylinderSign x d n hn i (C i p) at h
  rw [hleft] at h
  exact h

def coverData : P043LocalQuotientAtlas.CoverData OutgoingNativeProductModel
    (charts x d n hn) F (UnitS3×ℝ) :=
  P043QuotientAtlasAllRefinement.data OutgoingNativeProductModel (oldCharts x d n hn) F
    (oldCharts_cover x d n hn) (action_zero x d n hn) (action_add x d n hn) (orbit_type x d n hn)
    (projection x d n) (projection_continuous x d n) (projection_open x d n hn)
    (projection_surjective x d n) (projection_deck x d n hn) (projection_fibres x d n hn)
    (oldCharts_orientation x d n hn S hS anchor B)

def atlas : NativeAtlasData (UnitS3×ℝ) :=
  P043LocalQuotientAtlas.atlas OutgoingNativeProductModel (charts x d n hn) F
    (coverData x d n hn S hS anchor B)

def laws : NativeAtlasLaws (atlas x d n hn S hS anchor B) :=
  P043LocalQuotientAtlas.laws OutgoingNativeProductModel (charts x d n hn) F
    (coverData x d n hn S hS anchor B)

theorem projection_original (p : ChartIndex x d n hn) (z : NativeE 4) :
    (atlas x d n hn S hS anchor B).projection p z=
      projection x d n ((oldCharts x d n hn (oldChartIndex x d n hn p)).symm z) := rfl

#print axioms oldCharts_orientation
#print axioms coverData
#print axioms laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCylinderAtlas
