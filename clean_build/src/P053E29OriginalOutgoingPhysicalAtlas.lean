import P053E29OriginalOutgoingPhysicalOpen
import P053E29OriginalOutgoingPhysicalOrbitTypes
import P053E29OriginalQuotientAtlasAllRefinement
import P053E29OriginalRefinedDeckOrientation
import P043OutgoingPhysicalPosting
import P053E29OriginalOutgoingOriented
import P037OutgoingDeckOrientation
/-! Actual outgoing finite-quotient uniformizers. Every chart function is
an existing oriented P037 chart; its source is restricted to a proven
finite orbit window. The physical projection and finite deck action are
unchanged, including all branch-axis points and the full auxiliary tail. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG41Original
open P037NativeAtlas P037OriginalFlat P037ActualNative

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "P" => outgoingNativeToPhysical x d n hn
local notation "G" => actualOutgoingAuxiliaryAction x d n hn
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "A" => P037OutgoingCalibration.calibration x d n hn S anchor B hS

local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn

def oldCharts :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P037OrientedGeometry.charts (𝓡 4) C A

theorem oldCharts_cover :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀p : N,∃i,p∈(oldCharts x d n hn S anchor B hS i).source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P037OrientedGeometry.charts_cover (𝓡 4) C A
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)

theorem base_value (k : ZMod n) (p : N) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    F k p=(G).act k p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  change nativeIterateHomeomorph (outgoingActualPositiveDeckHomeomorph x d n hn) k.val p=_
  exact nativeIterateHomeomorph_apply _ _ _

theorem base_zero :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀p : N,F 0 p=p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro p
  rw [base_value]
  exact (G).zero p

theorem base_add :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀k l p,F (k+l) p=F k (F l p) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro k l p
  simp only [base_value]
  exact (G).add k l p

theorem base_orbit_type :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀p : N,(∀k,F k p=p) ∨ Injective (fun k => F k p) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro p
  simpa only [base_value] using orbit_type x d n hn p

theorem projection_base :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀k p,P (F k p)=P p := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro k p
  rw [base_value]
  exact outgoingNativeToPhysical_cyclicAction x d n hn k p

theorem projection_base_fibres :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀p q : N,P p=P q ↔ ∃k,F k p=q := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  intro p q
  simpa only [base_value] using physical_fibres x d n hn p q

/-- Read the original calibrated finite-deck orientation in the existing
positive chart refinement. This is not a new orientation assumption. -/
theorem oldCharts_orientation :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀k i j z,z∈(globalDeckChange (𝓡 4) (oldCharts x d n hn S anchor B hS) F k i j).source →
      0<(fderiv ℝ (globalDeckChange (𝓡 4) (oldCharts x d n hn S anchor B hS) F k i j) z).det := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  refine P043RotationRefinedDeckOrientation.positive (𝓡 4) C (A).sign (A).locally_constant F ?_
  intro k i j p hi hj
  have hz : C i p∈(globalDeckChange (𝓡 4) C F k i j).source := by
    refine ⟨⟨(C i).map_source hi,mem_univ _⟩,?_⟩
    change F k ((C i).symm (C i p))∈(C j).source
    rw [P043LocalQuotientAtlas.chart_left (𝓡 4) C i p hi]
    exact hj
  have h := P037OutgoingDeckOrientation.global_chart x d n hn S anchor B hS k i j (C i p) hz
  change 0<P037OutgoingCalibration.coordinateSign x d n hn j
      (C j (F k ((C i).symm (C i p)))) *
      (fderiv ℝ (globalDeckChange (𝓡 4) C F k i j) (C i p)).det *
      P037OutgoingCalibration.coordinateSign x d n hn i (C i p) at h
  rw [P043LocalQuotientAtlas.chart_left (𝓡 4) C i p hi] at h
  exact h

/-- Existing full cap/tail chart functions on their finite orbit windows. -/
def charts :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P043QuotientAtlasAllRefinement.charts (𝓡 4) (oldCharts x d n hn S anchor B hS) F
    (base_zero x d n hn S anchor B hS)
    (base_add x d n hn S anchor B hS) (base_orbit_type x d n hn S anchor B hS)

/-- No geometric supplier remains: full fibres, local orders, true deck
arrows, coverage and positive orientation are all derived above. -/
def coverData :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    P043LocalQuotientAtlas.CoverData (𝓡 4) (charts x d n hn S anchor B hS) F X := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043QuotientAtlasAllRefinement.data (𝓡 4) (oldCharts x d n hn S anchor B hS) F
    (oldCharts_cover x d n hn S anchor B hS) (base_zero x d n hn S anchor B hS)
    (base_add x d n hn S anchor B hS) (base_orbit_type x d n hn S anchor B hS)
    P (outgoingNativeToPhysical_continuous x d n hn) (physical_projection_open x d n hn)
    (outgoingNativeToPhysical_surjective x d n hn) (projection_base x d n hn S anchor B hS)
    (projection_base_fibres x d n hn S anchor B hS) (oldCharts_orientation x d n hn S anchor B hS)

def atlas : NativeAtlasData X := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043LocalQuotientAtlas.atlas (𝓡 4) (charts x d n hn S anchor B hS) F
    (coverData x d n hn S anchor B hS)

def laws : NativeAtlasLaws (atlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043LocalQuotientAtlas.laws (𝓡 4) (charts x d n hn S anchor B hS) F
    (coverData x d n hn S anchor B hS)

theorem atlas_dimension : (atlas x d n hn S anchor B hS).dimension=4 := rfl

#print axioms oldCharts_orientation
#print axioms coverData
#print axioms laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
