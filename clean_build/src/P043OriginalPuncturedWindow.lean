import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalBoxWithinActualGaugeWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SpecifiedPhysicalPostingNormalization

/-! A genuine full native box inside any prescribed original lift target,
with its connected punctured regular locus. These are original Euclidean
normal coordinates, not a surrogate analytic carrier. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalPuncturedWindow
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift
open SourceNativeProductAngleCover SourceCapLocalNativeLift
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG25Canonical Geometry.GG25Axis Geometry.GG14 Geometry.GG16
open Geometry.GG13 Geometry.GG13CoverNative Geometry.GG15Transport
open Geometry.GG01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (p : Completion.Surface d.disk)
  (a : axisPlane) (ha : a.val∈actualStrictTail S p)

theorem exists_inside (V : Set (Model 4)) (hV : IsOpen V) (haV : a.val∈V) :
    ∃r : ℝ,0<r ∧ ∀q : axisBox a r,
      boxPost q∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha) ∩
        actualStrictTail S p ∩ V := by
  let W := fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)
  have hW : IsOpen W := fixedNativeBox_isOpen _ _
  have haW : a.val∈W := fixedNativeBox_center _ (actualFlatMetricRadius_pos S hS hAb p a.val ha)
  obtain ⟨r,hr,_,inside⟩ := shrink_full_posting_inside_window a 1 (by norm_num)
    (W∩actualStrictTail S p∩V) ((hW.inter (actualStrictTail_open S p)).inter hV)
    ⟨⟨haW,ha⟩,haV⟩
  exact ⟨r,hr,inside⟩

def full (a : axisPlane) (r : ℝ) : Set (Model 4) := {z | boxFits a r z}
def punctured (a : axisPlane) (r : ℝ) : Set (Model 4) :=
  range (origPunctPos (a:=a) (R:=r))

theorem full_open (a : axisPlane) (r : ℝ) : IsOpen (full a r) := boxFits_open a r
theorem full_center (a : axisPlane) (r : ℝ) (hr : 0<r) : a.val∈full a r :=
  boxFits_center a hr
theorem punctured_open (a : axisPlane) (r : ℝ) : IsOpen (punctured a r) :=
  (punctBoxPos_open a r).isOpen_range

theorem punctured_nonempty (a : axisPlane) (r : ℝ) (hr : 0<r) :
    (punctured a r).Nonempty :=
  ⟨origPunctPos (⟨a,Metric.mem_ball_self hr⟩,boxSeed hr),mem_range_self _⟩

theorem punctured_preconnected (a : axisPlane) (r : ℝ) (hr : 0<r) :
    IsPreconnected (punctured a r) := by
  let w : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,boxSeed hr)
  letI : PreconnectedSpace (Metric.ball a r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball a r).isPreconnected
  letI := nativeDisk_pathConnected w.2
  exact isPreconnected_range (origPunctPos_continuous (a:=a) (R:=r))

theorem full_subset (a : axisPlane) (r : ℝ) (V : Set (Model 4))
    (inside : ∀q : axisBox a r,boxPost q∈V) : full a r⊆V := by
  intro z hz
  have h := inside (boxRestrict z hz)
  rwa [boxPost_restrict] at h

theorem punctured_subset (a : axisPlane) (r : ℝ) (V : Set (Model 4))
    (inside : ∀q : axisBox a r,boxPost q∈V) : punctured a r⊆V := by
  rintro z ⟨q,rfl⟩
  exact inside (incDiskBox q)

theorem punctured_regular (r : ℝ)
    (inside : ∀q : axisBox a r,boxPost q∈actualStrictTail S p) :
    punctured a r⊆OffAxisSource n (S.atlas.charts p).chart := by
  rintro z ⟨q,rfl⟩
  rw [actualOffAxisSource_eq]
  refine ⟨(inside (incDiskBox q)).1,?_⟩
  exact fun hz=>q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans hz)

theorem regular_mem_punctured (a : axisPlane) (r : ℝ) (z : Model 4)
    (hz : z∈full a r) (hreg : normalProjection z≠0) : z∈punctured a r := by
  let q : punctBox (a:=a) (R:=r) :=
    (⟨(boxSplit z).1,hz.1⟩,⟨(boxSplit z).2,by exact ⟨hreg,hz.2⟩⟩)
  refine ⟨q,?_⟩
  exact boxJoin_split z

#print axioms exists_inside
#print axioms punctured_preconnected
#print axioms punctured_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalPuncturedWindow
