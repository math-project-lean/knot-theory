import P012OutgoingSelectedSmooth
import P012OutgoingCapArrow
import P012OutgoingNativeAccessors
import P012NativeChartSeamJets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} [NeZero n]
  {hS : S.GeometryConditions} {hAb : AbelianBoundary S}
  {hPositive : PositiveNormalConvention S} {anchor : Circle}
  {D20 : GG20Data x d S anchor}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)
  (q₀ : axisBox T.a Q.radius)

namespace SelectedOutgoingGG25Match

def nativeSeamPair :=
  outgoing884Pair x d n (NeZero.pos n) T.a Q.window.radius Q.window.L Q.window.embedding
    (boxIncl Q.leWindow q₀) original891SourceFrame original891TargetFrame

def nativeSeamChart :=
  outgoing877CoordinateChart x d n (NeZero.pos n)
    (outgoing865SameInteriorLift x d n (NeZero.pos n) Q.window.L (boxIncl Q.leWindow q₀))
    original891TargetFrame

def nativeSeamSource : Set (GC03.Coord 4) :=
  P012NativeChartSeam.sourceDomain original891SourceFrame
    (Q.window.nativeDomain (boxIncl Q.leWindow q₀)) Q.nativeOpenBox

def nativeSeamTarget : Set (GC03.Coord 4) :=
  P012NativeChartSeam.targetDomain original891SourceFrame (Q.nativeSeamPair q₀)
    (Q.window.nativeDomain (boxIncl Q.leWindow q₀)) Q.nativeOpenBox

def retainedNativeFrame : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame Q.nativeActualFrame

def capNativeFrame : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.capRepresentative original891SourceFrame (Q.nativeSeamPair q₀)
    (Q.nativeSeamChart q₀) Q.nativeActualFrame

def capNativeFramePullback : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.capPulledBack original891SourceFrame (Q.nativeSeamPair q₀)
    (Q.nativeSeamChart q₀) Q.nativeActualFrame

def retainedNativeInverse : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame Q.nativeActualInverse

def capNativeInverse : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.capRepresentative original891SourceFrame (Q.nativeSeamPair q₀)
    (Q.nativeSeamChart q₀) Q.nativeActualInverse

def capNativeInversePullback : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.capPulledBack original891SourceFrame (Q.nativeSeamPair q₀)
    (Q.nativeSeamChart q₀) Q.nativeActualInverse

theorem native_seam_open : IsOpen (Q.nativeSeamSource q₀) ∧ IsOpen (Q.nativeSeamTarget q₀) := by
  have four := Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)
  exact ⟨P012NativeChartSeam.sourceDomain_isOpen original891SourceFrame _ _ four.1 Q.nativeOpenBox_isOpen,
    P012NativeChartSeam.targetDomain_isOpen original891SourceFrame (Q.nativeSeamPair q₀) _ _
      four.1 Q.nativeOpenBox_isOpen four.2.2.1⟩

theorem native_seam_center : original891SourceFrame.symm (boxPost q₀)∈Q.nativeSeamSource q₀ := by
  have four := Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)
  constructor
  · exact four.2.1
  · change boxFits T.a Q.radius (original891SourceFrame (original891SourceFrame.symm (boxPost q₀)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact boxFits_post q₀

/-- The cap chart here is exactly the chart of the selected original L, and
its center is the actual cap component of that same full physical point. -/
theorem native_seam_actual_cap_center :
    Q.nativeSeamChart q₀ (Q.nativeSeamPair q₀ (original891SourceFrame.symm (boxPost q₀)))=
      (Q.window.L (boxIncl Q.leWindow q₀)).val.2 :=
  (outgoing884_center x d n (NeZero.pos n) T.a Q.window.radius Q.window.L Q.window.embedding
    (boxIncl Q.leWindow q₀) original891SourceFrame original891TargetFrame).2.2.1

/-- Every point of the native cap overlap is in the actual cap range of
this same L, in the original cap chart domain. -/
theorem native_seam_actual_target (w : GC03.Coord 4) (hw : w∈Q.nativeSeamTarget q₀) :
    w∈(Q.nativeSeamChart q₀).source ∧
      Q.nativeSeamChart q₀ w∈range (fun q => (Q.window.L q).val.2) := by
  obtain ⟨u,hu,eq⟩ := hw
  have four := Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)
  have ht : w∈(Q.nativeSeamPair q₀).target := by
    rw [←eq]
    exact (Q.nativeSeamPair q₀).map_source (four.2.2.1 hu.1)
  exact ((outgoing884_domains x d n (NeZero.pos n) T.a Q.window.radius Q.window.L Q.window.embedding
    (boxIncl Q.leWindow q₀) original891SourceFrame original891TargetFrame).2 w).mp ht

/-- On the whole source overlap, the forward native chart map is the cap
component of the same selected physical posting, not only at the center. -/
theorem native_seam_actual_forward_read (u : GC03.Coord 4) (hu : u∈Q.nativeSeamSource q₀) :
    Q.nativeSeamChart q₀ (Q.nativeSeamPair q₀ u)=
      (Q.window.L (boxIncl Q.leWindow
        (nativeBoxCoordinate T.a Q.positive (original891SourceFrame u)))).val.2 := by
  have four := Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)
  obtain ⟨q,coord,cap⟩ :=
    ((outgoing884_domains x d n (NeZero.pos n) T.a Q.window.radius Q.window.L Q.window.embedding
      (boxIncl Q.leWindow q₀) original891SourceFrame original891TargetFrame).1 u).mp (four.2.2.1 hu.1)
  have post : originalBoxPos q=original891SourceFrame u := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrArg original891SourceFrame coord
  have post' : originalBoxPos (boxIncl Q.leWindow
      (nativeBoxCoordinate T.a Q.positive (original891SourceFrame u)))=original891SourceFrame u :=
    nativeBoxCoordinate_post T.a Q.positive (original891SourceFrame u) hu.2
  have eq : q=boxIncl Q.leWindow (nativeBoxCoordinate T.a Q.positive (original891SourceFrame u)) :=
    (original786_fullBox_openEmbedding T.a Q.window.radius).injective (post.trans post'.symm)
  have result := (outgoing884_forward x d n (NeZero.pos n) T.a Q.window.radius Q.window.L Q.window.embedding
    (boxIncl Q.leWindow q₀) original891SourceFrame original891TargetFrame q cap).2.2.1
  rw [coord,eq] at result
  exact result

/-- The retained coordinate of an arbitrary cap chart point, using the
literal original native inverse from this selected packet. -/
def nativeSeamCapCoordinate (w : GC03.Coord 4) : axisBox T.a Q.radius :=
  nativeBoxCoordinate T.a Q.positive
    (native895Inverse original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
      (Q.nativeSeamChart q₀ w))

theorem native_seam_inverse_after_forward (u : GC03.Coord 4) (hu : u∈Q.nativeSeamSource q₀) :
    native895Inverse original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
      (Q.nativeSeamChart q₀ (Q.nativeSeamPair q₀ u))=original891SourceFrame u := by
  have h : native895Inverse original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
      (native895Forward original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
        (original891SourceFrame u))=original891SourceFrame u :=
    Q.window.nativeLeftInv (boxIncl Q.leWindow q₀) ⟨u,hu.1,rfl⟩
  simpa only [native895Forward,ContinuousLinearEquiv.symm_apply_apply] using h

theorem native_seam_cap_coordinate_after_forward (u : GC03.Coord 4)
    (hu : u∈Q.nativeSeamSource q₀) :
    Q.nativeSeamCapCoordinate q₀ (Q.nativeSeamPair q₀ u)=
      nativeBoxCoordinate T.a Q.positive (original891SourceFrame u) := by
  unfold nativeSeamCapCoordinate
  rw [Q.native_seam_inverse_after_forward q₀ u hu]

/-- This equality identifies the actual cap point at every point of the
native target overlap, with its retained coordinate and its same full L. -/
theorem native_seam_cap_coordinate_actual (w : GC03.Coord 4)
    (hw : w∈Q.nativeSeamTarget q₀) :
    Q.nativeSeamChart q₀ w=(Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))).val.2 := by
  obtain ⟨u,hu,rfl⟩ := hw
  rw [Q.native_seam_cap_coordinate_after_forward q₀ u hu]
  exact Q.native_seam_actual_forward_read q₀ u hu

/-- The actual cap frame on the entire native overlap is this same global
physical frame read in its original fibre coordinates. -/
theorem original_cap_reads_full_physical (w : GC03.Coord 4)
    (hw : w∈Q.nativeSeamTarget q₀) (v : V S hS hAb anchor) :
    Q.nativeSeamChart q₀ w=(Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))).val.2 ∧
    Q.capNativeFrame q₀ (w,v)=Q.fibreCoordinates (Q.nativeSeamCapCoordinate q₀ w)
      (Q.actualFrame (Q.nativeSeamCapCoordinate q₀ w) v) :=
  ⟨Q.native_seam_cap_coordinate_actual q₀ w hw,rfl⟩

theorem original_cap_inverse_reads_full_physical (w : GC03.Coord 4)
    (hw : w∈Q.nativeSeamTarget q₀) (l : AdjointModel) :
    Q.nativeSeamChart q₀ w=(Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))).val.2 ∧
    Q.capNativeInverse q₀ (w,l)=(Q.actualFrame (Q.nativeSeamCapCoordinate q₀ w)).symm
      ((Q.fibreCoordinates (Q.nativeSeamCapCoordinate q₀ w)).symm l) :=
  ⟨Q.native_seam_cap_coordinate_actual q₀ w hw,rfl⟩

theorem original_source_reads_full_physical (u : GC03.Coord 4)
    (hu : u∈Q.nativeSeamSource q₀) (v : V S hS hAb anchor) :
    let q := nativeBoxCoordinate T.a Q.positive (original891SourceFrame u)
    Q.nativeSeamChart q₀ (Q.nativeSeamPair q₀ u)=(Q.window.L (boxIncl Q.leWindow q)).val.2 ∧
    Q.capNativeFrame q₀ (Q.nativeSeamPair q₀ u,v)=Q.fibreCoordinates q (Q.actualFrame q v) := by
  have ht : Q.nativeSeamPair q₀ u∈Q.nativeSeamTarget q₀ := ⟨u,hu,rfl⟩
  have h := Q.original_cap_reads_full_physical q₀ (Q.nativeSeamPair q₀ u) ht v
  rw [Q.native_seam_cap_coordinate_after_forward q₀ u hu] at h
  exact h

theorem original_source_inverse_reads_full_physical (u : GC03.Coord 4)
    (hu : u∈Q.nativeSeamSource q₀) (l : AdjointModel) :
    let q := nativeBoxCoordinate T.a Q.positive (original891SourceFrame u)
    Q.nativeSeamChart q₀ (Q.nativeSeamPair q₀ u)=(Q.window.L (boxIncl Q.leWindow q)).val.2 ∧
    Q.capNativeInverse q₀ (Q.nativeSeamPair q₀ u,l)=(Q.actualFrame q).symm ((Q.fibreCoordinates q).symm l) := by
  have ht : Q.nativeSeamPair q₀ u∈Q.nativeSeamTarget q₀ := ⟨u,hu,rfl⟩
  have h := Q.original_cap_inverse_reads_full_physical q₀ (Q.nativeSeamPair q₀ u) ht l
  rw [Q.native_seam_cap_coordinate_after_forward q₀ u hu] at h
  exact h

/-- A native cap-overlap point as an element of the same actual cap range
used by the designated GG28 cap-to-retained arrow. -/
def originalSeamCapPoint (w : GC03.Coord 4) (hw : w∈Q.nativeSeamTarget q₀) :
    OriginalCapRange x d Q.window.L :=
  ⟨Q.nativeSeamChart q₀ w,(Q.native_seam_actual_target q₀ w hw).2⟩

theorem original_GG28_retained_coordinate_read (w : GC03.Coord 4)
    (hw : w∈Q.nativeSeamTarget q₀) :
    originalCapToRetained x d Q.window.L Q.window.embedding (Q.originalSeamCapPoint q₀ w hw)=
      boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w) := by
  apply Q.window.embedding.injective
  calc
    (Q.window.L (originalCapToRetained x d Q.window.L Q.window.embedding
      (Q.originalSeamCapPoint q₀ w hw))).val.2 = (Q.originalSeamCapPoint q₀ w hw).val :=
      original_cap_to_retained_point x d Q.window.L Q.window.embedding (Q.originalSeamCapPoint q₀ w hw)
    _ = (Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))).val.2 :=
      Q.native_seam_cap_coordinate_actual q₀ w hw

/-- Equality is in the entire original filled subtype. Thus GG28 and these
seam jets share the same retained component and physical clock as well as the
same actual cap point. -/
theorem original_GG28_full_point_read (w : GC03.Coord 4)
    (hw : w∈Q.nativeSeamTarget q₀) :
    Q.window.L (originalCapToRetained x d Q.window.L Q.window.embedding (Q.originalSeamCapPoint q₀ w hw))=
      Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w)) :=
  congrArg Q.window.L (Q.original_GG28_retained_coordinate_read q₀ w hw)

/-- Joint C∞ certificates for both actual cap and retained frame/inverse
representatives, on an original native open overlap through the selected point. -/
theorem native_cap_retained_joint_smooth :
    ContDiffOn ℝ ∞ Q.retainedNativeFrame (Q.nativeSeamSource q₀ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Q.capNativeFrame q₀) (Q.nativeSeamTarget q₀ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ Q.retainedNativeInverse (Q.nativeSeamSource q₀ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Q.capNativeInverse q₀) (Q.nativeSeamTarget q₀ ×ˢ univ) := by
  have four := Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)
  have inv := Q.window.nativeLeftInv (boxIncl Q.leWindow q₀)
  have sm := Q.native_actual_joint_smooth
  exact ⟨P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ Q.nativeActualFrame sm.1,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame (Q.nativeSeamPair q₀)
      (Q.nativeSeamChart q₀) _ _ four.2.2.1 four.2.2.2.2.1 inv Q.nativeActualFrame sm.1,
    P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ Q.nativeActualInverse sm.2,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame (Q.nativeSeamPair q₀)
      (Q.nativeSeamChart q₀) _ _ four.2.2.1 four.2.2.2.2.1 inv Q.nativeActualInverse sm.2⟩

/-- Every finite mixed cap/retained seam jet of the actual global GG27 frame,
using the same original native forward/inverse. This includes the divisor. -/
theorem all_actual_cap_retained_frame_jets (order : ℕ) (v : V S hS hAb anchor) :
    ContDiffAt ℝ ∞ (Q.capNativeFramePullback q₀) (original891SourceFrame.symm (boxPost q₀),v) ∧
    ContDiffAt ℝ ∞ Q.retainedNativeFrame (original891SourceFrame.symm (boxPost q₀),v) ∧
    iteratedFDeriv ℝ order (Q.capNativeFramePullback q₀) (original891SourceFrame.symm (boxPost q₀),v)=
      iteratedFDeriv ℝ order Q.retainedNativeFrame (original891SourceFrame.symm (boxPost q₀),v) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
    _ _ (Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)).1 Q.nativeOpenBox_isOpen
    (Q.window.nativeLeftInv (boxIncl Q.leWindow q₀)) Q.nativeActualFrame Q.native_actual_joint_smooth.1
    order _ (Q.native_seam_center q₀) v

theorem all_actual_cap_retained_inverse_jets (order : ℕ) (l : AdjointModel) :
    ContDiffAt ℝ ∞ (Q.capNativeInversePullback q₀) (original891SourceFrame.symm (boxPost q₀),l) ∧
    ContDiffAt ℝ ∞ Q.retainedNativeInverse (original891SourceFrame.symm (boxPost q₀),l) ∧
    iteratedFDeriv ℝ order (Q.capNativeInversePullback q₀) (original891SourceFrame.symm (boxPost q₀),l)=
      iteratedFDeriv ℝ order Q.retainedNativeInverse (original891SourceFrame.symm (boxPost q₀),l) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame (Q.nativeSeamPair q₀) (Q.nativeSeamChart q₀)
    _ _ (Q.window.nativeFourCoordinates (boxIncl Q.leWindow q₀)).1 Q.nativeOpenBox_isOpen
    (Q.window.nativeLeftInv (boxIncl Q.leWindow q₀)) Q.nativeActualInverse Q.native_actual_joint_smooth.2
    order _ (Q.native_seam_center q₀) l

end SelectedOutgoingGG25Match
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.native_cap_retained_joint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.all_actual_cap_retained_frame_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.all_actual_cap_retained_inverse_jets
