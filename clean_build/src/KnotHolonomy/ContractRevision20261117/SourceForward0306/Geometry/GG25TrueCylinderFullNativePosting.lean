import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedOriginalSeamSheet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13 GG22 GG24

open GG17 GG13CoverNative SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open ASDNormalConventions
universe u
namespace Geometry.GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)


include hn in
theorem true_boundary_entire_native_posting (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ R : ℝ,0<R ∧ ∃ W : C(axisBox a R,boundaryCylinder x d n), ∀ q,
      originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true ((W q).1.val.2,(W q).2)=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q) ∧
      ((W q).1.val.2∈range d.representative ↔ q.2.val=0) := by
  let C := (S.atlas.charts p).chart
  obtain ⟨R,rp,j,k,F,h⟩ := actualOutgoingFilledNative x d S.completion C n hn a ha hp
  let P (q : axisBox a R) : ActualOutgoingFilledSeam x d n :=
    ⟨(k (boxPower n q),capFullChartMap x d n j (F q)),congrArg Subtype.val (h q).2.2.1⟩
  have cp : Continuous P := ((k.continuous.comp (boxPower_continuous n)).prodMk ((capFullChartMap_continuous x d n j).comp F.continuous)).subtype_mk _
  let W := (originalFullCollarBackward x d n) ∘ P
  have cw : Continuous W := (fullBackward_cont x d n hn).comp cp
  refine ⟨R,rp,⟨W,cw⟩,?_⟩
  intro q
  have coarse : originalCollarAmbient x d S.completion true ((W q).1.val.2,(W q).2)=uniformizingMap S.completion n C (originalBoxPos q) := (h q).2.1
  have axis : (W q).1.val.2∈range d.representative ↔ (P q).val.2∈range (capBranchInclusion x d n) := by
    have pcap := capBranchedProjection_divisor_iff x d n (P q).val.2
    rw [(P q).property] at pcap
    exact (collarKnot_divisor x d (P q).val.1).symm.trans pcap
  have pp : (actualOutgoingFilledOriginal x d S.completion n (P q)).val=uniformizingMap S.completion n C (originalBoxPos q) := (h q).2.1
  refine ⟨(h q).1,coarse,?_⟩
  change (W q).1.val.2∈range d.representative ↔ q.2.val=0
  rw [axis,←actualOutgoingFilledOriginal_axis_iff x d S.completion n (P q),pp,actualUniformizingMap_surface_iff S.completion n C _ (h q).1]
  exact congrArg (·=0) (join_normproj (q.1.val,q.2.val)) |>.to_iff
#print axioms true_boundary_entire_native_posting
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
