import P040GP02LocalOrientations
import P040GP02OrientationSum
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02ActualXCompact
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
open Geometry.GP02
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
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I4" => 𝓘(ℝ,V4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "R" => positiveQuotientFrame x d G

include P in
theorem positiveQuotientFrame_nonempty (q : X) : ∃ v, R q v := by
  letI := G.ambientCharts; letI := actualPieceChartedSpace x d G
  let e := actualTwoCapOverlap x d G
  obtain ⟨p,rfl⟩ := collarQuotient_surjective e q
  have H : ∃ v, piecePositive x d G p v := by
    rcases p with (p|p)|p
    · exact transportedPositive_exists _ _ (physicalCalibratedVolume_ne_zero true)
    · exact transportedPositive_exists _ _ (physicalCalibratedVolume_ne_zero false)
    · exact transportedPositive_exists _ _ (G.ambientOrientation.nonvanishing p.val)
  obtain ⟨v,hv⟩ := H
  exact ⟨v,(positiveQuotientFrame_piece x d G P p v).mpr hv⟩

include P in
def physicalOrientationCover :
    letI := actualPieceChartedSpace x d G
    Fin 3 → ActualOrientedPatch X R := by
  letI := actualPieceChartedSpace x d G
  exact ![outgoingOrientationPatch x d G P, incomingOrientationPatch x d G P, originalOrientationPatch x d G P]

include P in
theorem physicalOrientationCover_covers :
    letI := actualPieceChartedSpace x d G
    (univ : Set X) ⊆ ⋃ i : Fin 3, ((physicalOrientationCover x d G P i).domain : Set X) := by
  letI := actualPieceChartedSpace x d G
  intro q _
  obtain ⟨p,rfl⟩ := collarQuotient_surjective (actualTwoCapOverlap x d G) q
  rcases p with (p|p)|p
  · exact mem_iUnion.mpr ⟨0,mem_range_self p⟩
  · exact mem_iUnion.mpr ⟨1,mem_range_self p⟩
  · exact mem_iUnion.mpr ⟨2,mem_range_self p⟩

include P in
theorem actualSmoothOrientation_exists :
    letI := actualPieceChartedSpace x d G
    ∃ O : SmoothOrientation (n := 4) X, ∀ q v, 0 < O.topForm q v ↔ R q v := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  letI := actualTwoCapAttachment_t2Space x d G
  letI := actualTwoCapAttachment_secondCountable x d G
  letI := actualQuotient_compact x d G
  let C := physicalOrientationCover x d G P
  have hp : ∃ w : SmoothPartitionOfUnity (Fin 3) I4 X univ,
      w.IsSubordinate (fun i : Fin 3 => ((C i).domain : Set X)) := by
    apply SmoothPartitionOfUnity.exists_isSubordinate I4 isClosed_univ (fun i : Fin 3 => ((C i).domain : Set X))
    · exact fun i => (C i).domain.isOpen
    · exact physicalOrientationCover_covers x d G P
  obtain ⟨w,hw⟩ := hp
  have hA (i : Fin 3) (q : X) (h : w i q ≠ 0) (v : Fin 4 → V4) :
      0 < (C i).form q v ↔ R q v :=
    (C i).agrees q (hw i (subset_tsupport _ h)) v
  have hS (i : Fin 3) (a : X) :
      let e := extChartAt I4 a
      ContDiffOn ℝ ∞ (fun z => w i (e.symm z) * (C i).form (e.symm z) (chartFrame a z)) e.target :=
    (C i).weightedSmooth (w i) ((w i).contMDiff) (hw i) a
  let O := smoothOrientationByPartition w (fun i => (C i).form) R hA
    (positiveQuotientFrame_nonempty x d G P) hS
  exact ⟨O,fun q v => partitionTopForm_positive w (fun i => (C i).form) R hA q v⟩

#print axioms actualSmoothOrientation_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
