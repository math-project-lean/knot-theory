import G5R812Outgoing884Readback
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff



open GC03 GC06

theorem outgoing884_registered_inverse (hn : 0<n) (a : axisPlane) (r δ : ℝ) (hd : δ≤r)
    (U W : Set (ActualOutgoingFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (inv : Original829InverseData hd U W E F L (fun z : ActualOutgoingFilledSeam x d n => z.val.2)
      (range (capBranchInclusion x d n)))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    ∃H : axisBox a δ ≃ₜ range (fun q => (L q).val.2),
      (∀q,(H q).val=(L q).val.2) ∧
      ∀v : Coord 4,∀_hv : v∈J.source,∀hr : J v∈range (fun q => (L q).val.2),
        v∈P.target ∧ P.symm v=es.symm (originalBoxPos (H.symm ⟨J v,hr⟩)) ∧
        P (es.symm (originalBoxPos (H.symm ⟨J v,hr⟩)))=v ∧
        (J v∉range (capBranchInclusion x d n) ↔ (H.symm ⟨J v,hr⟩).2.val≠0) := by
  dsimp only
  obtain ⟨_,H,forward,_,_,_,axis⟩ := inv
  refine ⟨H,forward,?_⟩
  intro v hv hr
  have h := coordinate880_inverse_H_readback q₀ (outgoing884Source a δ es)
    (outgoing884_source_openEmbedding a δ es) (fun q => (L q).val.2) emb
    (outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et)
    H forward v hv hr
  exact ⟨h.1,h.2.1,h.2.2,not_congr (axis ⟨_,hr⟩).symm⟩

theorem outgoing884_signed_punctured_forward (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (W : Set (ActualOutgoingFilledSeam x d n))
    (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (agree : ∀q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (q : punctBox (a:=a) (R:=δ))
    (mem : (F q).val.val.2∈(outgoing877CoordinateChart x d n hn
      (outgoing865SameInteriorLift x d n hn L q₀) et).target) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    es.symm (originalBoxPos (incDiskBox q))∈P.source ∧
      P (es.symm (originalBoxPos (incDiskBox q)))=J.symm (F q).val.val.2 ∧
      J (P (es.symm (originalBoxPos (incDiskBox q))))=(F q).val.val.2 := by
  dsimp only
  have hm : (L (incDiskBox q)).val.2∈(outgoing877CoordinateChart x d n hn
      (outgoing865SameInteriorLift x d n hn L q₀) et).target := by
    rw [agree]
    exact mem
  have h := outgoing884_forward x d n hn a δ L emb q₀ es et (incDiskBox q) hm
  rw [agree] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
