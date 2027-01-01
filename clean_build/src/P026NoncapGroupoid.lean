import P026NoncapBundle

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026NoncapBundle
namespace Arrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {i j k : Index x d n S}

theorem transition_comp_regular
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k)
    (u : E4) (hu : u ∈ A.base.source) (hv : A.base u ∈ B.base.source)
    (hw : u ∈ C.base.source) (value : C.base u = B.base (A.base u))
    (hr : u ∈ regularSet x d n S i) (T : AdjointModel) :
    C.transition u T = B.transition (A.base u) (A.transition u T) := by
  obtain ⟨v, rfl⟩ := (frame x d n S i u).surjective T
  rw [C.transition_frame u hw hr, A.transition_frame u hu hr,
    B.transition_frame (A.base u) hv (A.regular_target u hu hr), value]

theorem transition_comp
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k)
    (U : Set E4) (oU : IsOpen U)
    (subA : U ⊆ A.base.source) (subC : U ⊆ C.base.source)
    (mapB : MapsTo A.base U B.base.source)
    (value : ∀ u ∈ U, C.base u = B.base (A.base u))
    (u : E4) (hu : u ∈ U) :
    C.transition u = (A.transition u).trans (B.transition (A.base u)) := by
  apply LinearIsometryEquiv.ext
  intro a
  have hl : ContinuousOn (fun y => C.transition y a) U :=
    ((C.transition_smooth.mono subC).clm_apply contDiffOn_const).continuousOn
  have hr : ContinuousOn (fun y => B.transition (A.base y) (A.transition y a)) U :=
    ((B.transition_smooth.comp (A.smooth.mono subA) mapB).clm_apply
      ((A.transition_smooth.mono subA).clm_apply contDiffOn_const)).continuousOn
  have he : EqOn (fun y => C.transition y a)
      (fun y => B.transition (A.base y) (A.transition y a)) (U ∩ regularSet x d n S i) := by
    intro y hy
    exact transition_comp_regular A B C y (subA hy.1) (mapB hy.1) (subC hy.1)
      (value y hy.1) hy.2 a
  apply he.of_subset_closure hl hr inter_subset_left ?_ hu
  intro y hy
  exact oU.inter_closure ⟨hy,regularSet_dense x d n S i y⟩

theorem transition_identity (A : Arrow x d n S hn β i i)
    (value : ∀ u ∈ A.base.source, A.base u = u)
    (u : E4) (hu : u ∈ A.base.source) :
    A.transition u = LinearIsometryEquiv.refl ℝ AdjointModel := by
  apply LinearIsometryEquiv.ext
  intro a
  have hl : ContinuousOn (fun y => A.transition y a) A.base.source :=
    (A.transition_smooth.clm_apply contDiffOn_const).continuousOn
  have he : EqOn (fun y => A.transition y a) (fun _ => a)
      (A.base.source ∩ regularSet x d n S i) := by
    intro y hy
    change A.transition y a = a
    obtain ⟨v, rfl⟩ := (frame x d n S i y).surjective a
    rw [A.transition_frame y hy.1 hy.2, value y hy.1]
  apply he.of_subset_closure hl continuousOn_const inter_subset_left ?_ hu
  intro y hy
  exact A.base.open_source.inter_closure ⟨hy,regularSet_dense x d n S i y⟩

theorem transition_inverse (A : Arrow x d n S hn β i j)
    (B : Arrow x d n S hn β j i)
    (mapB : MapsTo A.base A.base.source B.base.source)
    (value : ∀ u ∈ A.base.source, B.base (A.base u) = u)
    (u : E4) (hu : u ∈ A.base.source) :
    B.transition (A.base u) = (A.transition u).symm := by
  have heq (a : AdjointModel) : B.transition (A.base u) (A.transition u a) = a := by
    have hc : ContinuousOn (fun y => B.transition (A.base y) (A.transition y a)) A.base.source :=
      ((B.transition_smooth.comp A.smooth mapB).clm_apply
        (A.transition_smooth.clm_apply contDiffOn_const)).continuousOn
    have he : EqOn (fun y => B.transition (A.base y) (A.transition y a)) (fun _ => a)
        (A.base.source ∩ regularSet x d n S i) := by
      intro y hy
      change B.transition (A.base y) (A.transition y a) = a
      obtain ⟨v, rfl⟩ := (frame x d n S i y).surjective a
      rw [A.transition_frame y hy.1 hy.2,
        B.transition_frame (A.base y) (mapB hy.1) (A.regular_target y hy.1 hy.2), value y hy.1]
    apply he.of_subset_closure hc continuousOn_const inter_subset_left ?_ hu
    intro y hy
    exact A.base.open_source.inter_closure ⟨hy,regularSet_dense x d n S i y⟩
  apply LinearIsometryEquiv.ext
  intro a
  have h := heq ((A.transition u).symm a)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

end Arrow
end P026NoncapBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306
