import P012WholeOriginal
import Incoming1000CenterV2
import Incoming1000PositiveLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingBase
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

/-- The reference base germ is made from the SAME original selected lift N.L
as the P012 full-axis parallel frame. -/
theorem selection_reference (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (a : axisPlane) (N : P012IncomingSelection x d S p a)
    (src : a.val ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (gh : retained950NativeGauge (retained984Weight x d n S p bp.val) =
      retained950NativeGauge (retained984Weight x d n S p a.val))
    (center : incomingCapBall)
    (mem : retained950NativeGauge (retained984Weight x d n S p bp.val) a.val ∈
      (retained809NormalizedChart x d n S hn β p bp).domain) :
    let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
    let q₀ := actual950AxisCenter a N.positive
    ∃ R : OpenPartialHomeomorph (Model 4) (Model 4),
      ga a.val ∈ R.source ∧ R (ga a.val) = (incoming773LiftPoint x d n (N.L q₀)).val ∧
      R.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain ∧
      R.target ⊆ (incoming949Chart x d n S hn center).domain ∧
      ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
      (∀ u ∈ R.source, (incoming949Chart x d n S hn center).projection (R u) =
        (retained809NormalizedChart x d n S hn β p bp).projection u) ∧
      (∀ u ∈ R.source, R u = (N.nativeForward q₀ (ga.symm u)).val) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro ga q₀
  have hpost : originalBoxPos q₀ = a.val := actual950_axis_center a N.positive
  let es := GG02.original891SourceFrame
  let et := GG02.original891TargetFrame
  let s := fun q : axisBox a N.radius => es.symm (originalBoxPos q)
  let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a N.radius)
  let t := fun q => incoming773LiftPoint x d n (N.L q)
  let j := incoming872CoordinateChart (t q₀) et
  let P := coordinate880Partial q₀ s hs t N.embedding j
  let c := es.symm a.val
  let ws := retained984Weight x d n S p a.val
  obtain ⟨A, four, _fw, _bw, _ou, _ov, _left, _right, _slots, sign, _rest⟩ := N.nativePacket q₀
  have cA : c ∈ A := by
    have h : es.symm (originalBoxPos q₀) ∈ A := four.2.1
    rwa [hpost] at h
  let B := A ∩ es ⁻¹' uniformizingSource S.completion n (S.atlas.charts p).chart
  have oB : IsOpen B := sign.1
  have cB : c ∈ B := by
    have hc : es.symm (originalBoxPos q₀) ∈ B := sign.2.1 (hpost.symm ▸ src)
    rwa [hpost] at hc
  have sB : B ⊆ P.source := fun _ h => four.2.2.1 h.1
  have cal : 0 < 1 * (fderiv ℝ P c).det / ws := by
    have h := (sign.2.2.2 c cB).1
    change 0 < 1 * (fderiv ℝ P c).det /
      normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
        (normalUniformizingCoordinates n (es c)) at h
    have hec : es c = a.val := es.apply_symm_apply _
    rw [hec] at h
    exact h
  obtain ⟨V, oV, cV, sV, positive⟩ := positive992_partial P B oB c cB sB
    (four.2.2.2.1.mono inter_subset_left)
    (four.2.2.2.2.1.mono (image_mono inter_subset_left)) ws 1 cal
  have safe : ∀ v ∈ V, es v ∈ uniformizingSource S.completion n (S.atlas.charts p).chart :=
    fun _ h => (sV h).2
  let Q := coordinate990Partial P ws 1 V oV
  let T := native950FrameConjugate es Q
  have cv : s q₀ ∈ V := by
    change es.symm (originalBoxPos q₀) ∈ V
    rw [hpost]
    exact cV
  have cen := incoming1000_native_center x d n a N.radius N.L N.embedding q₀ ws V oV cv
  have veq : ga a.val = retained950NativeGauge ws (originalBoxPos q₀) := by
    rw [hpost]
    exact congrArg (fun e : Model 4 ≃L[ℝ] Model 4 => e a.val) gh
  obtain ⟨R, rs, agree, rsub, rtarget, fw, bw, _pos, proj⟩ :=
    incoming1000_native_positive_local x d n S hn β p bp a N.radius N.L N.embedding N.post
      q₀ ws V oV gh center safe positive.2.2.1 positive.2.2.2.1 positive.2.2.2.2.1
  have vs : ga a.val ∈ T.source := veq.symm ▸ cen.1
  have vr : ga a.val ∈ R.source := by rw [rs]; exact ⟨vs, mem⟩
  refine ⟨R, vr, ?_, rsub, rtarget, fw, bw, proj, ?_⟩
  · rw [agree _ vr, veq, cen.2]
  · intro u hu
    obtain ⟨v, rfl⟩ := es.surjective u
    have hv : v ∈ Q.source := by
      have h := (native950_frame_source es Q (es v)).mp ((rs ▸ hu).1)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
    have val := incoming999_normalized_value x d n a N.radius N.L N.embedding q₀ ws V oV v hv
    rw [agree _ hu, native950_frame_apply]
    rw [← val]
    change (j ((axis953Frame 1).symm (Q v))).val =
      (j (P (es.symm (ga.symm (es v))))).val
    have hga : ga = retained950NativeGauge ws := gh
    rw [hga, gauge999_native_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨w, rfl⟩ := (axis953Frame ws).surjective v
    rw [coordinate990_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingBase
