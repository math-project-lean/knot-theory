import P019NormalBundleGeneric
import TE09NormalDensity
import GP041083ActualTransitionReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalBundle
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1

/-- The physical quotient is not replaced by the coordinate plane. -/
abbrev Fiber (y : OriginalSigma x d S.completion) := physicalNormalFiber x d n S y

def projection (y : OriginalSigma x d S.completion) : V4 →ₗ[ℝ] Fiber x d n S y :=
  physicalNormalProjection x d n S y

theorem projection_exact (y : OriginalSigma x d S.completion) :
    (projection x d n S y).ker =
      (mfderiv I2 I4 (Subtype.val : OriginalSigma x d S.completion →
        ActualTwoCapAttachment x d S.completion) y).toLinearMap.range ∧
      Surjective (projection x d n S y) :=
  physicalNormal_exact x d n S y

include hn D7 P in
theorem fiber_rank_two (y : OriginalSigma x d S.completion) :
    Module.finrank ℝ (Fiber x d n S y) = 2 :=
  physicalNormal_rank_two x d n S hn D7 P y

/-- Sign correction is made on open sets in the same original quotient.
It is calibrated by the original surface-first ambient orientation. -/
def positiveFrameCover : TE09.SmoothFrameCover
    (Fiber x d n S : OriginalSigma x d S.completion → Type _) := by
  let C := actualFrameCover x d n S hn D7 P
  let A := actualNormalForm x d n S hn D7 P
  exact {
    Index := C.Index × Bool
    source i := C.signedSource A i.1 i.2
    source_open i := C.signedSource_open A
      (actualFrameCover_volume_continuous x d n S hn D7 P) i.1 i.2
    frame i := C.signedFrame i.1 i.2
    cover := by
      intro y _
      obtain ⟨i,hi⟩ := mem_iUnion.mp
        (C.signedCover A (actualNormalForm_ne_zero x d n S hn D7 P) (mem_univ y))
      obtain ⟨s,hs⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨(i,s),hs⟩
    change_smooth i j := C.signed_change_smooth A i.1 j.1 i.2 j.2
  }

theorem positiveFrameCover_fiber_continuous
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    Continuous ((positiveFrameCover x d n S hn D7 P).frame i y) ∧
      Continuous ((positiveFrameCover x d n S hn D7 P).frame i y).symm := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp : y ∈ p.source :=
    (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  constructor
  · exact (TE09.LocalFrame.correction i.2).continuous.comp (p.frame_continuous y hp)
  · exact (p.frame_symm_continuous y hp).comp (TE09.LocalFrame.correction i.2).symm.continuous

/-- Actual topological vector prebundle on `T X / range(D i)`, retaining the
existing quotient topology on every fiber. -/
def prebundle : VectorPrebundle ℝ V2 (Fiber x d n S) :=
  P019NormalBundleGeneric.vectorPrebundle
    (positiveFrameCover x d n S hn D7 P)
    (positiveFrameCover_fiber_continuous x d n S hn D7 P)

/-- The total-space topology is generated by the actual quotient frames. -/
def totalSpaceTopology : TopologicalSpace (Bundle.TotalSpace V2 (Fiber x d n S)) :=
  (prebundle x d n S hn D7 P).totalSpaceTopology

/-- Full smooth-vector-bundle instance, with the literal physical quotient fibers. -/
theorem smooth_vector_bundle :
    letI := totalSpaceTopology x d n S hn D7 P
    letI := (prebundle x d n S hn D7 P).toFiberBundle
    letI := (prebundle x d n S hn D7 P).toVectorBundle
    ContMDiffVectorBundle ∞ V2 (Fiber x d n S) I2 :=
  P019NormalBundleGeneric.actual_smooth_vector_bundle
    (positiveFrameCover x d n S hn D7 P)
    (positiveFrameCover_fiber_continuous x d n S hn D7 P)

/-- A true bundle trivialization, not merely a model-fiber identification. -/
def trivialization (i : (positiveFrameCover x d n S hn D7 P).Index) :
    letI := totalSpaceTopology x d n S hn D7 P
    Bundle.Trivialization V2 (π V2 (Fiber x d n S)) :=
  (prebundle x d n S hn D7 P).trivializationOfMemPretrivializationAtlas
    (mem_range_self i)

theorem trivialization_projection
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) (v : V4) :
    (trivialization x d n S hn D7 P i ⟨y, projection x d n S y v⟩).2 =
      (positiveFrameCover x d n S hn D7 P).frame i y
        (physicalNormalProjection x d n S y v) := rfl

/-- Readback through the actual ambient-chart derivative and the actual
inclusion's adapted block, followed only by its fixed positive sign correction. -/
theorem positive_frame_projection_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (v : V4) :
    (positiveFrameCover x d n S hn D7 P).frame i y (projection x d n S y v) =
      TE09.LocalFrame.correction i.2
        (((actualNormalPatch x d n S hn D7 P i.1).block y).inverse
          (actualAmbientChange x d n S i.1 y v)).2 := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp : y ∈ p.source :=
    (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  change TE09.LocalFrame.correction i.2
    (p.frame y (physicalNormalProjection x d n S y v)) = _
  rw [p.frame_projection y hp]

/-- Every local normal basis is positive for the original tangent-first area. -/
theorem positive_normal_basis
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    0 < actualNormalForm x d n S hn D7 P y
      (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)) :=
  (actualFrameCover x d n S hn D7 P).signedFrame_positive
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hy

/-- Direct calibration: positive surface frame first, actual normal frame second. -/
theorem tangent_first_physical_orientation
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    positiveQuotientFrame x d S.completion y.val
      (adaptedBasis x d n S hn D7 P y b
        (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y))) := by
  apply (actualAmbientOrientation_ray x d n S hn D7 P y.val _).mp
  rw [← actualNormalForm_calibration]
  exact mul_pos ((actualSurfaceOrientation_ray x d n S hn D7 P y b).mpr hb)
    (positive_normal_basis x d n S hn D7 P i y hy)

/-- Transition on the same literal normal fiber. -/
def transition
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) : V2 ≃L[ℝ] V2 :=
  TE09.LocalFrame.change ((positiveFrameCover x d n S hn D7 P).frame j y)
    ((positiveFrameCover x d n S hn D7 P).frame i y)

theorem transition_projection
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) (v : V4) :
    transition x d n S hn D7 P i j y
      ((positiveFrameCover x d n S hn D7 P).frame i y (projection x d n S y v)) =
      (positiveFrameCover x d n S hn D7 P).frame j y (projection x d n S y v) := by
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame j y)
    (((positiveFrameCover x d n S hn D7 P).frame i y).symm_apply_apply _)

theorem transition_identity
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) :
    transition x d n S hn D7 P i i y = ContinuousLinearEquiv.refl ℝ V2 := by
  apply ContinuousLinearEquiv.ext
  funext v
  exact ((positiveFrameCover x d n S hn D7 P).frame i y).apply_symm_apply v

theorem transition_cocycle
    (i j k : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) (v : V2) :
    transition x d n S hn D7 P j k y (transition x d n S hn D7 P i j y v) =
      transition x d n S hn D7 P i k y v := by
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame k y)
    (((positiveFrameCover x d n S hn D7 P).frame j y).symm_apply_apply _)

theorem transition_smooth
    (i j : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn I2 𝓘(ℝ,V2 →L[ℝ] V2) ∞
      (fun y => (transition x d n S hn D7 P i j y : V2 →L[ℝ] V2))
      ((positiveFrameCover x d n S hn D7 P).source i ∩
        (positiveFrameCover x d n S hn D7 P).source j) :=
  ((positiveFrameCover x d n S hn D7 P).change_smooth j i).mono
    (by intro y hy; exact ⟨hy.2,hy.1⟩)

theorem transition_positive
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    0 < (transition x d n S hn D7 P i j y : V2 →L[ℝ] V2).det :=
  TE09.LocalFrame.positive_change _ _ (actualNormalForm x d n S hn D7 P y)
    (positive_normal_basis x d n S hn D7 P j y hj)
    (positive_normal_basis x d n S hn D7 P i y hi)

/-- The actual quotient projection is smooth in the original ambient tangent
coordinates and the produced positive normal coordinates. -/
theorem quotient_projection_chart_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn ((I2).prod I4) 𝓘(ℝ,V2) ∞
      (fun q : OriginalSigma x d S.completion × V4 =>
        (positiveFrameCover x d n S hn D7 P).frame i q.1
          (projection x d n S q.1
            ((actualAmbientChange x d n S i.1 q.1).inverse q.2)))
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ univ) := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp (y : OriginalSigma x d S.completion)
      (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) : y ∈ p.source :=
    (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  have hfst : ContMDiffOn ((I2).prod I4) I2 ∞
      (fun q : OriginalSigma x d S.completion × V4 => q.1)
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ (univ : Set V4)) :=
    contMDiff_fst.contMDiffOn
  have hB := p.block_inverse_contMDiffOn.comp hfst (fun q hq => hp q.1 hq.1)
  have hv : ContMDiffOn ((I2).prod I4) I4 ∞
      (fun q : OriginalSigma x d S.completion × V4 => q.2)
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ (univ : Set V4)) :=
    contMDiff_snd.contMDiffOn
  have h2 := (ContinuousLinearMap.snd ℝ V2 V2).contMDiff.comp_contMDiffOn (hB.clm_apply hv)
  refine ((TE09.LocalFrame.correction i.2).toContinuousLinearMap.contMDiff.comp_contMDiffOn h2).congr ?_
  intro q hq
  rw [positive_frame_projection_readback x d n S hn D7 P i q.1 hq.1]
  rw [(actualAmbientChange_invertible x d n S hn D7 P i.1 q.1 (hp q.1 hq.1).1.2).self_apply_inverse]
  rfl

/-- An explicit ambient representative of the same positive normal coordinates. -/
def positiveNormalLift
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) : V2 →L[ℝ] V4 :=
  ((actualAmbientChange x d n S i.1 y).inverse.comp
    (actualConstantComplement x d n S hn D7 P i.1)).comp
      (TE09.LocalFrame.correction i.2).symm.toContinuousLinearMap

/-- The ambient lift projects to the inverse of precisely the same positive
normal trivialization. -/
theorem positiveNormalLift_projection
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (w : V2) :
    projection x d n S y (positiveNormalLift x d n S hn D7 P i y w) =
      ((positiveFrameCover x d n S hn D7 P).frame i y).symm w := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp : y ∈ p.source :=
    (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  change physicalNormalProjection x d n S y
    ((actualAmbientChange x d n S i.1 y).inverse
      (actualConstantComplement x d n S hn D7 P i.1
        ((TE09.LocalFrame.correction i.2).symm w))) = _
  rw [← p.frame_symm y hp]
  rfl

/-- In the original ambient chart the chosen normal lift is the fixed actual
complement, with the same orientation correction. -/
theorem positiveNormalLift_chart_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn ((I2).prod 𝓘(ℝ,V2)) I4 ∞
      (fun q : OriginalSigma x d S.completion × V2 =>
        actualAmbientChange x d n S i.1 q.1
          (positiveNormalLift x d n S hn D7 P i q.1 q.2))
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ univ) := by
  let L := (actualConstantComplement x d n S hn D7 P i.1).comp
    (TE09.LocalFrame.correction i.2).symm.toContinuousLinearMap
  refine (L.contMDiff.comp contMDiff_snd).contMDiffOn.congr ?_
  intro q hq
  have hp := (actualFrameCover x d n S hn D7 P).signedSource_subset
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hq.1
  exact (actualAmbientChange_invertible x d n S hn D7 P i.1 q.1 hp.1.2).self_apply_inverse _

#print axioms smooth_vector_bundle
#print axioms tangent_first_physical_orientation
#print axioms transition_smooth
#print axioms transition_positive
#print axioms quotient_projection_chart_smooth
#print axioms positiveNormalLift_projection
#print axioms positiveNormalLift_chart_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalBundle
