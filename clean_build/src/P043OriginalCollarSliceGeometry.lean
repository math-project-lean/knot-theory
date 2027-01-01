import P043OriginalCollarSliceTime
import P043OriginalEnergyReadback

/-! The literal original physical slice and its regular complement lift.
The preimage square uses the preserved original off-axis equivalence. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02
open Geometry.GG41Original P043OriginalCollarSliceTime
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def regularPoint (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (epsilon : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K:=K) side) ×
      outgoingSmallTime epsilon) : ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion side (p.1,shiftedTime epsilon p.2)

def physicalPoint (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (epsilon : ℝ)
    (p : UnitS3×outgoingSmallTime epsilon) : Completion.Ambient d :=
  ASDGeometry.openEndMap (d:=d) side (p.1,shiftedTime epsilon p.2)

def boundaryInclusion (K : Representative) (side : Bool) (epsilon : ℝ) :
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K:=K) side) ×
      outgoingSmallTime epsilon → UnitS3×outgoingSmallTime epsilon :=
  Prod.map Subtype.val id

variable (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (epsilon : ℝ)

theorem regularPoint_isOpenEmbedding : IsOpenEmbedding (regularPoint S side epsilon) :=
  (nativeProductEndPoint_isOpenEmbedding S.completion side).comp
    (IsOpenEmbedding.id.prodMap (shiftedTime_isOpenEmbedding epsilon))

theorem physicalPoint_isOpenEmbedding : IsOpenEmbedding (physicalPoint S side epsilon) := by
  have he : IsOpenEmbedding (ASDGeometry.openEndMap (d:=d) side) := by
    cases side with
    | false => exact S.completion.innerOpenEnd_openEmbedding
    | true => exact S.completion.outerOpenEnd_openEmbedding
  exact he.comp (IsOpenEmbedding.id.prodMap (shiftedTime_isOpenEmbedding epsilon))

theorem boundaryInclusion_measurableEmbedding :
    MeasurableEmbedding (boundaryInclusion K side epsilon) :=
  (MeasurableEmbedding.subtype_coe
    (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K:=K) side)).isOpen.measurableSet).prodMap
      MeasurableEmbedding.id

theorem physical_square :
    originalInclusion S ∘ regularPoint S side epsilon=
      physicalPoint S side epsilon ∘ boundaryInclusion K side epsilon := rfl

theorem regular_preimage :
    (originalInclusion S)⁻¹' range (physicalPoint S side epsilon)=
      range (regularPoint S side epsilon) := by
  ext q
  constructor
  · rintro ⟨p,hp⟩
    have ho : physicalPoint S side epsilon p∉range (Completion.surfaceMap d) := by
      rw [hp]
      exact q.property
    have hy : p.1∈KnotHolonomy.Family.KnotComplement.complementOpen
        (ASDGeometry.endKnot (K:=K) side) :=
      (nativeOpenEnd_offAxis_iff S.completion side (p.1,shiftedTime epsilon p.2)).mp ho
    refine ⟨(⟨p.1,hy⟩,p.2),?_⟩
    apply Subtype.ext
    exact hp
  · rintro ⟨p,rfl⟩
    exact ⟨boundaryInclusion K side epsilon p,rfl⟩

theorem regularPoint_range_tail :
    range (regularPoint S side epsilon)⊆
      nativeProductEndPoint S.completion side '' nativeProductEndTail K side := by
  rintro _ ⟨p,rfl⟩
  refine ⟨(p.1,shiftedTime epsilon p.2),?_,rfl⟩
  exact shiftedTime_gt_one epsilon p.2

#print axioms regular_preimage
#print axioms regularPoint_range_tail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceGeometry

