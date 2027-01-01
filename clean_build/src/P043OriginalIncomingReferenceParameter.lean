import P043OriginalEndInverseReadback
import P043OriginalEndBoundaryReadback

/-! Actual incoming native boundary and literal fixed-reference P012
parameters read through a genuine full-axis original end lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingReferenceParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingBallNative001 SourceActualIncomingBoundaryNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open Geometry.GG02 Geometry.GG41Original
open KnotHolonomy.P043OriginalEndReferenceTransport KnotHolonomy.P043OriginalEndBoundaryReadback
open P037OriginalProduct P037OpenPartial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  {p : Completion.Surface d.disk}
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (U : TopologicalSpace.Opens (Model 4)) (hU : (U:Set (Model 4))⊆L.chart.target)
  (hreg : (U:Set (Model 4))⊆OffAxisSource n (S.atlas.charts p).chart)
local notation "Yreg" => KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative
local notation "Params" => Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d

def nativeBoundary (z : U) : Yreg :=
  ⟨(L.chart.symm z.val).1,fun hz=>
    inverse_regular L z.val (hU z.property) (hreg z.property)
      ((incomingNativeSphereMap_divisor_iff n _).mpr hz)⟩

theorem nativeBoundary_smooth :
    ContMDiff (𝓡 4) (𝓡 3) ∞ (nativeBoundary x d n S L U hU hreg) := by
  apply (ContMDiff.subtypeVal_comp_iff
    (KnotHolonomy.Family.KnotComplement.complementOpen unknotRepresentative) _).mp
  intro z
  exact ((L.chart.symm.contMDiffOn_toFun.contMDiffAt
    (L.chart.open_target.mem_nhds (hU z.property))).comp z
      contMDiff_subtype_val.contMDiffAt).fst

def nativeTime (z : U) : Completion.PositiveTime :=
  ⟨(L.chart.symm z.val).2,L.positive _ (L.chart.map_target (hU z.property))⟩

theorem nativeTime_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (nativeTime x d n S L U hU) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  intro z
  exact ((L.chart.symm.contMDiffOn_toFun.contMDiffAt
    (L.chart.open_target.mem_nhds (hU z.property))).comp z
      contMDiff_subtype_val.contMDiffAt).snd

def reference (tau : capAttachmentTimeOpen x d) (z : U) : Params :=
  (nativeBoundary x d n S L U hU hreg z,tau)

theorem reference_smooth (tau : capAttachmentTimeOpen x d) :
    ContMDiff (𝓡 4) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞
      (reference x d n S L U hU hreg tau) :=
  (nativeBoundary_smooth x d n S L U hU hreg).prodMk contMDiff_const

def actualPoint (z : U) : Complement S.completion :=
  incomingSourcePoint x d n S
    (nativeBoundary x d n S L U hU hreg z,nativeTime x d n S L U hU z)

theorem actualPoint_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualPoint x d n S L U hU hreg) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (incomingSourcePoint_smooth x d n S).comp
    ((nativeBoundary_smooth x d n S L U hU hreg).prodMk
      (nativeTime_smooth x d n S L U hU))

theorem actualPoint_read (z : U) :
    (actualPoint x d n S L U hU hreg z).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z.val :=
  (inverse_physical L z.val (hU z.property)).symm

theorem boundary_eq (aEnd : physicalEndOpen S.completion false)
    (tau : capAttachmentTimeOpen x d) (z : U) :
    endBoundary S.completion false aEnd
      (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion
        (reference x d n S L U hU hreg tau z))=
      endBoundary S.completion false aEnd (actualPoint x d n S L U hU hreg z) := by
  rw [Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_endBoundary]
  exact (boundary_product S.completion false aEnd
    (incomingPhysicalParameter n
      (nativeBoundary x d n S L U hU hreg z,nativeTime x d n S L U hU z))).symm

/-- Total maps for ordinary differentiation, obtained from the actual
open inclusion inverse. Their germ on U is the literal inverse lift. -/
def localInclusion (z0 : U) := P037OpenPartial.inclusion (𝓡 4) U ⟨z0⟩

def referenceOn (tau : capAttachmentTimeOpen x d) (z0 : U) : Model 4 → Params :=
  reference x d n S L U hU hreg tau ∘ (localInclusion U z0).symm

def actualPointOn (z0 : U) : Model 4 → Complement S.completion :=
  actualPoint x d n S L U hU hreg ∘ (localInclusion U z0).symm

theorem referenceOn_smooth (tau : capAttachmentTimeOpen x d) (z0 : U) (z : Model 4)
    (hz : z∈U) : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞
      (referenceOn x d n S L U hU hreg tau z0) z := by
  have hs : z∈(localInclusion U z0).target := by
    rw [localInclusion,P037OpenPartial.inclusion_target]
    exact hz
  exact (reference_smooth x d n S L U hU hreg tau).contMDiffAt.comp z
    ((localInclusion U z0).symm.contMDiffOn_toFun.contMDiffAt
      ((localInclusion U z0).open_target.mem_nhds hs))

theorem actualPointOn_read (z0 : U) (z : Model 4) (hz : z∈U) :
    (actualPointOn x d n S L U hU hreg z0 z).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z := by
  have hs : z∈(localInclusion U z0).target := by
    rw [localInclusion,P037OpenPartial.inclusion_target]
    exact hz
  have he : ((localInclusion U z0).symm z).val=z :=
    (localInclusion U z0).right_inv hs
  exact (actualPoint_read x d n S L U hU hreg _).trans (congrArg _ he)

theorem actualPointOn_smooth (z0 : U) (z : Model 4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (actualPointOn x d n S L U hU hreg z0) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hs : z∈(localInclusion U z0).target := by
    rw [localInclusion,P037OpenPartial.inclusion_target]
    exact hz
  exact (actualPoint_smooth x d n S L U hU hreg).contMDiffAt.comp z
    ((localInclusion U z0).symm.contMDiffOn_toFun.contMDiffAt
      ((localInclusion U z0).open_target.mem_nhds hs))

theorem actualPointOn_mem (z0 : U) (z : Model 4) :
    (actualPointOn x d n S L U hU hreg z0 z).val∈
      PositiveWeightSupply.actualEndOpen S.completion false :=
  product_mem S.completion false _

include L hU hreg in
theorem original_mem (z0 : U) (z : Model 4) (hz : z∈U) :
    uniformizingMap S.completion n (S.atlas.charts p).chart z∈
      PositiveWeightSupply.actualEndOpen S.completion false := by
  rw [←actualPointOn_read x d n S L U hU hreg z0 z hz]
  exact actualPointOn_mem x d n S L U hU hreg z0 z

theorem boundary_germ (aEnd : physicalEndOpen S.completion false)
    (tau : capAttachmentTimeOpen x d) (z0 : U) (z : Model 4) :
    endBoundary S.completion false aEnd ∘
      (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘
        referenceOn x d n S L U hU hreg tau z0) =ᶠ[𝓝 z]
      endBoundary S.completion false aEnd ∘ actualPointOn x d n S L U hU hreg z0 :=
  Filter.Eventually.of_forall (fun y=>boundary_eq x d n S L U hU hreg aEnd tau
    ((localInclusion U z0).symm y))

#print axioms nativeBoundary_smooth
#print axioms boundary_eq
#print axioms actualPointOn_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingReferenceParameter
