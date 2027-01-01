import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualSeamDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTailBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAmbientBandDiffeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
def originalCollarAmbient (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d) :=
  (actualOriginalSidePoint x d G side p).val
theorem originalCollar_embedding (side : Bool) :
    Topology.IsOpenEmbedding (originalCollarAmbient x d G side) :=
  (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal.comp (actualOriginalSidePoint_isOpenEmbedding x d G side)
def originalBoxPos {a : axisPlane} {R : ℝ}
    (q : Metric.ball a R × fullDisk R) := axisBoxJoin (q.1.val,q.2.val)
theorem actualOriginalSeamBox (side : Bool) (a : axisPlane)
    (ha : a.val∈C.chart.source) (hp : C.chart a.val∈range (originalCollarAmbient x d G side)) :
    ∃ R : ℝ, 0<R ∧ ∃ k : C(Metric.ball a R × fullDisk R,UnitS3 × capAttachmentTimeOpen x d),
    ∀ q,originalBoxPos q∈C.chart.source ∧
      originalCollarAmbient x d G side (k q)=C.chart (originalBoxPos q) ∧
      (originalCollarAmbient x d G side (k q)∈range (Completion.surfaceMap d.disk) ↔ q.2.val=0) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  let O := (originalCollar_embedding x d G side).toOpenPartialHomeomorph (originalCollarAmbient x d G side)
  have ot : O.target=range (originalCollarAmbient x d G side) := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target ..
  let c : axisPlane × E2 := (a,0)
  let X := axisBoxJoin
  have cx : Continuous X := (continuous_subtype_val.comp continuous_fst).add (normalInclusion.continuous.comp continuous_snd)
  have xc : X c=a.val := by simp [X,c,axisBoxJoin]
  let B (q : axisPlane × E2) := C.chart (X q)
  have cb (q) (h : X q∈C.chart.source) : ContinuousAt B q :=
    (C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds h)).comp cx.continuousAt
  have hs : X c∈C.chart.source := xc ▸ ha
  have ht : B c∈O.target := by rw [ot]; change C.chart (X c)∈_; rwa [xc]
  have H : ∀ᶠ q in 𝓝 c, X q∈C.chart.source ∧ B q∈O.target :=
    by filter_upwards [cx.continuousAt.preimage_mem_nhds (C.chart.open_source.mem_nhds hs), (cb c hs).preimage_mem_nhds (O.open_target.mem_nhds ht)] with q h t using ⟨h,t⟩
  obtain ⟨R,hR,hbox⟩ := Metric.mem_nhds_iff.mp H
  let J (q : Metric.ball a R × fullDisk R) : axisPlane × E2 := (q.1.val,q.2.val)
  have cj : Continuous J := by dsimp [J]; fun_prop
  have hq (q : Metric.ball a R × fullDisk R) := hbox (a:=J q) (by
    change dist (J q) c<R; rw [Prod.dist_eq,max_lt_iff]; exact ⟨q.1.property,by simpa [J,c] using q.2.property⟩)
  let k (q : Metric.ball a R × fullDisk R) := O.symm (B (J q))
  have ck : Continuous k := continuous_iff_continuousAt.mpr (fun q=>
    ((O.symm.continuousOn.continuousAt (O.open_target.mem_nhds (hq q).2)).comp (cb _ (hq q).1)).comp cj.continuousAt)
  refine ⟨R,hR,⟨k,ck⟩,?_⟩
  intro q
  have eq : originalCollarAmbient x d G side (k q)=C.chart (originalBoxPos q) := O.right_inv (hq q).2
  refine ⟨(hq q).1,eq,?_⟩
  change originalCollarAmbient x d G side (k q)∈_ ↔ _
  rw [eq]; change C.chart (X (J q)) ∈ _ ↔ _
  rw [C.surface_iff _ (hq q).1,←normalProjection_eq_zero_iff]
  exact (congrArg (·=0) (join_normproj (J q))).to_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOriginalSeamBox
