import Original818LiteralApproach

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam IncomingNativeFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





theorem incoming818_full_coordinate_tendsto_iff {a : axisPlane} {δ : ℝ}
    (B : axisBox a δ → incomingCapBall) (emb : IsOpenEmbedding B)
    (v : ℕ → axisBox a δ) (q : axisBox a δ) :
    Tendsto v atTop (𝓝 q) ↔ Tendsto (fun i=>B (v i)) atTop (𝓝 (B q)) :=
  emb.isEmbedding.tendsto_nhds_iff

theorem incoming818_literal_approach {a : axisPlane} {δ : ℝ}
    (B : axisBox a δ → incomingCapBall) (emb : IsOpenEmbedding B) (q : axisBox a δ) :
    ∃ u : ℕ → punctBox (a:=a) (R:=δ),
      Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) ∧
      Tendsto (fun i=>B (incDiskBox (u i))) atTop (𝓝 (B q)) := by
  obtain ⟨u,lim⟩ := original818_literal_punctured_approach a δ q
  exact ⟨u,lim,(incoming818_full_coordinate_tendsto_iff B emb _ q).mp lim⟩

theorem incoming818_representative_limit_independent {a : axisPlane} {δ : ℝ}
    (B : axisBox a δ → incomingCapBall) (emb : IsOpenEmbedding B)
    (u v : ℕ → punctBox (a:=a) (R:=δ)) (q : axisBox a δ)
    (hu : Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q))
    (hv : Tendsto (fun i=>incDiskBox (v i)) atTop (𝓝 q))
    (b c : incomingCapBall)
    (hb : Tendsto (fun i=>B (incDiskBox (u i))) atTop (𝓝 b))
    (hc : Tendsto (fun i=>B (incDiskBox (v i))) atTop (𝓝 c)) :
    b=B q ∧ c=B q ∧ b=c := by
  have eb : b=B q := tendsto_nhds_unique hb ((emb.continuous.continuousAt).tendsto.comp hu)
  have ec : c=B q := tendsto_nhds_unique hc ((emb.continuous.continuousAt).tendsto.comp hv)
  exact ⟨eb,ec,eb.trans ec.symm⟩

theorem incoming818_image_inverse_convergence {a : axisPlane} {δ : ℝ}
    (B : axisBox a δ → incomingCapBall) (emb : IsOpenEmbedding B) :
    ∃ H : axisBox a δ ≃ₜ range B,
      (∀ q,(H q).val=B q) ∧ (∀ b,B (H.symm b)=b.val) ∧
      (∀ q,H.symm (H q)=q) ∧
      ∀ (v : ℕ → range B) (q : axisBox a δ),
        Tendsto (fun i=>H.symm (v i)) atTop (𝓝 q) ↔
        Tendsto (fun i=>(v i).val) atTop (𝓝 (B q)) := by
  let H := emb.isEmbedding.toHomeomorph
  have inv (b : range B) : B (H.symm b)=b.val := congrArg Subtype.val (H.apply_symm_apply b)
  refine ⟨H,fun _=>rfl,inv,H.symm_apply_apply,?_⟩
  intro v q
  convert (emb.isEmbedding.tendsto_nhds_iff (f:=fun i=>H.symm (v i)) (y:=q)) using 1
  simp only [Function.comp_def,inv]
#print axioms incoming818_image_inverse_convergence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
