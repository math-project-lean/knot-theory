import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05OutgoingSeamPhysicalPosting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


open GG25Canonical MeasureTheory

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


open GP01 KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion

open GG06

open SourceCapBranchedTopology
open SourceActualBallSmoothInclusion SourceActualBallSmoothAtlas SourceCapCoverChartReadback SourceCapFilledChartedSpace SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open Manifold
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4

theorem outgoingSeamToFull_open : Topology.IsOpenEmbedding (outgoingSeamToFull x d (n:=n)) := by
  let F := actualOutgoingCapBandDiffeomorph x d
  let π := outgoingPieceProj x d n
  have cp : Continuous π := (continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)).subtype_mk _
  let O : TopologicalSpace.Opens (outgoingFullPiece x d n) :=
    ⟨π ⁻¹' (actualOutgoingCapBand x d : Set _),(actualOutgoingCapBand x d).isOpen.preimage cp⟩
  let B := fun z : O => (⟨π z.val,z.property⟩ : actualOutgoingCapBand x d)
  have cb : Continuous B := (cp.comp continuous_subtype_val).subtype_mk _
  let bas (w : ActualOutgoingFilledSeam x d n) : π (outgoingSeamToFull x d w)=capAttachmentCapPoint x d w.val.1 := Subtype.ext w.property
  let To := fun w : ActualOutgoingFilledSeam x d n => (⟨outgoingSeamToFull x d w,w.val.1,(bas w).symm⟩ : O)
  have bt (w : ActualOutgoingFilledSeam x d n) : B (To w)=F w.val.1 := Subtype.ext (bas w)
  let rev (z : O) : ActualOutgoingFilledSeam x d n :=
    ⟨(F.symm (B z),z.val.val), (congrArg (fun b : actualOutgoingCapBand x d => b.val.val) (F.apply_symm_apply (B z))).symm⟩
  let h : ActualOutgoingFilledSeam x d n ≃ₜ O := {
    toFun := To
    invFun := rev
    left_inv := by
      intro w; apply Subtype.ext; apply Prod.ext
      · change F.symm (B (To w))=w.val.1
        rw [bt,F.symm_apply_apply]
      · rfl
    right_inv := fun z=>Subtype.ext (Subtype.ext rfl)
    continuous_toFun := (outgoingSeamToFull_cont x d).subtype_mk _
    continuous_invFun := ((F.symm.continuous.comp cb).prodMk (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  exact O.isOpen.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

#print axioms outgoingSeamToFull_open
#check contMDiffOn_model_symm
theorem outgoingSource_oldBall (hn : 0<n) (r z : outgoingFullPiece x d n)
    (a : CapCyclicComplementCover x d n) (ha : r.val=Sum.inl a)
    (hz : z∈(outgoingE4Chart x d n hn r).source) :
    capBranchedProjection x d n z.val∈(capCoverBaseChart x d n a).source := by
  apply capFilledCoverChart_projection_source
  let p₀ := fullPieceInTrueInterior x d n hn r
  let v := fullPieceInTrueInterior x d n hn z
  have h : v∈(SC02.sc02Chart x d n hn p₀).source := hz.2
  have old := SC02.sc02Chart_mem_original_source x d n hn p₀ v h
  change z.val∈(capFilledChartAt x d n hn r.val).source at old
  rwa [ha] at old

theorem outgoingRegular_actualBaseInverse (hn : 0<n) (r : outgoingFullPiece x d n)
    (a : CapCyclicComplementCover x d n) (ha : r.val=Sum.inl a) :
    let A := outgoingE4Chart x d n hn r
    ∃ F : E4 → ClosedBall4, ContMDiffAt 𝓘(ℝ,E4) (𝓡∂ 4) ∞ F (A r) ∧
      ∀ z∈A.source,F (A z)=capBranchedProjection x d n z.val := by
  let A := outgoingE4Chart x d n hn r
  let B := capCoverBaseChart x d n a
  let T := fun z : outgoingFullPiece x d n=>capBranchedProjection x d n z.val
  have center := outgoingE4Chart_center x d n hn r
  have eq (z) (hz : z∈A.source) : A z=Ih (B (T z)) := outgoingRegularChart_physicalBase x d n hn r z a ha hz
  have ht := A.map_source center
  have rangeN : range Ih ∈ 𝓝 (A r) := Filter.mem_of_superset (A.open_target.mem_nhds ht) (by
    intro w hw
    exact ⟨B (T (A.symm w)),(eq _ (A.map_target hw)).symm.trans (A.right_inv hw)⟩)
  have sym (z) (hz : z∈A.source) : (Ih).symm (A z)=B (T z) := by rw [eq z hz,(Ih).left_inv]
  have hb (z) (hz : z∈A.source) : T z∈B.source := outgoingSource_oldBall x d hn r z a ha hz
  have hbt : (Ih).symm (A r)∈B.target := by rw [sym _ center]; exact B.map_source (hb _ center)
  have bs := (contMDiffOn_symm_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n a)).contMDiffAt (B.open_target.mem_nhds hbt)
  have ms := (contMDiffOn_model_symm (I:=Ih) (n:=∞)).contMDiffAt rangeN
  refine ⟨fun t=>B.symm ((Ih).symm t),bs.comp (f:=(Ih).symm) (A r) ms,?_⟩
  intro z hz; exact (congrArg B.symm (sym z hz)).trans (B.left_inv (hb z hz))
#print axioms outgoingSource_oldBall
#print axioms outgoingRegular_actualBaseInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
