import Outgoing914OrdinaryPoint
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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



open SourceCapCoverChartReadback SourceActualCapCyclicCover
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts
open SourceCapBranchedTopology
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4


/-- At a genuine ordinary sheet, obtain both pointwise chart-posting and
ambient chart-source membership from the ORIGINAL regular chart, not from
a sign hypothesis, an independently chosen seam or an equality at one point. -/
theorem outgoing914_original_chart_source (hn:0<n) (r q:capInteriorOpen x d n hn)
  (a:CapCyclicComplementCover x d n) (reg:r.val=Sum.inl a):
  letI:=capInteriorEuclideanChartedSpace x d n hn
  q∈(chartAt E4 r).source →
    (capBranchedProjection x d n q.val).val ∈ (actualBallAmbientChart (capCoverBallProjection x d n a)).ambient.source :=by
 letI:=capInteriorEuclideanChartedSpace x d n hn
 intro h
 have old:q.val∈(capFilledChartAt x d n hn r.val).source:=by
   have h':=h.1
   rw [OpenPartialHomeomorph.symm_target] at h'
   change q∈((capFilledChartAt x d n hn r.val).subtypeRestr ⟨r⟩).source at h'
   rw [OpenPartialHomeomorph.subtypeRestr_source] at h'
   exact h'
 rw [reg] at old
 change capBranchedProjection x d n q.val ∈ Subtype.val ⁻¹' (actualBallAmbientChart (capCoverBallProjection x d n a)).ambient.source
 rw [←actualBall_chart_source]
 exact capFilledCoverChart_projection_source x d n a q.val old

theorem outgoing914_double_chart_germs (hn:0<n) (r s:capInteriorOpen x d n hn)
  (a:CapCyclicComplementCover x d n) (reg:s.val=Sum.inl a) (e:GC03.Coord 4≃L[ℝ]E4) (y:E4):
  letI:=capInteriorEuclideanChartedSpace x d n hn
  let R:=outgoing870ChartPartial x d n hn r
  let C:=outgoing870ChartPartial x d n hn s
  let j:=outgoing877CoordinateChart x d n hn r e
  let B:=(actualBallAmbientChart (capCoverBallProjection x d n a)).ambient
  let W:=fun v:E4=>(capBranchedProjection x d n (j (e.symm v))).val
  let T:= C ∘ R.symm
  y∈R.target → R.symm y∈C.source →
   W y∈B.source ∧ T =ᶠ[𝓝 y] B ∘ W ∧ W =ᶠ[𝓝 y] B.symm ∘ T ∧
     DifferentiableAt ℝ T y ∧ DifferentiableAt ℝ W y ∧
     (fderiv ℝ T y).det = (fderiv ℝ B (W y)).det * (fderiv ℝ W y).det :=by
 letI:=capInteriorEuclideanChartedSpace x d n hn
 letI:=capInteriorEuclideanIsManifold x d n hn
 intro R C j B W T yr ys
 have jr (v:E4):j (e.symm v)=(R.symm v).val:=by
   change outgoing870InverseChartPartial x d n hn r (e (e.symm v))=_
   rw [e.apply_symm_apply]
   rfl
 have law (v:E4) (mem:R.symm v∈C.source):T v=B (W v) ∧ W v∈B.source:=by
   have eqj:=jr v
   change C (R.symm v)=B ((capBranchedProjection x d n (j (e.symm v))).val) ∧
     (capBranchedProjection x d n (j (e.symm v))).val∈B.source
   rw [eqj]
   change R.symm v∈(extChartAt 𝓘(ℝ,E4) s).source at mem
   rw [extChartAt_source] at mem
   exact ⟨outgoing914_regular_point_identity x d n hn s (R.symm v) a reg mem,
     outgoing914_original_chart_source x d n hn s (R.symm v) a reg mem⟩
 have cont:ContinuousAt R.symm y:=R.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt (R.open_target.mem_nhds yr)
 have near:∀ᶠ v in 𝓝 y,R.symm v∈C.source:=cont.preimage_mem_nhds (C.open_source.mem_nhds ys)
 have fg:T =ᶠ[𝓝 y] B ∘ W:=near.mono (fun v hv=>(law v hv).1)
 have bg:W =ᶠ[𝓝 y] B.symm ∘ T:=by
   filter_upwards [near] with v hv
   change W v=B.symm (T v)
   rw [(law v hv).1,B.left_inv (law v hv).2]
 have dc:=C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds ys)
 have dr:=R.contMDiffOn_invFun.contMDiffAt (R.open_target.mem_nhds yr)
 have dt:DifferentiableAt ℝ T y:=(contMDiffAt_iff_contDiffAt.mp (dc.comp y dr)).differentiableAt (by simp)
 have wsrc:W y∈B.source:=(law y ys).2
 have tgt:T y∈B.target:=(law y ys).1.symm ▸ B.map_source wsrc
 have db:= (actualBallAmbientChart (capCoverBallProjection x d n a)).smooth_symm.contDiffAt (B.open_target.mem_nhds tgt)
 have dw:DifferentiableAt ℝ W y:=((db.differentiableAt (by simp)).comp y dt).congr_of_eventuallyEq bg
 have df:= (actualBallAmbientChart (capCoverBallProjection x d n a)).smooth.contDiffAt (B.open_source.mem_nhds wsrc)
 refine ⟨wsrc,fg,bg,dt,dw,?_⟩
 rw [fg.fderiv_eq,fderiv_comp y (df.differentiableAt (by simp)) dw]
 exact LinearMap.det_comp _ _
#print axioms outgoing914_double_chart_germs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
