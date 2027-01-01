import Incoming808CylinderOpen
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

theorem incoming808_full_extension_isOpenMap (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion false (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),incoming773LiftPoint x d n (Z ((full779_positive n)^[j] q))=
      (SourceActualIncomingMetricDeck001.incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (Z q))) : IsOpenMap Z := by
  intro A hA
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨q,hq,rfl⟩
  by_cases hz : q.2.val=0
  · obtain ⟨ε,he,J,props,w,hw⟩ := box792_axis_local_cylinder A hA q hq hz
    have coord (v : axisBox q.1.val ε) : (J v).1.val=v.1.val ∧ (J v).2.val=v.2.val :=
      ⟨(props v).1,(props v).2.1⟩
    have op := (incoming808_cylinder_open x d n S hn p Z post source iter J coord)
    have mem : Z q∈range (Z.comp J) := ⟨w,congrArg Z hw⟩
    apply Filter.mem_of_superset (op.mem_nhds mem)
    rintro z ⟨v,rfl⟩
    exact ⟨J v,(props v).2.2,rfl⟩
  · let Ψ := fun v : punctBox (a:=a) (R:=r)=>(v.1.val,v.2.val)
    have cΨ : Continuous Ψ := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    let B : Set (punctBox (a:=a) (R:=r)) := Ψ ⁻¹' (box792_coordinates '' A)
    have opB : IsOpen B := ((box792_coordinates_openEmbedding a ρ).isOpenMap A hA).preimage cΨ
    have eE : IsOpenEmbedding (fun v : punctBox (a:=a) (R:=r)=>(E v).val) :=
      hU.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
    have mem : Z q∈(fun v : punctBox (a:=a) (R:=r)=>(E v).val) '' B :=
      ⟨punct778_fromFull hρ q hz,⟨q,hq,rfl⟩,(agree q hz).symm⟩
    apply Filter.mem_of_superset ((eE.isOpenMap B opB).mem_nhds mem)
    rintro z ⟨v,hv,ev⟩
    obtain ⟨w,hw,eq⟩ := hv
    have normeq : w.2.val=v.2.val := congrArg Prod.snd eq
    have wn : w.2.val≠0 := fun e=>v.2.property.1 (normeq.symm.trans e)
    have ew : punct778_fromFull hρ w wn=v :=
      Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext normeq)
    refine ⟨w,hw,?_⟩
    rw [agree w wn,ew]
    exact ev

theorem incoming808_full_extension_openEmbeddings (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion false (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (inj : Injective Z)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),incoming773LiftPoint x d n (Z ((full779_positive n)^[j] q))=
      (SourceActualIncomingMetricDeck001.incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (Z q))) :
    IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (Z q)) := by
  have emb := IsOpenEmbedding.of_continuous_injective_isOpenMap Z.continuous inj
    (incoming808_full_extension_isOpenMap x d n S hn p hρ hU E Z agree post source iter)
  exact ⟨emb,(incoming800LiftPoint_openEmbedding x d n).comp emb⟩
#print axioms incoming808_full_extension_openEmbeddings
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
