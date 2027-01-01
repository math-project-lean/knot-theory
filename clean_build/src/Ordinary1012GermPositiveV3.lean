import Ordinary1012ParameterSameV2
import Ordinary1011GermDensityV3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1012
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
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
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




open GG02.OriginalFrame809 GG06.Reentry981
open GG02.Reentry1011 GG02.Reentry1002 GG02.Reentry983
theorem ordinary1012_normalized_germ_positive (β:ℝ)
 (q r:capAttachmentOriginalPiece x d S.completion)
 (a:(retained949RegularChart x d n S q).domain)
 (b:(retained949RegularChart x d n S r).domain)
 (P:E4→E4) (z:E4) (V:Set E4) (oV:IsOpen V) (zV:z∈V)
 (hp:DifferentiableAt ℝ P z)
 (inside:∀u∈V,u∈(retained809OrdinaryNormalizedChart x d n S β q a).domain ∧
   P u∈(retained809OrdinaryNormalizedChart x d n S β r b).domain ∧
   (retained809OrdinaryNormalizedChart x d n S β q a).projection u=
   (retained809OrdinaryNormalizedChart x d n S β r b).projection (P u)):
 0<(fderiv ℝ P z).det :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 let wa:=retained809OrdinaryWeight x d n S q a.val
 let wb:=retained809OrdinaryWeight x d n S r b.val
 let ga:=retained950NativeGauge wa
 let gb:=retained950NativeGauge wb
 let za:=ga.symm z
 let F:E4→E4:=fun u=>gb.symm (P (ga u))
 have az:ga za=z:=ga.apply_symm_apply z
 have df:DifferentiableAt ℝ F za:=by
  exact gb.symm.differentiableAt.comp za ((az.symm ▸ hp).comp za ga.differentiableAt)
 have hb:(gb.symm (P z))∈(retained949OrdinaryParameter x d n S r).source:=
  (ordinary1012_normalized_parameter_same x d n S β q r a b z (P z)
    (inside z zV).1 (inside z zV).2.1 (inside z zV).2.2).2.1
 have germ:((retained949OrdinaryParameter x d n S r) ∘ F)=ᶠ[𝓝 za]
   (retained949OrdinaryParameter x d n S q):=by
  have hv:∀ᶠu in 𝓝 za,ga u∈V:=ga.continuous.continuousAt.preimage_mem_nhds (az.symm ▸ oV.mem_nhds zV)
  filter_upwards [hv] with u hu
  have h:=ordinary1012_normalized_parameter_same x d n S β q r a b (ga u) (P (ga u))
    (inside (ga u) hu).1 (inside (ga u) hu).2.1 (inside (ga u) hu).2.2
  have eq:=h.2.2.symm
  change (retained949OrdinaryParameter x d n S r) (F u)=
    (retained949OrdinaryParameter x d n S q) (ga.symm (ga u)) at eq
  change (retained949OrdinaryParameter x d n S r) (F u)=
    (retained949OrdinaryParameter x d n S q) u
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using eq
 have fm:F za∈(retained949OrdinaryParameter x d n S r).source:=by
  change gb.symm (P (ga za))∈_
  rwa [az]
 have density:=retained1011_ordinary_germ_density x d n S q r F za fm df germ
 have hs:=retained809_ordinary_normalized_positive x d n S β q a z (inside z zV).1
 have ht:=retained809_ordinary_normalized_positive x d n S β r b (P z) (inside z zV).2.1
 have hws:retained809OrdinaryWeight x d n S q za≠0:=by
  intro h
  change 0<axis953Sign wa*retained809OrdinaryWeight x d n S q za at hs
  rw [h,mul_zero] at hs
  exact lt_irrefl _ hs
 have cal:0<retained809OrdinaryWeight x d n S r (F za)*(fderiv ℝ F za).det/
    retained809OrdinaryWeight x d n S q za:=by
  rw [density,div_self hws]
  exact zero_lt_one
 have ht':0<axis953Sign wb*retained809OrdinaryWeight x d n S r (F za):=by
  change 0<axis953Sign wb*retained809OrdinaryWeight x d n S r (gb.symm (P (ga za)))
  rw [az]
  exact ht
 have pos:=native950_gauged_positive wa wb F za df hs ht' cal
 have funEq:(fun v=>retained950NativeGauge wb (F ((retained950NativeGauge wa).symm v)))=P:=by
  funext v
  change gb (gb.symm (P (ga (ga.symm v))))=P v
  rw [ga.apply_symm_apply,gb.apply_symm_apply]
 rw [funEq] at pos
 exact az ▸ pos
#print axioms ordinary1012_normalized_germ_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1012
