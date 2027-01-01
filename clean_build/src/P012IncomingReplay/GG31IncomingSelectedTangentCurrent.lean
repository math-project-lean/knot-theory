/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31IncomingSelectedAdjointCurrent

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012_GG31IncomingSelectedTangentCurrent_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedTangentCurrent_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedTangentCurrent_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedTangentCurrent_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedTangentCurrent_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
open SourceActualTwoCapEndFrame SourceActualTwoCapFrameConnection
open KnotHolonomy.Analysis.SU2AngularConnection (su2)
local notation "Iu" => (𝓘(ℝ,Model 4))
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega)

private theorem gg31CurrentInclusionInverse_cancel
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let i := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk)
    ∀ v : TangentSpace (𝓡 4) q, ASDGeometry.inclusionDerivativeInverse S.completion q
      (mfderiv (𝓡 4) (𝓡 4) i q v) = v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro i v
  classical
  let O := S.completion.complementOpen
  let r : Completion.Ambient d.disk → ASDGeometry.Complement S.completion :=
    fun y => if h : y ∈ O then ⟨y,h⟩ else q
  have hri : r ∘ i = (id : ASDGeometry.Complement S.completion → _) := by
    funext p
    have hp : p.val ∈ O := p.property
    simp [r,i,hp]
  have hrq : r (i q) = q := congrFun hri q
  have hg : i ∘ r =ᶠ[𝓝 (i q)] (id : Completion.Ambient d.disk → _) := by
    have hO : ∀ᶠ p in 𝓝 (i q), p ∈ O := O.isOpen.mem_nhds q.property
    filter_upwards [hO] with p hp
    simp [r,i,hp]
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ i :=
    contMDiff_subtype_val (U:=O)
  have hir : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (i ∘ r) (i q) :=
    contMDiffAt_id.congr_of_eventuallyEq hg
  have hr : ContMDiffAt (𝓡 4) (𝓡 4) ∞ r (i q) :=
    (ContMDiffAt.subtypeVal_comp_iff O r (i q)).mp hir
  have hdI := (hi q).mdifferentiableAt (by simp)
  have hdR := hr.mdifferentiableAt (by simp)
  let Ji := mfderiv (𝓡 4) (𝓡 4) i q
  let Jr := mfderiv (𝓡 4) (𝓡 4) r (i q)
  have left : Jr.comp Ji = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) q) := by
    have hc := mfderiv_comp q hdR hdI
    change mfderiv (𝓡 4) (𝓡 4) (r ∘ i) q = Jr.comp Ji at hc
    rw [hri,mfderiv_id] at hc
    exact hc.symm
  have right : Ji.comp Jr = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) (i q)) := by
    have hI' : MDifferentiableAt (𝓡 4) (𝓡 4) i (r (i q)) := hrq.symm ▸ hdI
    have hc := mfderiv_comp (i q) hI' hdR
    have hc' : mfderiv (𝓡 4) (𝓡 4) (i ∘ r) (i q) = Ji.comp Jr := by
      rw [hrq] at hc
      exact hc
    have hg' := Filter.EventuallyEq.mfderiv_eq (I:=(𝓡 4)) (I':=(𝓡 4)) hg
    rw [hc',mfderiv_id] at hg'
    exact hg'
  have e := ContinuousLinearMap.inverse_eq right left
  change Ji.inverse (Ji v) = v
  rw [e]
  exact congrArg (fun F : TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q => F v) left

/- Literal original coverTangent agrees with the derivative of the verified
same selected W, not just with its value at q. The post field is CP023's
whole original box germ, not a freely added linear equality. -/
theorem originalGG07IncomingSelected_coverTangent
    (s : Completion.Surface d.disk) (a₀ : axisPlane) (δ : ℝ)
    (q : axisBox a₀ δ) (U : TopologicalSpace.Opens (Model 4))
    (hq : originalBoxPos q ∈ U) (W : U → ASDGeometry.Complement S.completion)
    (hW : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff Iu (𝓡 4) ∞ W)
    (post : ∀ (r : axisBox a₀ δ) (hr : originalBoxPos r ∈ U),
      (W ⟨originalBoxPos r,hr⟩).val =
        uniformizingMap S.completion n (S.atlas.charts s).chart (originalBoxPos r))
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : z.val = originalBoxPos q) (v : TangentSpace Iu (⟨originalBoxPos q,hq⟩ : U)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let y := (⟨originalBoxPos q,hq⟩ : U)
    let j := (Subtype.val : U → Model 4)
    let w := NormedSpace.fromTangentSpace (𝕜:=ℝ) z.val (mfderiv Iu Iu j y v)
    mfderiv Iu (𝓡 4) W y v = coverTangent n (S.atlas.charts s).chart z w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro y j w
  let C := (S.atlas.charts s).chart
  let f := uniformizingMap S.completion n C
  let i := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk)
  let R := Set.range (originalBoxPos (a:=a₀) (R:=δ))
  have hR := (original786_fullBox_openEmbedding a₀ δ).isOpen_range
  have hn : j ⁻¹' R ∈ 𝓝 y := (hR.preimage continuous_subtype_val).mem_nhds ⟨q,rfl⟩
  have he : i ∘ W =ᶠ[𝓝 y] f ∘ j := by
    filter_upwards [hn] with t ht
    obtain ⟨r,er⟩ := ht
    have h : originalBoxPos r ∈ U := er.symm ▸ t.property
    have hr : (⟨originalBoxPos r,h⟩ : U) = t := Subtype.ext er
    rw [← hr]
    exact post r h
  have hmj : ContMDiff Iu Iu ∞ j := contMDiff_subtype_val (U:=U)
  have hmi : ContMDiff (𝓡 4) (𝓡 4) ∞ i := contMDiff_subtype_val (U:=S.completion.complementOpen)
  have hmf : ContMDiffAt Iu (𝓡 4) ∞ f (j y) := by
    apply contMDiffAt_subtype_iff.mp
    exact ((hmi.comp hW) y).congr_of_eventuallyEq he.symm
  have eD := Filter.EventuallyEq.mfderiv_eq (I:=Iu) (I':=(𝓡 4)) he
  have eVal : (W y).val = f z.val := by simpa [f,C, hz] using post q hq
  have ePoint : W y = coverPoint n C z := Subtype.ext eVal
  have eL := mfderiv_comp y ((hmi (W y)).mdifferentiableAt (by simp))
    ((hW y).mdifferentiableAt (by simp))
  have eR := mfderiv_comp y (hmf.mdifferentiableAt (by simp))
    ((hmj y).mdifferentiableAt (by simp))
  have E : (mfderiv (𝓡 4) (𝓡 4) i (W y)) (mfderiv Iu (𝓡 4) W y v) =
      (mfderiv Iu (𝓡 4) f z.val) (mfderiv Iu Iu j y v) := by
    have eD' : mfderiv Iu (𝓡 4) (i ∘ W) y = mfderiv Iu (𝓡 4) (f ∘ j) y := eD
    rw [eL,eR] at eD'
    have ef : j y = z.val := hz.symm
    rw [← ef]
    exact congrArg (fun D : TangentSpace Iu y →L[ℝ] TangentSpace (𝓡 4) (i (W y)) => D v) eD'
  calc
    _ = ASDGeometry.inclusionDerivativeInverse S.completion (W y)
      ((mfderiv (𝓡 4) (𝓡 4) i (W y)) (mfderiv Iu (𝓡 4) W y v)) :=
        (gg31CurrentInclusionInverse_cancel x d S (W y) (mfderiv Iu (𝓡 4) W y v)).symm
    _ = _ := by
      rw [E,ePoint]
      rfl

#check originalEndTangentCoefficient
#print originalEndTangentCoefficient
#print axioms originalGG07IncomingSelected_coverTangent

/- The exact original selected end coefficient of the retained frame uses
the same true W derivative as the CP024 cap gauge. -/
theorem originalGG07IncomingSelected_endCoefficient
    (s : Completion.Surface d.disk) (a₀ : axisPlane) (δ : ℝ)
    (q : axisBox a₀ δ) (U : TopologicalSpace.Opens (Model 4))
    (hq : originalBoxPos q ∈ U) (W : U → ASDGeometry.Complement S.completion)
    (hW : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff Iu (𝓡 4) ∞ W)
    (post : ∀ (r : axisBox a₀ δ) (hr : originalBoxPos r ∈ U),
      (W ⟨originalBoxPos r,hr⟩).val =
        uniformizingMap S.completion n (S.atlas.charts s).chart (originalBoxPos r))
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : z.val = originalBoxPos q)
    (hend : (W ⟨originalBoxPos q,hq⟩).val ∈ actualEndOpen S.completion false)
    (anchor : physicalEndOpen S.completion false)
    (v : TangentSpace Iu (⟨originalBoxPos q,hq⟩ : U)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let y := (⟨originalBoxPos q,hq⟩ : U)
    let j := (Subtype.val : U → Model 4)
    let w := NormedSpace.fromTangentSpace (𝕜:=ℝ) z.val (mfderiv Iu Iu j y v)
    let B := endBoundary S.completion false anchor
    let X := mfderiv Iu (𝓡 3) (B ∘ W) y v
    originalEndTangentCoefficient S s false anchor z w =
      actualEndModelCoefficient ⟨(S.boundary false).val (B (W y)) X,
        (S.boundary false).property.1 (B (W y)) X⟩ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro y j w B X
  let C := (S.atlas.charts s).chart
  have hp : W y = coverPoint n C z := by
    apply Subtype.ext
    change (W y).val = uniformizingMap S.completion n C z.val
    rw [hz]
    exact post q hq
  have ht : mfderiv Iu (𝓡 4) W y v = coverTangent n C z w :=
    originalGG07IncomingSelected_coverTangent x d S s a₀ δ q U hq W hW post z hz v
  have hb := (endBoundary_contMDiffAt S.completion false anchor (W y) hend).mdifferentiableAt (by simp)
  have hW' := (hW y).mdifferentiableAt (by simp)
  have hc : X = (mfderiv (𝓡 4) (𝓡 3) B (W y)) (mfderiv Iu (𝓡 4) W y v) :=
    mfderiv_comp_apply_of_eq y hb hW' rfl v
  unfold originalEndTangentCoefficient
  apply congrArg actualEndModelCoefficient
  apply Subtype.ext
  change (S.boundary false).val (B (coverPoint n C z))
    (mfderiv (𝓡 4) (𝓡 3) B (coverPoint n C z) (coverTangent n C z w)) =
    (S.boundary false).val (B (W y)) X
  rw [← hp]
  calc
    _ = (S.boundary false).val (B (W y))
        (mfderiv (𝓡 4) (𝓡 3) B (W y) (mfderiv Iu (𝓡 4) W y v)) :=
      congrArg (fun Y : TangentSpace (𝓡 4) (W y) =>
        (S.boundary false).val (B (W y)) (mfderiv (𝓡 4) (𝓡 3) B (W y) Y)) ht.symm
    _ = _ := congrArg (fun Z : TangentSpace (𝓡 3) (B (W y)) =>
        (S.boundary false).val (B (W y)) Z) hc.symm

#print axioms originalGG07IncomingSelected_endCoefficient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
