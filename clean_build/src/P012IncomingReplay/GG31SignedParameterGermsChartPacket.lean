/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedNativeReadbackChartPacket
import P012IncomingReplay.GG31IncomingSelectedNativeCurrent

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
local instance p012_GG31SignedParameterGermsChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedParameterGermsChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedParameterGermsChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedParameterGermsChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedParameterGermsChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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

local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "Codec" => (KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative × capAttachmentTimeOpen x d)

private theorem gg31CurrentSelectedRoot_radius (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) :
    ‖(incoming773RegularLift x d n z hz).val.val‖ =
      1 - z.val.1.2.val / (2 * capAttachmentWidth x d) := by
  let q := incoming773RegularLift x d n z hz
  let b := capAttachmentWidth x d
  let r : ℝ := 1 - z.val.1.2.val / (2 * b)
  have hr : 0 < r :=
    lt_trans (by norm_num) (incomingRadiusClock b (capAttachmentWidth_pos x d) z.val.1.2).property.1
  have hcover : incomingNativeCover n q.val.val = (incomingAttachmentCapPoint x d z.val.1).val := by
    rw [← actualIncomingNativeCapProjection_value n q]
    exact congrArg Subtype.val (incoming773RegularLift_projection x d n z hz)
  change ‖q.val.val‖ = r
  rw [← incomingNativeCover_norm n q.val.val,hcover]
  change ‖(incomingCapPoint b (capAttachmentWidth_pos x d) z.val.1).val‖ = r
  rw [incomingCapPoint_value,norm_smul,Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp z.val.1.1.property,mul_one]

private theorem gg31CurrentSelectedRoot_sameQ (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) :
    incomingAttachmentComplementPoint x d (incomingRadialProjection (incoming773RegularLift x d n z hz), z.val.1.2) =
      incoming773RegularLift x d n z hz := by
  let q := incoming773RegularLift x d n z hz
  let b := capAttachmentWidth x d
  let r : ℝ := 1 - z.val.1.2.val / (2 * b)
  have hqnorm : ‖q.val.val‖ = r := gg31CurrentSelectedRoot_radius x d n z hz
  apply Subtype.ext
  apply Subtype.ext
  change (incomingComplementCollarPoint b (capAttachmentWidth_pos x d)
    (incomingRadialProjection q,z.val.1.2)).val.val = q.val.val
  rw [incomingComplementCollarPoint_value]
  change r • ((incomingRadialProjection q).val : E4) = q.val.val
  rw [incomingRadialProjection_value,smul_smul,← hqnorm,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (incomingComplement_value_ne_zero q)),one_smul]

/- The same literal current GG07 native root and original radial/clock parameter,
on an actual open neighborhood of every true regular selected point. -/
def OriginalGG07IncomingParameterGermsWithD5DeckChartPacket
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n)) : Prop :=
  0 < δ ∧
    (∃ hn : 0<n, KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S p a δ L ∧
    IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)) ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
      (∀ q : axisBox a ρ, originalBoxPos (full778_shrink hρ q) ∈
        uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    ∀ q₀ : axisBox a δ, (L q₀).val.2 ≠ 0 →
    ∃ U : TopologicalSpace.Opens (Model 4), originalBoxPos q₀ ∈ U ∧
      ∃ P : U → Codec, ContMDiff 𝓘(ℝ,Model 4) Ip ∞ P ∧
        ∀ (q : axisBox a δ) (h : originalBoxPos q ∈ U),
          ∃ r : (L q).val.2 ≠ 0,
            P ⟨originalBoxPos q,h⟩ = (incomingRadialProjection (incoming773RegularLift x d n (L q) r), (L q).val.1.2) ∧
            (incomingAttachmentComplementPoint x d (P ⟨originalBoxPos q,h⟩)).val =
              incoming773LiftPoint x d n (L q) ∧
            (actualIncomingOverlap x d S.completion
              (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d
                (P ⟨originalBoxPos q,h⟩))).val).val =
              uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)

theorem originalGG07IncomingParameterGerms_of_nativeReadbackWithD5DeckChartPacket
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingNativeReadbackWithD5DeckChartPacket x d n S p a δ L) :
    OriginalGG07IncomingParameterGermsWithD5DeckChartPacket x d n S p a δ L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨hδ,keepDeck,hop,post,ρ,hρ,hρδ,hsupport,charts⟩ := D
  refine ⟨hδ,keepDeck,charts,hop,post,ρ,hρ,hρδ,hsupport,?_⟩
  intro q₀ hq₀
  obtain ⟨V,hV,hCenter,F,hSmooth,readback,_clock⟩ := charts q₀
  let R := Set.range (originalBoxPos (a:=a) (R:=δ))
  have hR : IsOpen R := (original786_fullBox_openEmbedding a δ).isOpen_range
  let W := (V ∩ R) ∩ F ⁻¹' (incomingComplementOpen : Set incomingCapBall)
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    have hz' : z ∈ (V ∩ R) ∩ F ⁻¹' (incomingComplementOpen : Set incomingCapBall) := hz
    have hcz : ContinuousAt F z := hSmooth.continuousOn.continuousAt (hV.mem_nhds hz'.1.1)
    exact inter_mem ((hV.inter hR).mem_nhds hz'.1)
      (hcz.preimage_mem_nhds (incomingComplementOpen.isOpen.mem_nhds hz'.2))
  let U : TopologicalSpace.Opens (Model 4) := ⟨W,hW⟩
  have hStart : originalBoxPos q₀ ∈ U := by
    refine ⟨⟨hCenter,⟨q₀,rfl⟩⟩,?_⟩
    change F (originalBoxPos q₀) ∈ incomingComplementOpen
    rw [readback q₀]
    exact (incoming773RegularLift x d n (L q₀) hq₀).property
  have hRegular (q : axisBox a δ) (hq : originalBoxPos q ∈ U) :
      (L q).val.2 ≠ 0 := by
    intro zero
    have hcap : incoming773LiftPoint x d n (L q) ∈ incomingComplementOpen := by
      rw [← readback q]
      exact hq.2
    have heq : incomingNormalCoordinate (incoming773LiftPoint x d n (L q)).val = 0 := by
      rw [incoming773LiftPoint_normal,zero,map_zero]
    exact hcap ((incomingNormalCoordinate_zero_iff _).mp heq)
  let Qreg : U → incomingComplementOpen := fun y => ⟨F y.val,y.property.2⟩
  have hQreg (q : axisBox a δ) (hq : originalBoxPos q ∈ U) :
      Qreg ⟨originalBoxPos q,hq⟩ = incoming773RegularLift x d n (L q) (hRegular q hq) :=
    Subtype.ext (readback q)
  have hUval : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ (fun y : U => y.val) :=
    contMDiff_subtype_val (U := U)
  have hQ : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ Qreg := by
    apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
    intro y
    exact (hSmooth.contMDiffAt (hV.mem_nhds y.property.1.1)).comp y (hUval y)
  let b := capAttachmentWidth x d
  have hb : 0 < b := capAttachmentWidth_pos x d
  have hann (y : U) : ‖(Qreg y).val.val‖ ∈ Ioo (1/2 : ℝ) 1 := by
    obtain ⟨q,e⟩ := y.property.1.2
    have hy : originalBoxPos q ∈ U := e.symm ▸ y.property
    have ey : (⟨originalBoxPos q,hy⟩ : U) = y := Subtype.ext e
    rw [← ey,hQreg q hy,gg31CurrentSelectedRoot_radius]
    exact (incomingRadiusClock b hb (L q).val.1.2).property
  let C (y : U) : capAttachmentTimeOpen x d :=
    ⟨2*b*(1-‖(Qreg y).val.val‖), by
      have h := hann y
      change 0 < 2*b*(1-‖(Qreg y).val.val‖) ∧ 2*b*(1-‖(Qreg y).val.val‖) < b
      exact ⟨mul_pos (mul_pos (by norm_num) hb) (sub_pos.mpr h.2),
        by nlinarith [mul_pos hb (sub_pos.mpr h.1)]⟩⟩
  let P (y : U) : Codec := (incomingRadialProjection (Qreg y), C y)
  have hp : ContMDiff 𝓘(ℝ,Model 4) (𝓡 3) ∞ (fun y : U => incomingRadialProjection (Qreg y)) :=
    incomingRadialProjection_smooth.comp hQ
  have hv : ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ (fun y : U => (Qreg y).val.val) :=
    incomingComplement_value_smooth.comp hQ
  have hvn : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ (fun y : U => ‖(Qreg y).val.val‖) :=
    contMDiff_norm_of_ne_zero hv (fun y => incomingComplement_value_ne_zero (Qreg y))
  have hc : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ C := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    exact (contMDiff_const (c := 2*b)).mul ((contMDiff_const (c := (1 : ℝ))).sub hvn)
  refine ⟨U,hStart,P,hp.prodMk hc,?_⟩
  intro q hq
  have eqC : C ⟨originalBoxPos q,hq⟩ = (L q).val.1.2 := by
    apply Subtype.ext
    change 2*b*(1-‖(Qreg ⟨originalBoxPos q,hq⟩).val.val‖) = (L q).val.1.2.val
    rw [hQreg q hq,gg31CurrentSelectedRoot_radius]
    dsimp [b]
    field_simp [(capAttachmentWidth_pos x d).ne'] <;> ring
  have eqP : P ⟨originalBoxPos q,hq⟩ =
      (incomingRadialProjection (incoming773RegularLift x d n (L q) (hRegular q hq)), (L q).val.1.2) := by
    apply Prod.ext
    · exact congrArg incomingRadialProjection (hQreg q hq)
    · exact eqC
  have sameQ : incomingAttachmentComplementPoint x d (P ⟨originalBoxPos q,hq⟩) =
      incoming773RegularLift x d n (L q) (hRegular q hq) :=
    (congrArg (incomingAttachmentComplementPoint x d) eqP).trans
      (gg31CurrentSelectedRoot_sameQ x d n (L q) (hRegular q hq))
  refine ⟨hRegular q hq,eqP,congrArg (fun q : incomingComplementOpen => q.val) sameQ,?_⟩
  calc
    _ = (incomingAttachmentOriginalPoint x d S.completion (L q).val.1).val := by
      rw [sameQ,incoming773RegularLift_projection,actualIncomingOverlap_on]
    _ = _ := post q

#print axioms originalGG07IncomingParameterGerms_of_nativeReadbackWithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
