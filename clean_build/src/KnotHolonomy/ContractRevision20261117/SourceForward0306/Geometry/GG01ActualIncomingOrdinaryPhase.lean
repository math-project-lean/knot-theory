import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingPhysicalPhase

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
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Topology.CircleFundamentalGroup
open GG20
open SourceNativeProductAngleCover
def ordinaryDiskComplex (M : ℝ) : C(puncturedNativeDisk M,PuncturedNormal) :=
  ⟨fun v=>⟨complexToNative.symm v.val,fun e=>v.property.1 (complexToNative.symm.injective
    (e.trans (map_zero complexToNative.symm).symm))⟩,(complexToNative.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
def ordinaryDiskPhase (M : ℝ) := normalPhase.comp (ordinaryDiskComplex M)
def incomingNormalBound := ‖unknotNormalReadout‖+1
theorem incomingSpatialDiskMap {a : axisPlane} {R : ℝ} (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (surf : ∀ q,originalCollarAmbient x d S.completion false (k q)∈range (Completion.surfaceMap d.disk) ↔ q.2.val=0) :
    ∃ Q : C(punctBox (a:=a) (R:=R),Complement unknotRepresentative),
    ∃ h : C(punctBox (a:=a) (R:=R),puncturedNativeDisk incomingNormalBound),
    (∀ q,(Q q).val=(k (incDiskBox q)).1 ∧ (h q).val=unknotNormalReadout (incomingCapAmbient x d (k (incDiskBox q)))) ∧
    (ordinaryDiskPhase incomingNormalBound).comp h=incomingSpatialPhase.comp Q := by
  let M := incomingNormalBound
  have ci : Continuous (incDiskBox (a:=a) (R:=R)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let K (q : punctBox (a:=a) (R:=R)) := k (incDiskBox q)
  have ck : Continuous K := k.continuous.comp ci
  have off (q) : (K q).1∉range unknotRepresentative := by
    intro e
    have hh := (incomingCapPoint_divisor_iff (capAttachmentWidth x d) (capAttachmentWidth_pos x d) (K q)).mpr e
    exact q.2.property.1 ((surf _).mp ((actualIncomingAttachment_divisor_iff x d S.completion (K q)).mp hh))
  let Q : C(punctBox (a:=a) (R:=R),Complement unknotRepresentative) := ⟨fun q=>⟨(K q).1,off q⟩,(continuous_fst.comp ck).subtype_mk _⟩
  let H (q : punctBox (a:=a) (R:=R)) := unknotNormalReadout (incomingCapAmbient x d (K q))
  have hc : Continuous H := unknotNormalReadout.continuous.comp ((incomingCap_embedding x d).continuous.comp ck)
  let c (q : punctBox (a:=a) (R:=R)) := 1-(K q).2.val/(2*capAttachmentWidth x d)
  have cp (q) : 0<c q := lt_trans (by norm_num) ((incomingRadiusClock _ (capAttachmentWidth_pos x d) (K q).2).property.1)
  have hq (q) : H q=c q • unknotNormalReadout (Q q).val.val := by
    change unknotNormalReadout (incomingCapPoint _ _ _).val=_
    rw [incomingCapPoint_value,map_smul]; rfl
  have ok (q) : H q∈puncturedNativeDisk M := by
    refine ⟨?_,?_⟩
    · rw [hq]; exact smul_ne_zero (cp q).ne' (unknotNormalReadout_complement_ne_zero _)
    · have hb : ‖incomingCapAmbient x d (K q)‖<1 := by
        have hh := (incomingAttachmentCapPoint x d (K q)).property
        change _∈Metric.ball (0:E4) 1 at hh
        simpa only [incomingCapAmbient,Metric.mem_ball,dist_zero_right] using hh
      have e := unknotNormalReadout.le_opNorm (incomingCapAmbient x d (K q))
      have f := mul_le_mul_of_nonneg_left hb.le (norm_nonneg unknotNormalReadout)
      change ‖unknotNormalReadout (incomingCapAmbient x d (K q))‖< ‖unknotNormalReadout‖+1
      linarith
  let h : C(punctBox (a:=a) (R:=R),puncturedNativeDisk M) := ⟨fun q=>⟨H q,ok q⟩,hc.subtype_mk _⟩
  refine ⟨Q,h,fun _=>⟨rfl,rfl⟩,?_⟩
  apply ContinuousMap.ext; intro q; apply Subtype.ext
  let z := complexToNative.symm (unknotNormalReadout (Q q).val.val)
  change complexToNative.symm (H q) / (‖complexToNative.symm (H q)‖:ℂ)=z/(‖z‖:ℂ)
  rw [hq,map_smul]; change (c q • z)/(‖c q • z‖:ℂ)=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cp q),Complex.real_smul,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast (cp q).ne')
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingSpatialDiskMap
