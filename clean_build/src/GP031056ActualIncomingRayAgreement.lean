import GP031056ActualSigmaIncomingChain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2

theorem angleDisk_d (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ×ℝ) :
    mfderiv J I2 (angleDisk x d) p v = planeOfXY (mfderiv J RP (diskXY x d) p v) := by
  have h : ContMDiff J RP ∞ (diskXY x d) := by
    have e : diskXY x d = ordinaryPolarXY (capAttachmentWidth x d) ∘ pairClock x d :=
      funext (fun q => incomingDiskSeam_cartesian x d q.1 q.2)
    rw [e]; intro q; exact ((ordinaryPolarXY_smooth _).contMDiff.comp (pairClock_model x d q).1) q
  have e : (mfderiv J I2 (Subtype.val ∘ angleDisk x d) p : (ℝ×ℝ) →L[ℝ] V2) =
      mfderiv J I2 (planeOfXY ∘ diskXY x d) p := by rw [angleDisk_val]
  rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) _).mdifferentiableAt (by simp)) ((angleDisk_smooth x d _).mdifferentiableAt (by simp)),
    openModelInclusion_mfderiv_eq_id,mfderiv_comp p ((planeOfXY.contMDiff (n:=∞) _).mdifferentiableAt (by simp)) ((h _).mdifferentiableAt (by simp))] at e
  have hL : mfderiv RP I2 planeOfXY (diskXY x d p) = planeOfXY := mfderiv_eq_fderiv.trans planeOfXY.fderiv
  rw [hL] at e
  exact congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) e
theorem angleRet_d (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ×ℝ) :
    letI := G.surfaceCharts
    mfderiv J I2 (angleRet x d G) p v = mfderiv J I2 (incomingRetainedAngleParam x d G) p v := by
  let := G.surfaceCharts; let := G.surfaceManifold
  change _ = mfderiv J I2 (Subtype.val ∘ angleRet x d G) p v
  rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) _).mdifferentiableAt (by simp)) ((angleRet_smooth x d G _).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
  rfl
def inNativeRay (z : physicalIncomingDisk) (w : SigmaFrame) : Prop :=
  let := originalSigmaChartedSpace x d G
  ∃ v : SigmaFrame, (∀ i, mfderiv I2 I2 (incomingDiskInDivisor x d G) z (v i) = w i) ∧
    0 < cartesianArea (fun i => ((v i) 0,(v i) 1))
def retNativeRay (z : originalSurfacePortion x d G) (w : SigmaFrame) : Prop :=
  let := originalSigmaChartedSpace x d G; let := G.surfaceCharts
  ∃ v : SigmaFrame, (∀ i, mfderiv I2 I2 (retainedInDivisor x d G) z (v i) = w i) ∧
    0 < G.surfaceOrientation.topForm z.val v
theorem nativeIncomingAgreement (P : GP01Data x d G) (u : IncomingSurfaceParam x d) (w : SigmaFrame) :
    inNativeRay x d G (incomingDiskSeamPt x d u) w ↔ retNativeRay x d G (incomingOriginalSurfaceSeamPt x d G u) w := by
  obtain ⟨c,t⟩ := u
  obtain ⟨a,rfl⟩ := Circle.exp_surjective c
  let p : ℝ × capAttachmentTimeOpen x d := (a,t)
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G
  let := originalSigmaIsManifold x d G P
  have e := angleSigma_chain x d G P p
  obtain ⟨k,hk,eq⟩ := incomingAllFrameOrientation x d G p
  obtain ⟨s1,s2⟩ := incomingAngleOnto x d G p
  constructor
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => s1 ((v i) 0,(v i) 1)
    have hd (i : Fin 2) : mfderiv J I2 (angleDisk x d) p (z i) = v i := by
      rw [angleDisk_d,hz]; change (planeOfXY ((v i) 0,(v i) 1) : V2) = v i; ext j; fin_cases j <;> rfl
    refine ⟨fun i => mfderiv J I2 (angleRet x d G) p (z i),fun i => (e (z i)).symm.trans (by rw [hd];exact hv i),?_⟩
    have hh := eq z
    simp_rw [hz] at hh
    simp_rw [angleRet_d]
    exact (mul_pos_iff_of_pos_left hk).mp (hh ▸ hpos)
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => s2 (v i)
    have hr (i : Fin 2) : mfderiv J I2 (angleRet x d G) p (z i) = v i := (angleRet_d x d G p (z i)).trans (hz i)
    refine ⟨fun i => mfderiv J I2 (angleDisk x d) p (z i),fun i => (e (z i)).trans (by rw [hr];exact hv i),?_⟩
    simp_rw [angleDisk_d]
    change 0 < cartesianArea (fun i => mfderiv J RP (diskXY x d) p (z i))
    have hh := eq z
    simp_rw [hz] at hh
    rw [hh]; exact mul_pos hk hpos
#print axioms nativeIncomingAgreement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
