import GP031056IncomingAngleOnto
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
def planeOfXY : (ℝ × ℝ) →L[ℝ] V2 := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 ![z.1,z.2]
    map_add' := fun u v => by ext i; fin_cases i <;> simp
    map_smul' := fun c u => by ext i; fin_cases i <;> simp }
def angleDisk (p : ℝ × capAttachmentTimeOpen x d) : physicalIncomingDisk :=
  incomingDiskSeamPt x d (Circle.exp p.1,p.2)
def angleRet (p : ℝ × capAttachmentTimeOpen x d) : originalSurfacePortion x d G :=
  incomingOriginalSurfaceSeamPt x d G (Circle.exp p.1,p.2)
theorem angleDisk_val : (Subtype.val ∘ angleDisk x d) = planeOfXY ∘ diskXY x d := by
  funext p; ext i; fin_cases i <;> rfl
theorem angleDisk_smooth : ContMDiff J I2 ∞ (angleDisk x d) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  rw [angleDisk_val]
  have h : ContMDiff J RP ∞ (diskXY x d) := by
    have e : diskXY x d = ordinaryPolarXY (capAttachmentWidth x d) ∘ pairClock x d :=
      funext (fun q => incomingDiskSeam_cartesian x d q.1 q.2)
    rw [e]; intro q; exact ((ordinaryPolarXY_smooth _).contMDiff.comp (pairClock_model x d q).1) q
  exact planeOfXY.contDiff.contMDiff.comp h
theorem angleRet_smooth : letI := G.surfaceCharts; ContMDiff J I2 ∞ (angleRet x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  exact (incomingRetainedSeam_smooth x d G).comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)
theorem angleSigma_chain (P : GP01Data x d G) (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts; let := originalSigmaChartedSpace x d G
    ∀ v : ℝ × ℝ,
    mfderiv I2 I2 (incomingDiskInDivisor x d G) (angleDisk x d p) (mfderiv J I2 (angleDisk x d) p v) =
    mfderiv I2 I2 (retainedInDivisor x d G) (angleRet x d G p) (mfderiv J I2 (angleRet x d G) p v) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have he : incomingDiskInDivisor x d G ∘ angleDisk x d = retainedInDivisor x d G ∘ angleRet x d G :=
    funext (fun q => incoming_exact_seam x d G (Circle.exp q.1,q.2))
  have e : (mfderiv J I2 (incomingDiskInDivisor x d G ∘ angleDisk x d) p : (ℝ×ℝ) →L[ℝ] V2) = mfderiv J I2 (retainedInDivisor x d G ∘ angleRet x d G) p := by rw [he]
  rw [mfderiv_comp p ((incomingInSigma_smooth x d G P _).mdifferentiableAt (by simp))
    ((angleDisk_smooth x d _).mdifferentiableAt (by simp)), mfderiv_comp p
    ((retainedInSigma_smooth x d G P _).mdifferentiableAt (by simp)) ((angleRet_smooth x d G _).mdifferentiableAt (by simp))] at e
  exact fun v => congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) e
#print axioms angleSigma_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
