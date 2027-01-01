import GP031056AngleClockModelReadbackV2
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
def diskXY (p : ℝ × capAttachmentTimeOpen x d) : ℝ × ℝ :=
  let z := (incomingDiskSeamPt x d (Circle.exp p.1,p.2)).val
  (z 0,z 1)
def ordinaryPolarXY (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := diskSeamCartesian b p.1 p.2
theorem ordinaryPolarXY_smooth (b : ℝ) : ContDiff ℝ ∞ (ordinaryPolarXY b) := by
  unfold ordinaryPolarXY diskSeamCartesian; fun_prop
theorem polarTimeDir (b a t : ℝ) :
    fderiv ℝ (ordinaryPolarXY b) (a,t) (0,1) = deriv (fun s => diskSeamCartesian b a (t+s)) 0 := by
  let c : ℝ → ℝ × ℝ := fun s => (a,t+s)
  have h : HasDerivAt c (0,1) 0 := (hasDerivAt_const _ a).prodMk ((hasDerivAt_id (0:ℝ)).const_add t)
  have hd := ((ordinaryPolarXY_smooth b).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 h
  simpa [c,Function.comp_def,ordinaryPolarXY] using hd.deriv.symm
theorem polarNegAngleDir (b a t : ℝ) :
    fderiv ℝ (ordinaryPolarXY b) (a,t) (-1,0) = deriv (fun s => diskSeamCartesian b (a-s) t) 0 := by
  let c : ℝ → ℝ × ℝ := fun s => (a-s,t)
  have h : HasDerivAt c (-1,0) 0 := ((hasDerivAt_id (0:ℝ)).const_sub a).prodMk (hasDerivAt_const _ t)
  have hd := ((ordinaryPolarXY_smooth b).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 h
  simpa [c,Function.comp_def,ordinaryPolarXY] using hd.deriv.symm
theorem diskXY_mfderiv (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ × ℝ) :
    mfderiv J RP (diskXY x d) p v = fderiv ℝ (ordinaryPolarXY (capAttachmentWidth x d)) (p.1,p.2.val) v := by
  let A := ordinaryPolarXY (capAttachmentWidth x d)
  let j := pairClock x d
  have e : diskXY x d = A ∘ j := funext (fun q => incomingDiskSeam_cartesian x d q.1 q.2)
  have hj := pairClock_model x d p
  have ha : ContMDiff RP RP ∞ A := (ordinaryPolarXY_smooth _).contMDiff
  rw [e,mfderiv_comp p ((ha _).mdifferentiableAt (by simp)) ((hj.1 p).mdifferentiableAt (by simp))]
  change mfderiv RP RP A (j p) (mfderiv J RP (pairClock x d) p v) = _
  rw [hj.2 v]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v)
    (show mfderiv RP RP A (j p) = fderiv ℝ A (j p) from mfderiv_eq_fderiv)
theorem diskXY_originalFrame_positive (p : ℝ × capAttachmentTimeOpen x d) :
    let L := mfderiv J RP (diskXY x d) p
    0 < (L (0,1)).1 * (L (-1,0)).2 - (L (-1,0)).1 * (L (0,1)).2 := by
  dsimp only
  rw [diskXY_mfderiv,diskXY_mfderiv,polarTimeDir,polarNegAngleDir]
  exact incomingDiskSeam_orientation x d p.1 p.2
#print axioms diskXY_mfderiv
#print axioms diskXY_originalFrame_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
