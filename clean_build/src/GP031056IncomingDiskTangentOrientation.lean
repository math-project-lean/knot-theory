import GP031055ActualRayDescent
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
def diskSeamCartesian (b a t : ℝ) : ℝ × ℝ := ((1-t/(2*b))*Real.cos a,(1-t/(2*b))*Real.sin a)
theorem incomingDiskSeam_cartesian (a : ℝ) (t : capAttachmentTimeOpen x d) :
    let z := (incomingDiskSeamPt x d (Circle.exp a,t)).val
    (z 0,z 1) = diskSeamCartesian (capAttachmentWidth x d) a t.val := by
  have he := congrArg Subtype.val (incomingDiskSeam_raw x d (Circle.exp a,t))
  change physicalPlaneIn (incomingDiskSeamPt x d (Circle.exp a,t)).val =
    (incomingCapPoint _ _ (incomingKnotParam x d (Circle.exp a,t))).val at he
  rw [incomingCapPoint_value] at he
  have e₀ := congrArg (fun q : V4 => q 0) he
  have e₁ := congrArg (fun q : V4 => q 1) he
  change ((incomingDiskSeamPt x d (Circle.exp a,t)).val 0,(incomingDiskSeamPt x d (Circle.exp a,t)).val 1) = _
  apply Prod.ext
  · simpa [diskSeamCartesian,physicalPlaneIn,incomingKnotParam,unknotRepresentative,TauCeti.coe_unknot_apply,
      Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using e₀
  · simpa [diskSeamCartesian,physicalPlaneIn,incomingKnotParam,unknotRepresentative,TauCeti.coe_unknot_apply,
      Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using e₁
theorem incomingDiskSeam_time_velocity (b a t : ℝ) :
    HasDerivAt (fun s : ℝ => diskSeamCartesian b a (t+s))
      (-(1/(2*b))*Real.cos a,-(1/(2*b))*Real.sin a) 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).const_add t).div_const (2*b)).const_sub 1
  simpa [diskSeamCartesian] using (h.mul_const (Real.cos a)).prodMk (h.mul_const (Real.sin a))
theorem incomingDiskSeam_neg_angle_velocity (b a t : ℝ) :
    HasDerivAt (fun s : ℝ => diskSeamCartesian b (a-s) t)
      ((1-t/(2*b))*Real.sin a,-((1-t/(2*b))*Real.cos a)) 0 := by
  have h := (hasDerivAt_id (0:ℝ)).const_sub a
  simpa [diskSeamCartesian] using ((h.cos).const_mul (1-t/(2*b))).prodMk ((h.sin).const_mul (1-t/(2*b)))
theorem incomingDiskSeam_orientation (a : ℝ) (t : capAttachmentTimeOpen x d) :
    let b := capAttachmentWidth x d
    let T := deriv (fun s : ℝ => diskSeamCartesian b a (t.val+s)) 0
    let A := deriv (fun s : ℝ => diskSeamCartesian b (a-s) t.val) 0
    0 < T.1 * A.2 - A.1 * T.2 := by
  dsimp only
  rw [(incomingDiskSeam_time_velocity _ _ _).deriv,(incomingDiskSeam_neg_angle_velocity _ _ _).deriv]
  let b := capAttachmentWidth x d
  have hb : 0 < b := capAttachmentWidth_pos x d
  have hr : 0 < 1-t.val/(2*b) := lt_trans (by norm_num : (0:ℝ)<1/2) ((incomingRadiusClock b hb t).property.1)
  change 0 < (-(1/(2*b))*Real.cos a) * (-((1-t.val/(2*b))*Real.cos a)) - ((1-t.val/(2*b))*Real.sin a) * (-(1/(2*b))*Real.sin a)
  calc
    0 < (1/(2*b))*(1-t.val/(2*b)) := mul_pos (by positivity) hr
    _ = (1/(2*b))*(1-t.val/(2*b))*(Real.sin a ^ 2 + Real.cos a ^ 2) := by rw [Real.sin_sq_add_cos_sq,mul_one]
    _ = _ := by ring
#print axioms incomingDiskSeam_cartesian
#print axioms incomingDiskSeam_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
