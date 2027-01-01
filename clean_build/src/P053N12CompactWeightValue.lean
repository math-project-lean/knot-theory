import P053N12CompactWeightLocal
import P053N12OriginalFullBaseWeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! The actual compact logarithmic blend on the original two-cap quotient.
The two summands are literal extension-by-zero along its two original open
inclusions. The cap scalar parameter is an intermediate construction port;
the final N01 producer supplies it from the signed original cap weights. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open GG39bOriginalNative

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "C" => ActualTwoCapAttachment x d S.completion
local notation "R" => capAttachmentOriginalPiece x d S.completion
local notation "L" => actualTwoCapPieces x d
local notation "right" => copy x d n S
local notation "left" => leftInclusion (actualTwoCapOverlap x d S.completion)
local notation "theta" => (compactCutoff x d n S hn anchor B).scalar

def retainedLogTerm : C → ℝ :=
  Function.extend right
    (fun p : R => theta (right p) * Real.log ((originalBaseWeight S hphi).val p.val)) 0

def capLogTerm (c : L → ℝ) : C → ℝ :=
  Function.extend left (fun p : L => (1-theta (left p))*Real.log (c p)) 0

def compactValue (c : L → ℝ) (p : C) : ℝ :=
  Real.exp (retainedLogTerm x d n S hn anchor B hphi p + capLogTerm x d n S hn anchor B c p)

theorem compactValue_positive (c : L → ℝ) (p : C) :
    0 < compactValue x d n S hn anchor B hphi c p := Real.exp_pos _

theorem retainedLogTerm_right (p : R) :
    retainedLogTerm x d n S hn anchor B hphi (right p) =
      theta (right p)*Real.log ((originalBaseWeight S hphi).val p.val) :=
  (copy_isOpenEmbedding x d n S).injective.extend_apply _ _ p

theorem capLogTerm_left (c : L → ℝ) (p : L) :
    capLogTerm x d n S hn anchor B c (left p) =
      (1-theta (left p))*Real.log (c p) :=
  (leftInclusion_injective (actualTwoCapOverlap x d S.completion)).extend_apply _ _ p

theorem retainedLogTerm_zero (p : C) (hp : theta p=0) :
    retainedLogTerm x d n S hn anchor B hphi p=0 := by
  classical
  by_cases h : ∃q : R, right q=p
  · obtain ⟨q,rfl⟩ := h
    rw [retainedLogTerm_right,hp,zero_mul]
  · exact Function.extend_apply' (f:=right) _ _ p h

theorem capLogTerm_zero (c : L → ℝ) (p : C) (hp : theta p=1) :
    capLogTerm x d n S hn anchor B c p=0 := by
  classical
  by_cases h : ∃q : L, left q=p
  · obtain ⟨q,rfl⟩ := h
    rw [capLogTerm_left,hp,sub_self,zero_mul]
  · exact Function.extend_apply' (f:=left) _ _ p h

theorem compactValue_right_of_one (c : L → ℝ) (p : R) (hp : theta (right p)=1) :
    compactValue x d n S hn anchor B hphi c (right p)=
      (originalBaseWeight S hphi).val p.val := by
  rw [compactValue,retainedLogTerm_right,capLogTerm_zero x d n S hn anchor B c _ hp,
    hp,one_mul,add_zero,Real.exp_log ((originalBaseWeight S hphi).pos p.val)]

theorem compactValue_original_low (c : L → ℝ) (p : R)
    (hp : KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p.val ≤
      (compactLevels x d n S hn anchor B).low) :
    compactValue x d n S hn anchor B hphi c (right p)=
      (originalBaseWeight S hphi).val p.val := by
  apply compactValue_right_of_one
  exact (compactCutoff x d n S hn anchor B).one_nhds.self_of_nhdsSet _ ⟨p,hp,rfl⟩

theorem compactValue_left_of_zero (c : L → ℝ) (hc : ∀p,0<c p)
    (p : L) (hp : theta (left p)=0) :
    compactValue x d n S hn anchor B hphi c (left p)=c p := by
  rw [compactValue,retainedLogTerm_zero x d n S hn anchor B hphi _ hp,
    capLogTerm_left,hp,sub_zero,one_mul,zero_add,Real.exp_log (hc p)]

theorem compactValue_overlap_of_equal (c : L → ℝ) (p : R) (q : L)
    (he : left q=right p)
    (hw : c q=(originalBaseWeight S hphi).val p.val) :
    compactValue x d n S hn anchor B hphi c (right p)=
      (originalBaseWeight S hphi).val p.val := by
  rw [compactValue,retainedLogTerm_right,←he,capLogTerm_left,hw]
  rw [show theta (left q)*Real.log ((originalBaseWeight S hphi).val p.val)+
      (1-theta (left q))*Real.log ((originalBaseWeight S hphi).val p.val)=
      Real.log ((originalBaseWeight S hphi).val p.val) by ring]
  exact Real.exp_log ((originalBaseWeight S hphi).pos p.val)

#print axioms compactValue
#print axioms compactValue_original_low
#print axioms compactValue_left_of_zero
#print axioms compactValue_overlap_of_equal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
