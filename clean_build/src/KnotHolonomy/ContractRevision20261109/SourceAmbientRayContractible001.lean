import KnotHolonomy.ContractRevision20261109.SourceAmbientEquatorEquiv001
import Mathlib.Topology.Homotopy.Contractible

/-! Each actual opposite-ray complement is contractible. The contraction
and its nonzero-domain proof are explicit; no higher-homology vanishing
or local orientation value is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceAmbientRayContractible001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open SourceAmbientFourCover001 SourceAmbientEquatorEquiv001

theorem ambientSpatialLift_ne_zero_of_positive (a:ℝ) (w:E3) (h:0<a ∨ w≠0) :
    ambientSpatialLift (a,w)≠0 := by
  rcases h with h|h
  · intro he
    have hz:=congrArg (fun v:E4=>v 0) he
    exact h.ne' hz
  · exact ambientSpatialLift_ne_zero a w h

def ambientPositivePole : ambientPositiveOpen :=
  ⟨⟨ambientSpatialLift (1,0),ambientSpatialLift_ne_zero_of_positive 1 0 (Or.inl zero_lt_one)⟩,
    Or.inl zero_lt_one⟩

def ambientPositiveContractRaw (t:I) (p:ambientPositiveOpen) : E4 :=
  ambientSpatialLift ((1-(t:ℝ))+(t:ℝ)*p.val.val 0,
    (t:ℝ) • orientedSpatialPart p.val.val)

theorem ambientPositiveContract_condition (t:I) (p:ambientPositiveOpen) :
    0<(1-(t:ℝ))+(t:ℝ)*p.val.val 0 ∨ (t:ℝ) • orientedSpatialPart p.val.val≠0 := by
  by_cases ht:(t:ℝ)=0
  · left
    simp [ht]
  · have hp:0<(t:ℝ):=lt_of_le_of_ne t.property.1 (Ne.symm ht)
    rcases p.property with h|h
    · exact Or.inl (add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos hp h))
    · exact Or.inr (smul_ne_zero ht h)

theorem ambientPositiveContractRaw_ne_zero (t:I) (p:ambientPositiveOpen) :
    ambientPositiveContractRaw t p≠0 :=
  ambientSpatialLift_ne_zero_of_positive _ _ (ambientPositiveContract_condition t p)

theorem ambientPositiveContractRaw_mem (t:I) (p:ambientPositiveOpen) :
    (⟨ambientPositiveContractRaw t p,ambientPositiveContractRaw_ne_zero t p⟩:
      AmbientFourPuncture)∈ambientPositiveOpen := by
  change 0<ambientPositiveContractRaw t p 0 ∨ orientedSpatialPart (ambientPositiveContractRaw t p)≠0
  unfold ambientPositiveContractRaw
  rw [ambientSpatialLift_first,ambientSpatialLift_spatial]
  exact ambientPositiveContract_condition t p

theorem ambientPositiveContractRaw_continuous :
    Continuous (fun q:I×ambientPositiveOpen=>ambientPositiveContractRaw q.1 q.2) := by
  have ht:Continuous (fun q:I×ambientPositiveOpen=>(q.1:ℝ)):=
    continuous_subtype_val.comp continuous_fst
  have hv:Continuous (fun q:I×ambientPositiveOpen=>q.2.val.val):=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  exact ambientSpatialLift.continuous.comp
    (((continuous_const.sub ht).add (ht.mul ((EuclideanSpace.proj 0).continuous.comp hv))).prodMk
      (ht.smul (orientedSpatialPart.continuous.comp hv)))

def ambientPositiveContraction :
    (ContinuousMap.const ambientPositiveOpen ambientPositivePole).Homotopy
      (ContinuousMap.id ambientPositiveOpen) where
  toFun q:=⟨⟨ambientPositiveContractRaw q.1 q.2,ambientPositiveContractRaw_ne_zero q.1 q.2⟩,
    ambientPositiveContractRaw_mem q.1 q.2⟩
  continuous_toFun:=ambientPositiveContractRaw_continuous.subtype_mk _ |>.subtype_mk _
  map_zero_left p:=by
    apply Subtype.ext
    apply Subtype.ext
    change ambientSpatialLift ((1-(0:ℝ))+(0:ℝ)*p.val.val 0,
      (0:ℝ) • orientedSpatialPart p.val.val)=ambientSpatialLift (1,0)
    simp only [sub_zero,zero_mul,add_zero,zero_smul]
  map_one_left p:=by
    apply Subtype.ext
    apply Subtype.ext
    change ambientSpatialLift ((1-(1:ℝ))+(1:ℝ)*p.val.val 0,
      (1:ℝ) • orientedSpatialPart p.val.val)=p.val.val
    simpa only [sub_self,zero_add,one_mul,one_smul] using ambientSpatialLift_reconstruct p.val.val

theorem ambientPositive_contractible : ContractibleSpace ambientPositiveOpen := by
  refine ⟨⟨{
    toFun:=ContinuousMap.const _ ()
    invFun:=ContinuousMap.const _ ambientPositivePole
    left_inv:=⟨ambientPositiveContraction⟩
    right_inv:=?_ }⟩⟩
  convert ContinuousMap.Homotopic.refl (ContinuousMap.id Unit)
  apply ContinuousMap.ext
  intro u
  exact Subsingleton.elim _ _

theorem orientedSpatialPart_neg (v:E4) : orientedSpatialPart (-v)= -orientedSpatialPart v := by
  ext i
  fin_cases i <;> simp [orientedSpatialPart,PiLp.neg_apply]

def ambientNegativePositiveHomeomorph : ambientNegativeOpen ≃ₜ ambientPositiveOpen where
  toFun p:=⟨⟨-p.val.val,neg_ne_zero.mpr p.val.property⟩,by
    rcases p.property with h|h
    · exact Or.inl (neg_pos.mpr h)
    · right
      change orientedSpatialPart (-p.val.val)≠0
      rw [orientedSpatialPart_neg]
      exact neg_ne_zero.mpr h⟩
  invFun p:=⟨⟨-p.val.val,neg_ne_zero.mpr p.val.property⟩,by
    rcases p.property with h|h
    · exact Or.inl (neg_neg_of_pos h)
    · right
      change orientedSpatialPart (-p.val.val)≠0
      rw [orientedSpatialPart_neg]
      exact neg_ne_zero.mpr h⟩
  left_inv p:=by
    apply Subtype.ext
    apply Subtype.ext
    exact neg_neg p.val.val
  right_inv p:=by
    apply Subtype.ext
    apply Subtype.ext
    exact neg_neg p.val.val
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg
  continuous_invFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg

theorem ambientNegative_contractible : ContractibleSpace ambientNegativeOpen := by
  letI:=ambientPositive_contractible
  exact ambientNegativePositiveHomeomorph.contractibleSpace

#print axioms ambientPositive_contractible
#print axioms ambientNegative_contractible
end KnotHolonomy.ContractRevision20261109.SourceAmbientRayContractible001
