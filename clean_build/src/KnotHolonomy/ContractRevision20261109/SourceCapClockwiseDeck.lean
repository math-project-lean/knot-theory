import KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters

/-! The actual clockwise normal circle has linking -kappa. Its monodromy
is the inverse positive deck when kappa=+1 and the positive deck when
kappa=-1. Every fibre and slit sheet is the original one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapClockwiseDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapPositiveDeck SourceCapPointMeridianCharacter SourceCapPositiveDeckMonodromy
open SourceCapSourceNormalSign SourceCapNormalClockWinding SourceCapAngularLinking
open SourceCapFiniteAngularCircle SourceCapCircularParameters SourceCapAngularNormalBox
open SourceActualCapSlitContraction SourceActualCapSlitSheets SourceActualCapSlitDeck

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capClockwiseDeck (n : ℕ) : CapCyclicComplementCover x d n ≃ₜ CapCyclicComplementCover x d n :=
  if sourceNormalSign x d=1 then (capPositiveDeck x d n).symm else capPositiveDeck x d n

theorem capPositiveDeck_symm_projection (n : ℕ) (q : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n ((capPositiveDeck x d n).symm q)=
      capCyclicCoverProjection x d n q := by
  have h:=capPositiveDeck_projection x d n ((capPositiveDeck x d n).symm q)
  rw [(capPositiveDeck x d n).apply_symm_apply] at h
  exact h.symm

theorem capClockwiseDeck_projection (n : ℕ) (q : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n (capClockwiseDeck x d n q)=
      capCyclicCoverProjection x d n q := by
  by_cases hk:sourceNormalSign x d=1
  · simpa only [capClockwiseDeck,if_pos hk] using capPositiveDeck_symm_projection x d n q
  · simpa only [capClockwiseDeck,if_neg hk] using capPositiveDeck_projection x d n q

theorem capNegativeDeck_monodromy_of_linking_neg_one (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b})
    (g : FundamentalGroup (SourceCapComplement x d) b)
    (hg : capLinkingCharacterAt x d b g=Multiplicative.ofAdd (-1 : ℤ)) :
    ((capCyclicCoverProjection_isCovering x d n).monodromy g.toPath e).val=
      (capPositiveDeck x d n).symm e.val := by
  let μ:FundamentalGroup (SourceCapComplement x d) b→*Equiv.Perm
      (capCyclicCoverProjection x d n ⁻¹' {b}):=
    (capCyclicCoverProjection_isCovering x d n).monodromyPerm b
  have hi:capLinkingCharacterAt x d b g⁻¹=Multiplicative.ofAdd (1:ℤ):=by
    rw [map_inv,hg]
    rfl
  have h:=capPositiveDeck_monodromy_of_linking_one x d n (μ g e) g⁻¹ hi
  change μ g⁻¹ (μ g e)=capPositiveDeckOnFiber x d n b (μ g e) at h
  rw [map_inv] at h
  change (μ g).symm ((μ g) e)=capPositiveDeckOnFiber x d n b (μ g e) at h
  rw [Equiv.symm_apply_apply] at h
  have hv:=congrArg Subtype.val h
  change e.val=capPositiveDeck x d n (μ g e).val at hv
  apply (capPositiveDeck x d n).injective
  rw [(capPositiveDeck x d n).apply_symm_apply]
  exact hv.symm

theorem capClockwiseDeck_monodromy (n : ℕ) {b : SourceCapComplement x d}
    (e : capCyclicCoverProjection x d n ⁻¹' {b})
    (g : FundamentalGroup (SourceCapComplement x d) b)
    (hg : capLinkingCharacterAt x d b g=Multiplicative.ofAdd (-sourceNormalInteger x d)) :
    ((capCyclicCoverProjection_isCovering x d n).monodromy g.toPath e).val=
      capClockwiseDeck x d n e.val := by
  by_cases hk:sourceNormalSign x d=1
  · rw [capClockwiseDeck,if_pos hk]
    apply capNegativeDeck_monodromy_of_linking_neg_one x d n e g
    simpa only [sourceNormalInteger,if_pos hk] using hg
  · rw [capClockwiseDeck,if_neg hk]
    exact congrArg Subtype.val (capPositiveDeck_monodromy_of_linking_one x d n e g
      (by simpa only [sourceNormalInteger,if_neg hk,neg_neg] using hg))

def capClockwiseSlitIndex (n : ℕ) (e : CapSlitCoverFiber x d n) : CapSlitCoverFiber x d n :=
  ⟨capClockwiseDeck x d n e.val,(capClockwiseDeck_projection x d n e.val).trans e.property⟩

theorem capClockwiseDeck_slitSheet (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : SourceCapSlit x d) :
    capClockwiseDeck x d n (capSlitSheet x d n e q)=
      capSlitSheet x d n (capClockwiseSlitIndex x d n e) q := by
  by_cases hk:sourceNormalSign x d=1
  · have hi:capSlitDeckIndex x d n (capClockwiseSlitIndex x d n e)=e:=by
      apply Subtype.ext
      change capPositiveDeck x d n (capClockwiseDeck x d n e.val)=e.val
      rw [capClockwiseDeck,if_pos hk,(capPositiveDeck x d n).apply_symm_apply]
    have h:=capPositiveDeck_slitSheet_value x d n (capClockwiseSlitIndex x d n e) q
    rw [hi] at h
    rw [capClockwiseDeck,if_pos hk]
    exact (congrArg (capPositiveDeck x d n).symm h).symm.trans
      ((capPositiveDeck x d n).symm_apply_apply _)
  · have hi:capClockwiseSlitIndex x d n e=capSlitDeckIndex x d n e:=by
      apply Subtype.ext
      simp only [capClockwiseSlitIndex,capClockwiseDeck,if_neg hk,capSlitDeckIndex,capPositiveDeckFiber]
    rw [capClockwiseDeck,if_neg hk,hi]
    exact capPositiveDeck_slitSheet_value x d n e q

theorem capFiniteClockwiseCircle_linking (p : CapInteriorCore x d) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) :
    capCircleLinking x d ((capFiniteAngularCircle x d p a ha haw).comp clockwiseCircle)=
      Multiplicative.ofAdd (-sourceNormalInteger x d) := by
  rw [capCircleLinking_clockwise,capFiniteAngularCircle_linking]
  rfl

#print axioms capClockwiseDeck_monodromy
#print axioms capClockwiseDeck_slitSheet
#print axioms capFiniteClockwiseCircle_linking
end KnotHolonomy.ContractRevision20261109.SourceCapClockwiseDeck
