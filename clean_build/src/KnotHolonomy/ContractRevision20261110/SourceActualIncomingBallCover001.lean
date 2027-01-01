import KnotHolonomy.ContractRevision20261110.SourceActualIncomingFiniteCover001

/-!
The actual C_n map on the WHOLE fixed incoming ball has exactly n local
sheets over every point outside its fixed planar divisor. This is the
same proper E4 covering already proved for the punctured caller, now
restricted to its actual invariant ball. It is the precise whole-ball
finite-sheet input for the literal normalized metric measure.
DRAFT_UNCOMPILED: source and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallCover001
open KnotHolonomy.Dots.SharedGeometry
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingCoverMultiplicity001 SourceActualIncomingFiniteCover001

theorem incomingNativeCover_preimage_ball (n : ℕ) :
    incomingNativeCover n ⁻¹' (incomingCapBall : Set E4) = incomingCapBall := by
  ext v
  change dist (incomingNativeCover n v) 0 < 1 ↔ dist v 0 < 1
  rw [dist_zero_right, dist_zero_right, incomingNativeCover_norm]

def incomingWholeBallPreimageHomeomorph (n : ℕ) :
    incomingCapBall ≃ₜ (incomingNativeCover n ⁻¹' (incomingCapBall : Set E4)) :=
  Homeomorph.setCongr (incomingNativeCover_preimage_ball n).symm

/-- No cap measure or multiplicity is assumed: I is the actual E4 fibre,
whose fixed-normal coordinate equivalence has already proved Nat.card I=n. -/
theorem incomingNativeBallMap_evenlyCovered_n (n : ℕ) (hn : 0 < n)
    (y : incomingCapBall) (hy : y ∉ incomingCapDivisor) :
    ∃ (I : Type) (_ : TopologicalSpace I) (_ : Finite I),
      IsEvenlyCovered (incomingNativeBallMap n) y I ∧ Nat.card I = n := by
  have hyn : incomingNormalCoordinate y.val ≠ 0 :=
    fun h => hy ((incomingNormalCoordinate_zero_iff y.val).mp h)
  let I : Type := ↥(incomingNativeCover n ⁻¹' {y.val})
  letI : Fintype I := (incomingNativeCover_finite_fiber n hn y.val hyn).fintype
  have hraw := incomingNativeCover_isCoveringMapOn n hn y.val hyn
  have hball := (hraw.restrictPreimage (incomingCapBall : Set E4) y.property).comp_homeomorph
    (incomingWholeBallPreimageHomeomorph n)
  have hcard : Nat.card I = n := by
    obtain ⟨v, hv⟩ := incomingNativeCover_surjective n hn y.val
    have hvn : incomingNormalCoordinate v ≠ 0 := by
      intro hzero
      apply hyn
      rw [← hv]
      exact (incomingNativeCover_axis_iff n v).mpr hzero
    change Nat.card {w : E4 // incomingNativeCover n w = y.val} = n
    rw [← hv]
    exact incomingNativeCover_fiber_card n hn v hvn
  exact ⟨I, inferInstance, inferInstance, hball, hcard⟩

theorem incomingNativeBallMap_isCoveringMapOn_complement (n : ℕ) (hn : 0 < n) :
    IsCoveringMapOn (incomingNativeBallMap n) incomingCapDivisorᶜ := by
  intro y hy
  obtain ⟨I, tI, fI, he, _⟩ := incomingNativeBallMap_evenlyCovered_n n hn y hy
  letI := tI
  exact he.to_isEvenlyCovered_preimage

/-- Compact subsets have compact inverse images under the literal radius-preserving
map on the whole ball, including its planar divisor.  The proof takes the closed
ambient inverse image inside the compact closed unit ball, then restricts back
to the actual open ball.  It does not assert that the open ball is compact. -/
theorem incomingNativeBallMap_preimage_isCompact (n : ℕ)
    (K : Set incomingCapBall) (hK : IsCompact K) :
    IsCompact (incomingNativeBallMap n ⁻¹' K) := by
  let A : Set E4 := incomingNativeCover n ⁻¹'
    ((Subtype.val : incomingCapBall → E4) '' K)
  have hAball : A ⊆ (incomingCapBall : Set E4) := by
    intro v hv
    obtain ⟨q, hq, hqv⟩ := hv
    change dist v 0 < 1
    rw [dist_zero_right, ← incomingNativeCover_norm n v, ← hqv]
    have hqball : dist q.val 0 < 1 := q.property
    simpa only [dist_zero_right] using hqball
  have hAclosed : IsClosed A :=
    (hK.image continuous_subtype_val).isClosed.preimage (incomingNativeCover_continuous n)
  have hAcompact : IsCompact A := by
    have hi := (isCompact_closedBall (0 : E4) 1).inter_right hAclosed
    have hs : A ⊆ Metric.closedBall (0 : E4) 1 := by
      intro v hv
      exact le_of_lt (show dist v 0 < 1 from hAball hv)
    rwa [Set.inter_eq_right.mpr hs] at hi
  have hRange : A ⊆ Set.range (Subtype.val : incomingCapBall → E4) := by
    intro v hv
    exact ⟨⟨v, hAball hv⟩, rfl⟩
  have hc := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hAcompact hRange
  have hpre : (Subtype.val : incomingCapBall → E4) ⁻¹' A =
      incomingNativeBallMap n ⁻¹' K := by
    ext p
    change incomingNativeCover n p.val ∈ (Subtype.val : incomingCapBall → E4) '' K ↔
      incomingNativeBallMap n p ∈ K
    constructor
    · rintro ⟨q, hq, heq⟩
      have hqp : q = incomingNativeBallMap n p := Subtype.ext heq
      exact hqp ▸ hq
    · intro hp
      exact ⟨incomingNativeBallMap n p, hp, rfl⟩
  rwa [hpre] at hc

#print axioms incomingNativeBallMap_evenlyCovered_n
#print axioms incomingNativeBallMap_isCoveringMapOn_complement
#print axioms incomingNativeBallMap_preimage_isCompact
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallCover001
