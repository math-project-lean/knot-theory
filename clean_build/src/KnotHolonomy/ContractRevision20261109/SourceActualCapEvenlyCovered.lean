import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology

/-! The SAME full cap projection is evenly covered at each point of
the original ball complement. The discrete labels are the actual cyclic
fibre, whose cardinality was proved to be n. The full cap carrier and
original ball topology are kept fixed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapEvenlyCovered
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def capPuncturedBallOpen : TopologicalSpace.Opens ClosedBall4 :=
  ⟨{y | y.val∉sourceCapDivisor x d},
    ((sourceCapDivisor_closed x d).isOpen_compl.preimage continuous_subtype_val)⟩

theorem capCoverInclusion_range_eq_projection_complement :
    range (capCoverInclusion x d n)=
      capBranchedProjection x d n ⁻¹' (capPuncturedBallOpen x d : Set ClosedBall4) := by
  ext z
  constructor
  · rintro ⟨e,rfl⟩
    exact (capCyclicCoverProjection x d n e).property
  · intro hz
    cases z with
    | inl e => exact ⟨e,rfl⟩
    | inr p =>
      have hp : (capBranchedProjection x d n (capBranchInclusion x d n p)).val∈sourceCapDivisor x d :=
        ⟨p,capBranchedProjection_axis x d n p |>.symm⟩
      exact False.elim (hz hp)

def capPuncturedCoverHomeomorph : CapCyclicComplementCover x d n ≃ₜ
    capBranchedProjection x d n ⁻¹' (capPuncturedBallOpen x d : Set ClosedBall4) :=
  (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (capCoverInclusion_range_eq_projection_complement x d n))

@[simp] theorem capPuncturedCoverHomeomorph_value (e : CapCyclicComplementCover x d n) :
    (capPuncturedCoverHomeomorph x d n e).val=capCoverInclusion x d n e := rfl

theorem capBranchedProjection_isEvenlyCovered (y : SourceCapComplement x d) :
    IsEvenlyCovered (capBranchedProjection x d n) y.val
      (capCyclicCoverProjection x d n ⁻¹' {y}) := by
  have h0 : IsEvenlyCovered (fun e : CapCyclicComplementCover x d n =>
      (capCyclicCoverProjection x d n e).val) y.val
      (capCyclicCoverProjection x d n ⁻¹' {y}) :=
    (capCyclicCoverProjection_isCovering x d n y).subtypeVal_comp
      (capPuncturedBallOpen x d : Set ClosedBall4) (capPuncturedBallOpen x d).isOpen
  have h1 := h0.comp_homeomorph (capPuncturedCoverHomeomorph x d n).symm
  have hh : ((fun e : CapCyclicComplementCover x d n => (capCyclicCoverProjection x d n e).val) ∘
      (capPuncturedCoverHomeomorph x d n).symm) =
      (fun z : capBranchedProjection x d n ⁻¹' (capPuncturedBallOpen x d : Set ClosedBall4) =>
        capBranchedProjection x d n z.val) := by
    funext z
    exact congrArg (fun w : capBranchedProjection x d n ⁻¹'
        (capPuncturedBallOpen x d : Set ClosedBall4) => capBranchedProjection x d n w.val)
      ((capPuncturedCoverHomeomorph x d n).apply_symm_apply z)
  rw [hh] at h1
  exact h1.comp_subtypeVal (capPuncturedBallOpen x d : Set ClosedBall4)
    (capPuncturedBallOpen x d).isOpen
    ((capPuncturedBallOpen x d).isOpen.preimage (capBranchedProjection_continuous x d n)) y.property

theorem capBranchedProjection_evenlyCovered_degree (hn : 0<n) (y : SourceCapComplement x d) :
    IsEvenlyCovered (capBranchedProjection x d n) y.val (capCyclicCoverProjection x d n ⁻¹' {y}) ∧
      Finite (capCyclicCoverProjection x d n ⁻¹' {y}) ∧
      Nat.card (capCyclicCoverProjection x d n ⁻¹' {y})=n :=
  ⟨capBranchedProjection_isEvenlyCovered x d n y,
    capCyclicFiber_finite x d n hn y,capCyclicFiber_card x d n hn y⟩

#print axioms capBranchedProjection_evenlyCovered_degree
end KnotHolonomy.ContractRevision20261109.SourceActualCapEvenlyCovered
