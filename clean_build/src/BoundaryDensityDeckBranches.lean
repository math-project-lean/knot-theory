import BoundaryDensitySheets

/-! The actual rotated local sheets retain the same original physical map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function MeasureTheory
open scoped Topology
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas

def boundaryDeckBranch (n : ℕ) (hn : n ≠ 0)
    (l : OpenPartialHomeomorph E3 S3) (g : ZMod n) : OpenPartialHomeomorph E3 S3 :=
  ((fullDeck n hn g).symm.toHomeomorph.toOpenPartialHomeomorph).trans l

theorem boundaryDeckBranch_source (n : ℕ) (hn : n ≠ 0)
    (l : OpenPartialHomeomorph E3 S3) (g : ZMod n) :
    (boundaryDeckBranch n hn l g).source = fullDeck n hn g '' l.source := by
  let D := fullDeck n hn g
  ext z
  change z ∈ (D.symm.toHomeomorph.toOpenPartialHomeomorph.trans l).source ↔ z ∈ D '' l.source
  rw [OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
    Homeomorph.toOpenPartialHomeomorph_apply]
  change D.symm z ∈ l.source ↔ z ∈ D '' l.source
  constructor
  · intro hz
    exact ⟨D.symm z,hz,D.apply_symm_apply z⟩
  · rintro ⟨w,hw,rfl⟩
    rwa [D.symm_apply_apply]

theorem boundaryDeckBranch_target (n : ℕ) (hn : n ≠ 0)
    (l : OpenPartialHomeomorph E3 S3) (g : ZMod n) :
    (boundaryDeckBranch n hn l g).target = l.target := by
  unfold boundaryDeckBranch
  rw [OpenPartialHomeomorph.trans_target]
  simp

theorem boundaryDeckBranch_eq (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (l : OpenPartialHomeomorph E3 S3) (g : ZMod n)
    (he : EqOn l (fullProjection K n s) l.source) :
    EqOn (boundaryDeckBranch n hn l g) (fullProjection K n s)
      (boundaryDeckBranch n hn l g).source := by
  intro z hz
  rw [boundaryDeckBranch_source] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  let D := fullDeck n hn g
  change l (D.symm (D w)) = fullProjection K n s (D w)
  rw [D.symm_apply_apply,he hw,fullProjection_deck]

theorem boundaryDeckBranch_away (n : ℕ) (hn : n ≠ 0)
    (l : OpenPartialHomeomorph E3 S3) (g : ZMod n)
    (hAway : ∀ x ∈ l.source, (splitModel x).2 ≠ 0) :
    ∀ x ∈ (boundaryDeckBranch n hn l g).source, (splitModel x).2 ≠ 0 := by
  intro z hz h0
  rw [boundaryDeckBranch_source] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  apply hAway w hw
  rw [split_fullDeck] at h0
  exact (KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation (deckRoot n hn g)).injective
    (by simpa using h0)

#print axioms boundaryDeckBranch_away
end P038.BoundaryDensity
