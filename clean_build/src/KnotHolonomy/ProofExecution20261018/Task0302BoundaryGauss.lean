import KnotHolonomy.ProofExecution20261018.Task0302BoundaryPlane
import KnotHolonomy.ProofExecution20261018.Task0302PortCoordinate

/-! Actual boundary/core clock reduction for the original carrier Gauss map.
The pushed clock is first, its raw time is -epsilon, and the physical labels
remain Fin.rev. This proves no finite fibre, degree, or four Gauss integers;
in particular a constant boundary pause is not treated as an isolated fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.BoundaryGauss
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources BowlConnector StemRemoval
variable (m : ℕ) (hm : 0 < m)

/-- Second base minus first raw(-epsilon): boundary height stays zero. -/
theorem carrierPairDifference_boundary_bowl_height (ε : ℝ) (z : Circle) (w : Bowl m hm) :
    carrierPairDifference m hm ε
      (bowlInclusion m hm (bowlBoundaryCircle m hm z), bowlInclusion m hm w) 2 =
      (w : DoubleTwistSeifertPositiveBandSurface.Space) 2 := by
  change (w : DoubleTwistSeifertPositiveBandSurface.Space) 2 -
    rawNormalOffset m hm (-ε) (bowlInclusion m hm (bowlBoundaryCircle m hm z)) 2 = _
  simp only [BoundaryPlane.bowlBoundaryCircle_rawNormalOffset_height_zero, sub_zero]

/-- The actual normalized Gauss height is nonpositive for a boundary/Bowl pair. -/
theorem carrierPairGaussMap_boundary_bowl_height_nonpos (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (z : Circle) (w : Bowl m hm) :
    (carrierPairGaussMap m hm ε hε
      (bowlInclusion m hm (bowlBoundaryCircle m hm z), bowlInclusion m hm w) :
      TargetLinkingGaussMap.E3) 2 ≤ 0 := by
  let q := (bowlInclusion m hm (bowlBoundaryCircle m hm z), bowlInclusion m hm w)
  change ‖carrierPairDifference m hm ε q‖⁻¹ * carrierPairDifference m hm ε q 2 ≤ 0
  rw [carrierPairDifference_boundary_bowl_height m hm ε z w]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) w.property.1

/-- In particular the literal positive pole is excluded, at every admissible size. -/
theorem carrierPairGaussMap_boundary_bowl_ne_e3 (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (z : Circle) (w : Bowl m hm) :
    (carrierPairGaussMap m hm ε hε
      (bowlInclusion m hm (bowlBoundaryCircle m hm z), bowlInclusion m hm w) :
      TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  intro he
  have hheight := carrierPairGaussMap_boundary_bowl_height_nonpos m hm ε hε z w
  have heheight := congrArg (fun v : TargetLinkingGaussMap.E3 => v 2) he
  change (carrierPairGaussMap m hm ε hε
    (bowlInclusion m hm (bowlBoundaryCircle m hm z), bowlInclusion m hm w) :
    TargetLinkingGaussMap.E3) 2 = 1 at heheight
  linarith

/-- On the original unit clock this is exactly [0,1/2] union [3/4,1]. -/
def boundaryClock (t : unitInterval) : Prop := (t : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (t : ℝ)

private theorem coreClock_of_not_boundaryClock (t : unitInterval) (ht : ¬ boundaryClock t) :
    (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((t : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (t : ℝ)) at ht
  exact ⟨lt_of_not_ge (not_or.mp ht).1, lt_of_not_ge (not_or.mp ht).2⟩

private theorem boundaryArc_image (p e q d : Fin 2) (t : unitInterval) :
    ∃ z : Circle, ((boundaryArc m hm p e q d).map (bowlInclusion m hm).continuous) t =
      bowlInclusion m hm (bowlBoundaryCircle m hm z) := by
  exact ⟨Circle.exp ((1 - (t : ℝ)) * portAngle m hm (physicalEnd p e) 0 +
    (t : ℝ) * portAngle m hm (physicalEnd q d) 0), rfl⟩

/-- Both closed boundary pieces, including the junction 3/4, are actual circle points. -/
theorem boundaryCoreLoop_boundaryClock (p : Fin 2) (t : unitInterval) (ht : boundaryClock t) :
    ∃ z : Circle, boundaryCoreLoop m hm p t = bowlInclusion m hm (bowlBoundaryCircle m hm z) := by
  let A := (boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm p
  let B := (boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous
  rcases ht with ht | ht
  · let u : unitInterval := ⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1]⟩
    have he : boundaryCoreLoop m hm p t = A u := by
      calc
        _ = (A.trans (C.trans B)).extend (t : ℝ) := ((A.trans (C.trans B)).extend_extends' t).symm
        _ = A.extend (2 * (t : ℝ)) := Path.extend_trans_of_le_half A (C.trans B) ht
        _ = A u := Path.extend_apply A u.property
    obtain ⟨z, hz⟩ := boundaryArc_image m hm 0 0 p 0 u
    exact ⟨z, he.trans hz⟩
  · let u : unitInterval := ⟨4 * (t : ℝ) - 3, by constructor <;> linarith [t.property.2]⟩
    have he : boundaryCoreLoop m hm p t = B u := by
      calc
        _ = (A.trans (C.trans B)).extend (t : ℝ) := ((A.trans (C.trans B)).extend_extends' t).symm
        _ = (C.trans B).extend (2 * (t : ℝ) - 1) :=
          Path.extend_trans_of_half_le A (C.trans B) (by linarith)
        _ = B.extend (2 * (2 * (t : ℝ) - 1) - 1) :=
          Path.extend_trans_of_half_le C B (by linarith)
        _ = B.extend (4 * (t : ℝ) - 3) := by congr 1; ring
        _ = B u := Path.extend_apply B u.property
    obtain ⟨z, hz⟩ := boundaryArc_image m hm p 1 0 0 u
    exact ⟨z, he.trans hz⟩

/-- The open middle uses the original physical core with its literal clock 4t-2. -/
theorem boundaryCoreLoop_coreClock (p : Fin 2) (t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo (1 / 2) (3 / 4)) :
    boundaryCoreLoop m hm p t = physicalCorePath m hm p
      ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩ := by
  let A := (boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm p
  let B := (boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  change boundaryCoreLoop m hm p t = C u
  calc
    _ = (A.trans (C.trans B)).extend (t : ℝ) := ((A.trans (C.trans B)).extend_extends' t).symm
    _ = (C.trans B).extend (2 * (t : ℝ) - 1) :=
      Path.extend_trans_of_half_le A (C.trans B) (by linarith [ht.1])
    _ = C.extend (2 * (2 * (t : ℝ) - 1)) :=
      Path.extend_trans_of_le_half C B (by linarith [ht.2])
    _ = C.extend (4 * (t : ℝ) - 2) := by congr 1; ring
    _ = C u := Path.extend_apply C u.property

private theorem loopGauss_apply (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (s t : unitInterval) :
    carrierLoopGaussMap m hm ε hε
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)))
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) =
    carrierPairGaussMap m hm ε hε
      (boundaryCoreLoop m hm (Fin.rev i) s, boundaryCoreLoop m hm (Fin.rev j) t) := by
  change carrierPairGaussMap m hm ε hε
    (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)) ((s : ℝ) : LoopCircle),
      closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)) ((t : ℝ) : LoopCircle)) = _
  simp only [closedLoopMap_apply]

/-- With both clocks on closed boundary pieces the actual loop Gauss map avoids e3. -/
theorem boundaryLoopGauss_boundary_boundary_ne_e3 (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2)
    (s t : unitInterval) (hs : boundaryClock s) (ht : boundaryClock t) :
    (carrierLoopGaussMap m hm ε hε
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)))
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) ≠
      r3ToE3 ![0, 0, 1] := by
  rw [loopGauss_apply]
  obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm (Fin.rev i) s hs
  obtain ⟨w, hw⟩ := boundaryCoreLoop_boundaryClock m hm (Fin.rev j) t ht
  rw [hz, hw]
  exact carrierPairGaussMap_boundary_bowl_ne_e3 m hm ε hε z (bowlBoundaryCircle m hm w)

/-- At the produced original admissible size, an opposite-label north hit can
only have one boundary clock and one open physical-core clock. No fibre is counted. -/
theorem boundaryLoopGauss_small_north_only_mixed (i j : Fin 2) (hij : i ≠ j)
    (s t : unitInterval)
    (he : (carrierLoopGaussMap m hm (PortCoordinate.smallGaussSize m hm)
      (PortCoordinate.smallGaussSize_admissible_and_le_one m hm).1
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)))
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) =
      r3ToE3 ![0, 0, 1]) :
    (boundaryClock s ∧ (t : ℝ) ∈ Ioo (1 / 2) (3 / 4)) ∨
      ((s : ℝ) ∈ Ioo (1 / 2) (3 / 4) ∧ boundaryClock t) := by
  by_cases hs : boundaryClock s
  · have ht : ¬ boundaryClock t := by
      intro ht
      exact boundaryLoopGauss_boundary_boundary_ne_e3 m hm (PortCoordinate.smallGaussSize m hm)
        (PortCoordinate.smallGaussSize_admissible_and_le_one m hm).1 i j s t hs ht he
    exact Or.inl ⟨hs, coreClock_of_not_boundaryClock t ht⟩
  · have hsc := coreClock_of_not_boundaryClock s hs
    by_cases ht : boundaryClock t
    · exact Or.inr ⟨hsc, ht⟩
    · have htc := coreClock_of_not_boundaryClock t ht
      have hpq : Fin.rev i ≠ Fin.rev j := by
        intro h
        apply hij
        simpa using congrArg Fin.rev h
      rw [loopGauss_apply, boundaryCoreLoop_coreClock m hm (Fin.rev i) s hsc,
        boundaryCoreLoop_coreClock m hm (Fin.rev j) t htc] at he
      exact (PortCoordinate.carrierPairGaussMap_small_opposite_physicalCore_ne_e3
        m hm (Fin.rev i) (Fin.rev j) hpq _ _ he).elim

/-- The same produced size consumes the original stem-removal class equality;
the literal B-minus-A torus cycle and its original integral coefficient stay fixed. -/
theorem actualGaussClass_eq_small_boundaryCoreLoops (i j : Fin 2) :
    actualGauss2ClassZ m hm i j =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm (PortCoordinate.smallGaussSize m hm)
        (PortCoordinate.smallGaussSize_admissible_and_le_one m hm).1
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)))
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)))) :=
  StemRemoval.actualGaussClass_eq_boundaryCoreLoops m hm (PortCoordinate.smallGaussSize m hm)
    (PortCoordinate.smallGaussSize_admissible_and_le_one m hm).1 i j

#check carrierPairDifference_boundary_bowl_height
#check carrierPairGaussMap_boundary_bowl_height_nonpos
#check carrierPairGaussMap_boundary_bowl_ne_e3
#check boundaryClock
#check boundaryCoreLoop_boundaryClock
#check boundaryCoreLoop_coreClock
#check boundaryLoopGauss_boundary_boundary_ne_e3
#check boundaryLoopGauss_small_north_only_mixed
#check actualGaussClass_eq_small_boundaryCoreLoops
#print axioms carrierPairDifference_boundary_bowl_height
#print axioms carrierPairGaussMap_boundary_bowl_height_nonpos
#print axioms carrierPairGaussMap_boundary_bowl_ne_e3
#print axioms boundaryClock
#print axioms boundaryCoreLoop_boundaryClock
#print axioms boundaryCoreLoop_coreClock
#print axioms boundaryLoopGauss_boundary_boundary_ne_e3
#print axioms boundaryLoopGauss_small_north_only_mixed
#print axioms actualGaussClass_eq_small_boundaryCoreLoops
#print carrierPairGaussMap_boundary_bowl_height_nonpos
#print boundaryLoopGauss_small_north_only_mixed
end KnotHolonomy.ProofExecution20261018.Task0302.BoundaryGauss
