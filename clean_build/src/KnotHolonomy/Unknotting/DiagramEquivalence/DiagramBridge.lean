import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramUnknotting
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramFreeSoundness
import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterSoundness
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramCoverage
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramSwitch
import KnotHolonomy.Unknotting.DiagramEquivalence.GeometricFiniteness

/-!
# The proved forward bridge from independent diagrams to geometric knots

Every independent free generator preserves the actual knot type. Realization
therefore descends to the fixed-template quotient, and is surjective onto all
actual smooth S3 knot types. Actual diagram switches map to actual crossings,
so geometric cost is at most the independently defined diagram cost.

Injectivity/completeness of this quotient and the reverse cost bound are NOT
assumed or concluded. They remain obligations of the active full-equivalence
goal.
-/

noncomputable section
namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- Each independently specified zero-cost generator preserves the actual knot type. -/
theorem FreeStep.sound {D E : Diagram} (h : FreeStep D E) : D.realize = E.realize := by
  cases h with
  | source r => exact SourceReparametrization.sound r
  | planar r => exact PlanarMotion.sound r
  | ri r => exact Reidemeister.ri_sound r
  | rii r => exact Reidemeister.rii_sound r
  | riii r => exact Reidemeister.riii_sound r

/-- A finite chain of independent free moves preserves the actual knot type. -/
theorem FreeEquiv.sound {D E : Diagram} (h : FreeEquiv D E) : D.realize = E.realize := by
  change Relation.EqvGen FreeStep D E at h
  induction h with
  | rel _ _ h => exact h.sound
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Actual realization of the independent fixed-template diagram quotient. -/
def diagramClassRealize : DiagramKnot → KnotType.Knot :=
  Quotient.lift Diagram.realize (fun _ _ h => FreeEquiv.sound h)

@[simp] theorem diagramClassRealize_mk (D : Diagram) :
    diagramClassRealize (diagramMk D) = D.realize := rfl

/-- Every actual smooth knot has a representative in the independent diagram quotient. -/
theorem diagramClassRealize_surjective : Function.Surjective diagramClassRealize := by
  intro k
  obtain ⟨D, hD⟩ := diagram_realize_surjective k
  exact ⟨diagramMk D, hD⟩

@[simp] theorem diagramClassRealize_round :
    diagramClassRealize (diagramMk Diagram.round) = KnotType.unknot :=
  Diagram.round_realize_eq_unknot

/-- A single independent diagram crossing is a genuine geometric crossing after realization. -/
theorem DiagramCrossing.realize {k l : DiagramKnot} (h : DiagramCrossing k l) :
    Crossing (diagramClassRealize k) (diagramClassRealize l) := by
  obtain ⟨D, c, hD, hE⟩ := h
  rw [← hD, ← hE, diagramClassRealize_mk, diagramClassRealize_mk]
  exact diagram_flip_crossing D c

/-- Diagram paths preserve their exact number of crossing edges on realization. -/
theorem diagramPath_realize {k l : DiagramKnot} {n : ℕ}
    (h : ExactPath DiagramCrossing n k l) :
    ExactPath Crossing n (diagramClassRealize k) (diagramClassRealize l) :=
  h.map diagramClassRealize (fun h => DiagramCrossing.realize h)

/-- The proved direction of cost comparison, with no completeness assumption. -/
theorem geometricCost_le_diagramCost (k : DiagramKnot) :
    unknottingCost (diagramClassRealize k) ≤ diagramUnknottingCost k := by
  change unknottingCost (diagramClassRealize k) ≤
    minCost DiagramCrossing k (diagramMk Diagram.round)
  apply le_minCost_iff.mpr
  intro n hn
  apply unknottingCost_le_of_exactPath
  simpa only [diagramClassRealize_round] using diagramPath_realize hn

/-- The natural-valued geometric invariant has the same forward comparison. -/
theorem geometricNumber_le_diagramCost (k : DiagramKnot) :
    (geometricUnknottingNumber (diagramClassRealize k) : ℕ∞) ≤ diagramUnknottingCost k := by
  rw [geometricUnknottingNumber_cast]
  exact geometricCost_le_diagramCost k

end KnotHolonomy.Unknotting.DiagramEquivalence
