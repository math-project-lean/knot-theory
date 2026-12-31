import KnotHolonomy.Geometry.SeifertRadialPushIn
import KnotHolonomy.ProofContracts20261013.ClassicalGenus

/-!
# Push every original classical Seifert witness into the closed four-ball

The radial push-in acts on the original compact surface and its original native
atlas. The representative and its whole boundary parametrization are preserved.
The output is the original broad classical proper-slice model; no neatness or
extra geometric hypothesis is requested from the input.

Consequently a bound on all broad slice witnesses implies the corresponding
bound on all broad Seifert witnesses. These implications do not prove the still
separate all-slice bound.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ClassicalSeifertWitnessPushIn

open Set
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SeifertRadialPushIn
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.ProofContracts20261013.Classical
open scoped ENat

/-- Actual radial push-in, with exactly the original surface and representative. -/
def pushInClassicalSeifertSurface (S : CompactOrientedSurface.{u}) (K : Representative)
    (w : ClassicalSeifertSurface S K) : ClassicalProperSliceSurface S K := by
  let D := radialPushIn w.toNative.embedding (1 : ℝ) (by norm_num)
  refine {
    map := D.map
    smoothEmbedding := D.map.isSmoothEmbedding
    boundary_eq := ?_
    closedBall := D.norm_le_one
    spherePreimage := ?_ }
  · intro z
    have hb : boundaryModel.IsBoundaryPoint (S.boundary.map z) := by
      change S.boundary.map z ∈ boundaryModel.boundary S.core.carrier
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩
    rw [D.boundary_value _ hb]
    change (w.map (S.boundary.map z) : KnotHolonomy.Dots.SharedGeometry.E4) = (K z : _)
    exact congrArg Subtype.val (w.boundary_eq z)
  · ext p
    exact D.norm_eq_one_iff p

/-- The original witness, with only its ambient embedding radially pushed in. -/
def pushInClassicalSeifertWitness {k : Knot} (w : ClassicalSeifertWitness.{u} k) :
    ClassicalSliceWitness.{u} k where
  representative := w.representative
  knot_eq := w.knot_eq
  surface := w.surface
  proper := pushInClassicalSeifertSurface w.surface w.representative w.seifert

@[simp] theorem pushInClassicalSeifertWitness_representative {k : Knot}
    (w : ClassicalSeifertWitness.{u} k) :
    (pushInClassicalSeifertWitness w).representative = w.representative := rfl

@[simp] theorem pushInClassicalSeifertWitness_surface {k : Knot}
    (w : ClassicalSeifertWitness.{u} k) :
    (pushInClassicalSeifertWitness w).surface = w.surface := rfl

/-- Handle genus is unchanged because the source is literally the same surface. -/
@[simp] theorem pushInClassicalSeifertWitness_hasClassicalGenus {k : Knot}
    (w : ClassicalSeifertWitness.{u} k) (g : ℕ) :
    HasClassicalGenus (pushInClassicalSeifertWitness w).surface.core g ↔
      HasClassicalGenus w.surface.core g := Iff.rfl

/-- Every broad Seifert candidate gives a broad slice candidate of the same genus. -/
theorem classicalSliceCandidate_of_classicalSeifertCandidate (k : Knot) (g : ℕ)
    (h : ClassicalSeifertCandidate.{u} k g) : ClassicalSliceCandidate.{u} k g := by
  obtain ⟨w, hg⟩ := h
  exact ⟨pushInClassicalSeifertWitness w, hg⟩

/-- The broad classical slice genus never exceeds the broad classical Seifert genus. -/
theorem classicalSliceGenus_le_classicalSeifertGenus (k : Knot) :
    classicalSliceGenus.{u} k ≤ classicalSeifertGenus.{u} k := by
  refine le_iInf fun g => le_iInf fun hg => ?_
  exact iInf_le_of_le g (iInf_le_of_le
    (classicalSliceCandidate_of_classicalSeifertCandidate k g hg) le_rfl)

/-- The original all-slice signature bound suffices for the all-Seifert bound. -/
theorem allSeifertSignatureBound_of_allSliceSignatureBound
    (h : AllSliceSignatureBoundGoal.{u}) : AllSeifertSignatureBoundGoal.{u} := by
  intro m hm h2 w g hg
  exact h m hm h2 (pushInClassicalSeifertWitness w) g hg

/-- The original all-slice genus lower bound suffices for the all-Seifert bound. -/
theorem allSeifertGenusLower_of_allSliceGenusLower
    (h : AllSliceGenusLowerGoal.{u}) : AllSeifertGenusLowerGoal.{u} := by
  intro m h2 w g hg
  exact h m h2 (pushInClassicalSeifertWitness w) g hg

end KnotHolonomy.ProofExecution20261021.Task0304ClassicalSeifertWitnessPushIn
