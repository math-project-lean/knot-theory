import KnotHolonomy.Unknotting.DiagramEquivalence.SphereAvoidance
import KnotHolonomy.Unknotting.DiagramEquivalence.SphereMotions
import KnotHolonomy.Unknotting.KnotType

/-!
# Move an omitted sphere point to the fixed chart pole

The coordinate chart is kept fixed. Actual smooth ambient motions first
place each knot away from its north pole, so choosing an omitted point does
not identify orientation-reversing chart changes.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.DiagramEquivalence.MoveOffPole

open SphereChart SphereMotions

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def eastPole : S3 := ⟨EuclideanSpace.single 1 1, by simp⟩

private theorem northPole_orthogonal_eastPole :
    inner ℝ (northPole : E4) (eastPole : E4) = 0 := by
  simp [northPole, eastPole, EuclideanSpace.inner_single_left]
@[simp] theorem reflectionDiffeotopy_final_point (u v : S3)
    (h : 0 ≤ inner ℝ (u : E4) (v : E4)) :
    (reflectionDiffeotopy u v h).final u = v := by
  apply Subtype.ext
  rw [reflectionDiffeotopy_final_coe, reflectionEndpoint_apply]

private theorem neg_north_east_nonneg :
    0 ≤ inner ℝ ((-northPole : S3) : E4) (eastPole : E4) := by
  change 0 ≤ inner ℝ (-(northPole : E4)) (eastPole : E4)
  rw [inner_neg_left, northPole_orthogonal_eastPole]
  norm_num

private theorem east_north_nonneg :
    0 ≤ inner ℝ (eastPole : E4) (northPole : E4) := by
  rw [real_inner_comm (northPole : E4) (eastPole : E4),
    northPole_orthogonal_eastPole]

/-- An explicit smooth ambient motion carrying any prescribed point to the fixed north pole. -/
def pointToNorthDiffeotopy (p : S3) : TauCeti.Diffeotopy (𝓡 3) ∞ S3 := by
  classical
  exact if h : 0 ≤ inner ℝ (p : E4) (northPole : E4) then
    reflectionDiffeotopy p northPole h
  else
    ((reflectionDiffeotopy p (-northPole) (by
      change 0 ≤ inner ℝ (p : E4) (-(northPole : E4))
      rw [inner_neg_right]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h)))).trans
      (reflectionDiffeotopy (-northPole) eastPole neg_north_east_nonneg)).trans
      (reflectionDiffeotopy eastPole northPole east_north_nonneg)

@[simp] theorem pointToNorthDiffeotopy_final (p : S3) :
    (pointToNorthDiffeotopy p).final p = northPole := by
  classical
  unfold pointToNorthDiffeotopy
  split
  · exact reflectionDiffeotopy_final_point _ _ _
  · simp only [TauCeti.Diffeotopy.final_trans, Diffeomorph.coe_trans,
      Function.comp_apply, reflectionDiffeotopy_final_point]

/-- A sphere point proved to be omitted by the actual representative. -/
def omittedPoint (K : KnotType.Representative) : S3 :=
  Classical.choose (representative_exists_omitted_point K)

theorem omittedPoint_avoids (K : KnotType.Representative) (z : Circle) :
    K z ≠ omittedPoint K :=
  Classical.choose_spec (representative_exists_omitted_point K) z

/-- The actual ambient motion used to place a knot into the fixed chart. -/
def avoidNorthDiffeotopy (K : KnotType.Representative) : TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  pointToNorthDiffeotopy (omittedPoint K)

/-- An ambient-isotopic representative avoiding the fixed chart's north pole. -/
def movedRepresentative (K : KnotType.Representative) : KnotType.Representative :=
  KnotType.move (avoidNorthDiffeotopy K) K

@[simp] theorem movedRepresentative_apply (K : KnotType.Representative) (z : Circle) :
    movedRepresentative K z = (avoidNorthDiffeotopy K).final (K z) := rfl

theorem movedRepresentative_avoids_north (K : KnotType.Representative) (z : Circle) :
    movedRepresentative K z ≠ northPole := by
  intro hz
  apply omittedPoint_avoids K z
  apply (avoidNorthDiffeotopy K).final.injective
  change (pointToNorthDiffeotopy (omittedPoint K)).final (K z) =
    (pointToNorthDiffeotopy (omittedPoint K)).final (omittedPoint K)
  rw [pointToNorthDiffeotopy_final]
  exact hz

/-- The change of representative is witnessed by the constructed ambient diffeotopy. -/
theorem ambientEquiv_movedRepresentative (K : KnotType.Representative) :
    KnotType.AmbientEquiv K (movedRepresentative K) :=
  KnotType.AmbientEquiv.of_diffeotopy (avoidNorthDiffeotopy K) (fun _ => rfl)

@[simp] theorem mk_movedRepresentative (K : KnotType.Representative) :
    KnotType.mk (movedRepresentative K) = KnotType.mk K :=
  KnotType.mk_move (avoidNorthDiffeotopy K) K

/-- Every knot has a representative avoiding the fixed chart pole, through an actual ambient motion. -/
theorem exists_movedRepresentative_avoiding_north (K : KnotType.Representative) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3,
      (∀ z, Φ.final (K z) ≠ northPole) ∧ KnotType.mk (KnotType.move Φ K) = KnotType.mk K :=
  ⟨avoidNorthDiffeotopy K, movedRepresentative_avoids_north K, mk_movedRepresentative K⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.MoveOffPole

