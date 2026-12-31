import KnotHolonomy.Family.TwistCancellationMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy

/-!
# Actual sphere motion straightening the canceled open twist tangle

The already constructed compactly supported diffeotopy of coordinate R³ is
extended through an arbitrary actual stereographic chart to the unit S³.
The extension has one compact image support and fixes an open neighborhood
of the omitted pole throughout the whole motion. Its action on both actual
open strands, their images, and the union of their images is proved.

This module supplies no closed-knot attachment, no identification with a
closed Conway family, and no unknotting-number conclusion.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Family.TwistSphereMotion

open SmoothTwistBox
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.Unknotting.DiagramEquivalence

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The inverse stereographic embedding never reaches its omitted pole. -/
theorem embedding_ne_pole (pole : S3) (p : Space) : embeddingAt pole p ≠ pole := by
  have h := (stereographic' 3 pole).map_target
    (by simp : euclideanCoordinates p ∈ (stereographic' 3 pole).target)
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff,
    embeddingAt_apply, chartMap] using h

/-- The same explicit Euclidean motion, conjugated into S³ and extended by
identity at the pole using its proved uniform compact support. -/
def sphereMotion (pole : S3) (m : ℕ) : TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  chartDiffeotopy pole (TwistCancellationMotion.motion m)
    (TwistCancellationMotion.supportBox m)
    (TwistCancellationMotion.supportBox_isCompact m)
    (TwistCancellationMotion.motion_fixed_off_support m)

/-- The actual compact chart image containing the support at every time. -/
def sphereSupport (pole : S3) (m : ℕ) : Set S3 :=
  embeddingAt pole '' TwistCancellationMotion.supportBox m

theorem sphereSupport_isCompact (pole : S3) (m : ℕ) :
    IsCompact (sphereSupport pole m) :=
  (TwistCancellationMotion.supportBox_isCompact m).image
    (embeddingAt pole).contMDiff.continuous

theorem pole_not_mem_sphereSupport (pole : S3) (m : ℕ) :
    pole ∉ sphereSupport pole m := by
  rintro ⟨p, _, hp⟩
  exact embedding_ne_pole pole p hp

/-- An explicit open neighborhood of the pole fixed throughout the motion. -/
def poleNeighborhood (pole : S3) (m : ℕ) : Set S3 := (sphereSupport pole m)ᶜ

theorem poleNeighborhood_isOpen (pole : S3) (m : ℕ) :
    IsOpen (poleNeighborhood pole m) :=
  (sphereSupport_isCompact pole m).isClosed.isOpen_compl

theorem pole_mem_poleNeighborhood (pole : S3) (m : ℕ) :
    pole ∈ poleNeighborhood pole m := pole_not_mem_sphereSupport pole m

/-- Every point of the Euclidean motion is transported by the actual chart. -/
@[simp] theorem sphereMotion_apply_embedding (pole : S3) (m : ℕ)
    (t : unitInterval) (p : Space) :
    sphereMotion pole m (t, embeddingAt pole p) =
      embeddingAt pole (TwistCancellationMotion.motion m (t, p)) :=
  chartDiffeotopy_apply_embedding pole (TwistCancellationMotion.motion m)
    (TwistCancellationMotion.supportBox m)
    (TwistCancellationMotion.supportBox_isCompact m)
    (TwistCancellationMotion.motion_fixed_off_support m) t p

/-- Uniform identity on the complement of the actual compact image support. -/
theorem sphereMotion_fixed_off_support (pole : S3) (m : ℕ)
    (t : unitInterval) (q : S3) (hq : q ∉ sphereSupport pole m) :
    sphereMotion pole m (t, q) = q :=
  chartDiffeotopyMap_eq_self_off pole (TwistCancellationMotion.motion m)
    (TwistCancellationMotion.motion_fixed_off_support m) t hq

theorem sphereMotion_fixed_poleNeighborhood (pole : S3) (m : ℕ)
    (t : unitInterval) (q : S3) (hq : q ∈ poleNeighborhood pole m) :
    sphereMotion pole m (t, q) = q :=
  sphereMotion_fixed_off_support pole m t q hq

/-- The omitted pole is fixed, together with a whole open neighborhood. -/
@[simp] theorem sphereMotion_fixes_pole (pole : S3) (m : ℕ) (t : unitInterval) :
    sphereMotion pole m (t, pole) = pole :=
  sphereMotion_fixed_poleNeighborhood pole m t pole (pole_mem_poleNeighborhood pole m)

theorem sphereMotion_exists_fixed_poleNeighborhood (pole : S3) (m : ℕ) :
    ∃ U : Set S3, IsOpen U ∧ pole ∈ U ∧
      ∀ t : unitInterval, ∀ q ∈ U, sphereMotion pole m (t, q) = q :=
  ⟨poleNeighborhood pole m, poleNeighborhood_isOpen pole m,
    pole_mem_poleNeighborhood pole m, sphereMotion_fixed_poleNeighborhood pole m⟩

/-- One concrete open strand in the actual unit three-sphere. -/
def sphereStrand (pole : S3) (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) : S3 :=
  embeddingAt pole (strand φ i s)

/-- The transported phase-shrinking movie, including the straight collars. -/
def sphereCancelledMovie (pole : S3) (m : ℕ) (u : ℝ) (i : Fin 2) (s : ℝ) : S3 :=
  embeddingAt pole (cancelledMovie m u i s)

/-- The real Euclidean formula determines the action at every time, every
source label, and every real axial parameter. -/
theorem sphereMotion_strand (pole : S3) (m : ℕ) (t : unitInterval)
    (i : Fin 2) (s : ℝ) :
    sphereMotion pole m (t, sphereStrand pole (cancelledPhase m) i s) =
      sphereCancelledMovie pole m (Real.smoothTransition (t : ℝ)) i s := by
  rw [sphereStrand, sphereMotion_apply_embedding,
    TwistCancellationMotion.motion_apply, TwistCancellationMotion.forward_strand]
  rfl

/-- The final genuine S³ diffeomorphism sends the full open strand to its
straight coordinate strand with the same source label. -/
theorem sphereMotion_final_strand (pole : S3) (m : ℕ) (i : Fin 2) (s : ℝ) :
    (sphereMotion pole m).final (sphereStrand pole (cancelledPhase m) i s) =
      embeddingAt pole ![s, strandSign i, 0] := by
  rw [TauCeti.Diffeotopy.final_apply, sphereStrand, sphereMotion_apply_embedding]
  change embeddingAt pole ((TwistCancellationMotion.motion m).final
    (strand (cancelledPhase m) i s)) = _
  rw [TwistCancellationMotion.motion_final_strand]

/-- The actual image set of a single sphere strand. -/
def strandImage (pole : S3) (φ : ℝ → ℝ) (i : Fin 2) : Set S3 :=
  range (sphereStrand pole φ i)

/-- The actual image set of a single frame of the transported movie. -/
def movieImage (pole : S3) (m : ℕ) (u : ℝ) (i : Fin 2) : Set S3 :=
  range (sphereCancelledMovie pole m u i)

/-- The action on a whole strand image is equality of actual subsets of S³. -/
theorem sphereMotion_strandImage (pole : S3) (m : ℕ) (t : unitInterval) (i : Fin 2) :
    (sphereMotion pole m).timeSlice t '' strandImage pole (cancelledPhase m) i =
      movieImage pole m (Real.smoothTransition (t : ℝ)) i := by
  ext q
  simp only [strandImage, movieImage, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, (sphereMotion_strand pole m t i s).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨sphereStrand pole (cancelledPhase m) i s, ⟨s, rfl⟩,
      sphereMotion_strand pole m t i s⟩

/-- The actual union of the two open sphere strands, with both source labels. -/
def tangleImage (pole : S3) (φ : ℝ → ℝ) : Set S3 :=
  range (fun p : Fin 2 × ℝ => sphereStrand pole φ p.1 p.2)

/-- The actual union of both open strands at one movie frame. -/
def movieTangleImage (pole : S3) (m : ℕ) (u : ℝ) : Set S3 :=
  range (fun p : Fin 2 × ℝ => sphereCancelledMovie pole m u p.1 p.2)

/-- The actual union of both straight open coordinate strands in S³. -/
def straightTangleImage (pole : S3) : Set S3 :=
  range (fun p : Fin 2 × ℝ => embeddingAt pole ![p.2, strandSign p.1, 0])

/-- Both actual strand images move together under the same ambient motion. -/
theorem sphereMotion_tangleImage (pole : S3) (m : ℕ) (t : unitInterval) :
    (sphereMotion pole m).timeSlice t '' tangleImage pole (cancelledPhase m) =
      movieTangleImage pole m (Real.smoothTransition (t : ℝ)) := by
  ext q
  simp only [tangleImage, movieTangleImage, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (sphereMotion_strand pole m t p.1 p.2).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨sphereStrand pole (cancelledPhase m) p.1 p.2, ⟨p, rfl⟩,
      sphereMotion_strand pole m t p.1 p.2⟩

/-- The genuine final S³ diffeomorphism straightens the entire actual open
two-strand image, rather than only a finite list of sample points. -/
theorem sphereMotion_final_tangleImage (pole : S3) (m : ℕ) :
    (sphereMotion pole m).final '' tangleImage pole (cancelledPhase m) =
      straightTangleImage pole := by
  ext q
  simp only [tangleImage, straightTangleImage, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (sphereMotion_final_strand pole m p.1 p.2).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨sphereStrand pole (cancelledPhase m) p.1 p.2, ⟨p, rfl⟩,
      sphereMotion_final_strand pole m p.1 p.2⟩

end KnotHolonomy.Family.TwistSphereMotion
