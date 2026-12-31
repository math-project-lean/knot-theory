import KnotHolonomy.Geometry.CollaredCrossingAttachment
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Actual time reversal and source reparametrization of crossing events

Both constructions prove every frozen CrossingHomotopy field. Source circle
reparametrization uses its actual inverse on the branch paths; no extension
of that circle diffeomorphism over the source disk is assumed or constructed.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.CrossingHomotopyTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry

variable {K L : Representative}

private theorem neg_mem_crossingInterval {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    -t ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> linarith [ht.1, ht.2]

private theorem hasDerivAt_comp_neg (f : ℝ → AmbientFour) (v : AmbientFour)
    (h : HasDerivAt f v 0) : HasDerivAt (fun t => f (-t)) (-v) 0 := by
  simpa [Function.comp_def] using
    h.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)

/-- Multiplication of the third actual event direction by the unit -1 preserves independence. -/
theorem linearIndependent_neg_third (a b c : AmbientFour)
    (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![a, b, -c] := by
  let w : Fin 3 → ℝˣ := ![1, 1, -1]
  have hs := h.units_smul w
  have he : (w • (![a, b, c] : Fin 3 → AmbientFour)) = ![a, b, -c] := by
    funext i
    fin_cases i <;> simp [w, Units.smul_def]
  simpa only [he] using hs

/-- Genuine reversal of the actual crossing movie, including its actual event velocities. -/
def reverse (H : CrossingHomotopy K L) : CrossingHomotopy L K where
  family := fun t z => H.family (-t) z
  smooth := H.smooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  source := fun z => by simpa using H.target z
  target := fun z => by simpa using H.source z
  regular := fun t ht z => H.regular (-t) (neg_mem_crossingInterval ht) z
  injective_off_event := fun t ht hn =>
    H.injective_off_event (-t) (neg_mem_crossingInterval ht) (neg_ne_zero.mpr hn)
  first := H.first
  second := H.second
  distinct := H.distinct
  double_point := by simpa only [neg_zero] using H.double_point
  only_double_pair := by
    intro x y hxy h
    exact H.only_double_pair x y hxy (by simpa only [neg_zero] using h)
  firstCurve := H.firstCurve
  secondCurve := H.secondCurve
  firstCurve_smooth := H.firstCurve_smooth
  secondCurve_smooth := H.secondCurve_smooth
  firstCurve_zero := H.firstCurve_zero
  secondCurve_zero := H.secondCurve_zero
  firstTangent := H.firstTangent
  secondTangent := H.secondTangent
  firstVelocity := -H.firstVelocity
  secondVelocity := -H.secondVelocity
  firstTangent_deriv := by simpa only [neg_zero] using H.firstTangent_deriv
  secondTangent_deriv := by simpa only [neg_zero] using H.secondTangent_deriv
  firstVelocity_deriv := hasDerivAt_comp_neg _ _ H.firstVelocity_deriv
  secondVelocity_deriv := hasDerivAt_comp_neg _ _ H.secondVelocity_deriv
  transverse := by
    simpa only [neg_sub_neg, neg_sub] using
      linearIndependent_neg_third H.firstTangent H.secondTangent
        (H.firstVelocity - H.secondVelocity) H.transverse

@[simp] theorem reverse_family (H : CrossingHomotopy K L) (t : ℝ) (z : Circle) :
    (reverse H).family t z = H.family (-t) z := rfl

@[simp] theorem reverse_firstVelocity (H : CrossingHomotopy K L) :
    (reverse H).firstVelocity = -H.firstVelocity := rfl

@[simp] theorem reverse_secondVelocity (H : CrossingHomotopy K L) :
    (reverse H).secondVelocity = -H.secondVelocity := rfl

/-- Genuine source-circle diffeomorphism transport of the entire actual crossing movie. -/
def precomp (H : CrossingHomotopy K L) (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    CrossingHomotopy (K.compDiffeomorph e) (L.compDiffeomorph e) where
  family := fun t z => H.family t (e z)
  smooth := H.smooth.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))
  source := fun z => by simpa using H.source (e z)
  target := fun z => by simpa using H.target (e z)
  regular := by
    intro t ht z
    exact (H.regular t ht (e z)).comp
      ((e.isLocalDiffeomorph z).isDiffImmersionAt (by simp))
  injective_off_event := fun t ht hn => (H.injective_off_event t ht hn).comp e.injective
  first := e.symm H.first
  second := e.symm H.second
  distinct := by
    intro h
    exact H.distinct (by simpa using congrArg e h)
  double_point := by simpa using H.double_point
  only_double_pair := by
    intro x y hxy h
    have hne : e x ≠ e y := fun he => hxy (e.injective he)
    rcases H.only_double_pair (e x) (e y) hne h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using congrArg e.symm h1, by simpa using congrArg e.symm h2⟩
    · exact Or.inr ⟨by simpa using congrArg e.symm h1, by simpa using congrArg e.symm h2⟩
  firstCurve := fun s => e.symm (H.firstCurve s)
  secondCurve := fun s => e.symm (H.secondCurve s)
  firstCurve_smooth := e.symm.contMDiff.comp H.firstCurve_smooth
  secondCurve_smooth := e.symm.contMDiff.comp H.secondCurve_smooth
  firstCurve_zero := congrArg e.symm H.firstCurve_zero
  secondCurve_zero := congrArg e.symm H.secondCurve_zero
  firstTangent := H.firstTangent
  secondTangent := H.secondTangent
  firstVelocity := H.firstVelocity
  secondVelocity := H.secondVelocity
  firstTangent_deriv := by simpa using H.firstTangent_deriv
  secondTangent_deriv := by simpa using H.secondTangent_deriv
  firstVelocity_deriv := by simpa using H.firstVelocity_deriv
  secondVelocity_deriv := by simpa using H.secondVelocity_deriv
  transverse := H.transverse

@[simp] theorem precomp_family (H : CrossingHomotopy K L)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (t : ℝ) (z : Circle) :
    (precomp H e).family t z = H.family t (e z) := rfl

@[simp] theorem precomp_first (H : CrossingHomotopy K L)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) : (precomp H e).first = e.symm H.first := rfl

@[simp] theorem precomp_second (H : CrossingHomotopy K L)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) : (precomp H e).second = e.symm H.second := rfl

/-- The actual branch and time derivatives are unchanged by inverse-path source transport. -/
theorem precomp_event_vectors (H : CrossingHomotopy K L)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    (precomp H e).firstTangent = H.firstTangent ∧
      (precomp H e).secondTangent = H.secondTangent ∧
      (precomp H e).firstVelocity = H.firstVelocity ∧
      (precomp H e).secondVelocity = H.secondVelocity := ⟨rfl, rfl, rfl, rfl⟩

/-- The actual source reparametrization preserves the witnessed crossing relation. -/
theorem representativeCrossing_precomp (h : RepresentativeCrossing K L)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    RepresentativeCrossing (K.compDiffeomorph e) (L.compDiffeomorph e) := by
  rcases h with h | h
  · obtain ⟨H⟩ := h
    exact Or.inl ⟨precomp H e⟩
  · obtain ⟨H⟩ := h
    exact Or.inr ⟨precomp H e⟩

/-- Either witnessed time direction gives an actual target disk with exactly one added image. -/
theorem exists_disk_after_representativeCrossing (D : ImmersedDisk K)
    (h : RepresentativeCrossing K L) :
    ∃ D' : ImmersedDisk L, totalDoublePointCount D' = totalDoublePointCount D + 1 := by
  rcases h with h | h
  · obtain ⟨H⟩ := h
    exact CollaredCrossingAttachment.exists_disk_after_crossing D H
  · obtain ⟨H⟩ := h
    exact CollaredCrossingAttachment.exists_disk_after_crossing D (reverse H)

/-- The symmetric actual disk-existence step, also with exactly one added actual double image. -/
theorem exists_disk_before_representativeCrossing (D : ImmersedDisk L)
    (h : RepresentativeCrossing K L) :
    ∃ D' : ImmersedDisk K, totalDoublePointCount D' = totalDoublePointCount D + 1 :=
  exists_disk_after_representativeCrossing D h.symm

/-- Existence of actual collared immersed disks is preserved across either crossing direction. -/
theorem nonempty_immersedDisk_iff_of_representativeCrossing
    (h : RepresentativeCrossing K L) : Nonempty (ImmersedDisk K) ↔ Nonempty (ImmersedDisk L) := by
  constructor
  · rintro ⟨D⟩
    obtain ⟨D', _⟩ := exists_disk_after_representativeCrossing D h
    exact ⟨D'⟩
  · rintro ⟨D⟩
    obtain ⟨D', _⟩ := exists_disk_before_representativeCrossing D h
    exact ⟨D'⟩

end KnotHolonomy.Geometry.CrossingHomotopyTransport