import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction
import KnotHolonomy.Unknotting.DiagramEquivalence.CompactParametricMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie

/-!
# Actual compactly supported planar motion realizing diagram translation

The literal plane translation is an actual smooth diffeomorphism. It is not
claimed to have compact support. Its time-preserving spacetime shear has a
jointly smooth actual inverse. The compact interval motion theorem extends
that track on any prescribed compact plane set to an actual identity-based
plane diffeotopy with one compact spatial support.

Applying this to the compact image of an actual diagram constructs an allowed
planar free generator. The endpoint curve and every source-pair over choice
agree with the literal translated diagram. Thus translation is unconditionally
free for actual diagrams; no Reidemeister completeness or desired free
equivalence is an input.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace PlaneTranslationMove

/-- The actual smooth plane translation and its actual inverse subtraction. -/
def translation (v : Plane) : Plane ≃ₘ[ℝ] Plane where
  toFun := fun x => x + v
  invFun := fun x => x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] theorem translation_apply (v x : Plane) : translation v x = x + v := rfl

/-- The actual joint time track of translations. -/
def spacetimeForward (v : Plane) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1, p.2 + p.1 • v)

/-- The actual inverse joint time track. -/
def spacetimeInverse (v : Plane) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1, p.2 - p.1 • v)

theorem spacetimeForward_contDiff (v : Plane) : ContDiff ℝ ∞ (spacetimeForward v) :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const))

theorem spacetimeInverse_contDiff (v : Plane) : ContDiff ℝ ∞ (spacetimeInverse v) :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul contDiff_const))

/-- A genuine whole-spacetime open partial homeomorphism, preserving time.
This is an input track for compact extension, not a compact-support claim. -/
def spacetimeTranslation (v : Plane) : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane) where
  toFun := spacetimeForward v
  invFun := spacetimeInverse v
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' p _ := Prod.ext rfl (add_sub_cancel_right p.2 (p.1 • v))
  right_inv' p _ := Prod.ext rfl (sub_add_cancel p.2 (p.1 • v))
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (spacetimeForward_contDiff v).continuous.continuousOn
  continuousOn_invFun := (spacetimeInverse_contDiff v).continuous.continuousOn

/-- An actual identity-based compactly supported plane diffeotopy agrees with
literal translation on the entire prescribed compact set at its endpoint. -/
theorem exists_compact_translation_motion (K : Set Plane) (hK : IsCompact K) (v : Plane) :
    ∃ (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (L : Set Plane),
      IsCompact L ∧ (∀ t x, x ∉ L → Φ (t, x) = x) ∧
      ∀ x ∈ K, Φ.final x = x + v := by
  let A := spacetimeTranslation v
  have hsource : Icc (-1 : ℝ) 2 ×ˢ K ⊆ A.source := fun _ _ => mem_univ _
  obtain ⟨ρ, L, hL, _, _, _, _, _, hmove, hpath⟩ :=
    CompactParametricMotion.exists_compact_interval_motion A
      (spacetimeForward_contDiff v).contDiffOn (spacetimeInverse_contDiff v).contDiffOn
      (fun _ _ => rfl) (-1) 2 (by constructor <;> norm_num) K hK hsource
      univ isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨Φ, hfix, hfinal⟩ := hpath 1
  refine ⟨Φ, L, hL, hfix, ?_⟩
  intro x hx
  rw [hfinal]
  have hm := hmove 1 (by constructor <;> norm_num) x hx
  change ρ 1 (x + (0 : ℝ) • v) = x + (1 : ℝ) • v at hm
  simpa only [zero_smul, add_zero, one_smul] using hm

end PlaneTranslationMove
namespace Diagram
open PlaneTranslationMove

/-- The full image of an actual diagram is compact. -/
theorem curve_range_isCompact (D : Diagram) : IsCompact (range D.curve) :=
  isCompact_range D.smooth.continuous

/-- Literal translation of an actual diagram is free through an actual
compactly supported plane motion constructed on its complete image. -/
theorem freeEquiv_translate (D : Diagram) (v : Plane) :
    FreeEquiv D (D.mapPlane (translation v)) := by
  obtain ⟨Φ, L, hL, hfix, hmove⟩ :=
    exists_compact_translation_motion (range D.curve) D.curve_range_isCompact v
  apply FreeStep.freeEquiv
  apply FreeStep.planar
  refine {
    motion := Φ
    support := L
    support_compact := hL
    fixed_off_support := hfix
    curve_eq := ?_
    over_eq := ?_
  }
  · intro x
    simpa only [mapPlane_curve, translation_apply] using
      (hmove (D.curve x) (mem_range_self x)).symm
  · intro c
    change D.over (D.mapPlaneDouble (translation v) c) = D.over _
    apply congrArg D.over
    apply Subtype.ext
    rfl

end Diagram
namespace CompatibleHeight
open PlaneTranslationMove

/-- Translation preserves the actual compatible height and every crossing order. -/
theorem mapPlane_translation {D : Diagram} {height : Circle → ℝ}
    (hD : CompatibleHeight D height) (v : Plane) :
    CompatibleHeight (D.mapPlane (translation v)) height := by
  refine ⟨hD.smooth, ?_⟩
  intro c
  exact hD.order (D.mapPlaneDouble (translation v) c)

end CompatibleHeight
namespace PlaneTranslationMove

/-- Actual endpoint diagrams differing by a constant translation and sharing
one actual compatible height are freely equivalent, with no desired free
relation among the input assumptions. -/
theorem freeEquiv_of_translate_curve_compatible_height (D E : Diagram) (v : Plane)
    (hcurve : ∀ x, E.curve x = D.curve x + v) {height : Circle → ℝ}
    (hD : CompatibleHeight D height) (hE : CompatibleHeight E height) : FreeEquiv D E := by
  have hc : ∀ x, E.curve x = (D.mapPlane (translation v)).curve x := by
    intro x
    simpa only [Diagram.mapPlane_curve, translation_apply] using hcurve x
  exact (D.freeEquiv_translate v).trans
    (RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height _ _ hc
      (hD.mapPlane_translation v) hE)

end PlaneTranslationMove
end KnotHolonomy.Unknotting.DiagramEquivalence

