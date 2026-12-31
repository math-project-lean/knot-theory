import KnotHolonomy.Unknotting.DiagramEquivalence.CuspGlobalDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspDiskIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspMove

/-!
# Actual localized RI endpoints are freely equivalent

The actual generic RI event constructs annular Diagram families with literal
central spatial height. Disk isolation and the actual cusp height order then
construct all fields of one common collared attachment. The fixed RI generator
and the two actual annular free equivalences complete the localized move.
The original movie-endpoint to source-time-localized bridge remains separate.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspActualCollaredMove
open Reidemeister CuspNormalization CuspPhysicalGluing CuspGlobalDiagram
  PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
attribute [local instance] Classical.propDecidable

/-- Positive physical source scaling preserves the actual RI over order. -/
theorem riOver_scale (b : Bool) (δ : ℝ) (hδ : 0 < δ) (s t : ℝ) :
    riOver b 0 (δ*s) 0 (δ*t) = riOver b 0 s 0 t := by
  simp only [riOver, mul_lt_mul_iff_right₀ hδ]

/-- Common actual separating height fixes all shared ordered source-pair
labels, including exterior pairs with one point inside a source arc. -/
theorem over_eq_of_shared_height (D E : Diagram) (η : Circle → ℝ)
    (hD : CompatibleHeight D η) (hE : CompatibleHeight E η)
    (c : OrderedDouble D.curve) (d : OrderedDouble E.curve) (hc : c.val = d.val) :
    D.over c = E.over d := by
  apply Bool.eq_iff_iff.mpr
  rw [← hD.order c, ← hE.order d]
  simp only [hc]

/-- Actual height order determines the raw local RI label for every actual
ordered double pair of the given endpoint Diagram. -/
theorem local_over_of_height_order (D : Diagram) (η : Circle → ℝ)
    (hD : CompatibleHeight D η) (w : SourceWindow) (b : Bool)
    (horder : ∀ s ∈ Ioo (-10 : ℝ) 10, ∀ t ∈ Ioo (-10 : ℝ) 10, s ≠ t →
      (η (w.chart s) > η (w.chart t) ↔ riOver b 0 s 0 t = true))
    (s t : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (ht : t ∈ Ioo (-10 : ℝ) 10)
    (c : OrderedDouble D.curve) (hc : c.val = (w.innerArc.chart s, w.innerArc.chart t)) :
    D.over c = riOver b 0 s 0 t := by
  have hn : s ≠ t := by
    intro he
    apply c.property.1
    rw [hc]
    simp only [he]
  apply Bool.eq_iff_iff.mpr
  rw [← hD.order c]
  simpa only [hc, SourceWindow.innerArc_apply] using horder s hs t ht hn

section ActualEvent
variable {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (t₀ : ℝ) (p : Circle) (hp : CuspEvent H a t₀ p)

include hH hp

/-- One actual Boolean RI over choice works on the entire literal source
window for every sufficiently small positive physical scale. It is derived
from the central spatial immersion and the actual projected cusp. -/
theorem exists_scaled_riOver_label
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : Bool, ∀ δ, 0 < δ → δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = p * Circle.exp (δ*u)) →
      ∀ s ∈ Ioo (-10 : ℝ) 10, ∀ t ∈ Ioo (-10 : ℝ) 10, s ≠ t →
        (centralHeight H a t₀ (w.chart s) > centralHeight H a t₀ (w.chart t) ↔
          riOver b 0 s 0 t = true) := by
  let S : ℝ × Circle → Space := fun q => perturb H a t₀ q.2
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ S :=
    (spaceSlice_contMDiff hH a t₀).comp contMDiff_snd
  have hc : angularTangent (fun x => PlanarLift.projection (S (0, x))) p = 0 := hp
  obtain ⟨r, hr, b, ho⟩ := CuspHeightOrder.exists_ri_height_label hs
    (hemb.isImmersion.isDiffImmersionAt (by simp) p) hc
  refine ⟨r/20, by positivity, b, ?_⟩
  intro δ hδ hsmall w he s hs t ht hn
  have hbound (u : ℝ) (hu : u ∈ Ioo (-10 : ℝ) 10) : δ*u ∈ Ioo (-r) r := by
    apply abs_lt.mp
    rw [abs_mul, abs_of_pos hδ]
    have hb := mul_lt_mul_of_pos_left (abs_lt.mpr hu) hδ
    have hds : δ*20 < r := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mp hsmall
    nlinarith
  have hne : δ*s ≠ δ*t := fun heq => hn (mul_left_cancel₀ (ne_of_gt hδ) heq)
  have hl := ho 0 (by simpa using hr) (δ*s) (hbound s hs) (δ*t) (hbound t ht) hne
  simpa only [S, centralHeight, he s, he t, riOver_scale b δ hδ s t] using hl

variable (hg : GoodSeparated H a) (ht : t₀ ∈ Ioo (0 : ℝ) 1)
include hg ht

/-- Every sufficiently small actual source-time-localized RI before/after
pair consists of genuine Diagrams with literal central height and is freely
equivalent. The common collared attachment and both annular links are outputs
of actual constructions, not input certificates. -/
theorem exists_localized_ri_freeEquiv
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ h : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p),
      ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r → ∃ w : SourceWindow,
        (∀ u, w.chart u = p * Circle.exp (δ*u)) ∧ ∃ D E : Diagram,
          (∀ x, D.curve x = localizedCurve h δ w (beforeTime, x)) ∧
          (∀ x, E.curve x = localizedCurve h δ w (afterTime, x)) ∧
          CompatibleHeight D (centralHeight H a t₀) ∧
          CompatibleHeight E (centralHeight H a t₀) ∧ FreeEquiv D E := by
  obtain ⟨h, rg, hrg, hfamilies⟩ := exists_annular_diagram_families hH hg t₀ ht p hp hemb
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (actualPlaneMovie H a) :=
    planeFamily_contMDiff hH a
  obtain ⟨rd, hrd, hisolation⟩ := CuspDiskIsolation.exists_physical_disk_isolation
    (actualPlaneMovie H a) t₀ p hF h (critical_fibre_singleton hH hg t₀ ht p hp)
  obtain ⟨rm, hrm, hmove⟩ := CollaredCuspMove.exists_freeEquiv_of_collaredAttachment
    (normalizedFamily_normalized h)
  obtain ⟨rh, hrh, b, hlabels⟩ := exists_scaled_riOver_label hH t₀ p hp hemb
  refine ⟨h, min rg (min rd (min rm rh)), lt_min hrg (lt_min hrd (lt_min hrm hrh)), ?_⟩
  intro δ hδ hsmall
  have hgδ : δ < rg := hsmall.trans_le (min_le_left _ _)
  have hdδ : δ < rd := hsmall.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hmδ : |δ| < rm := by
    rw [abs_of_pos hδ]
    exact hsmall.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hhδ : δ < rh :=
    hsmall.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨w, he, hfam⟩ := hfamilies δ hδ hgδ
  obtain ⟨Db, hDb, hhDb, hfreeDb⟩ := hfam beforeTime (Or.inl rfl)
  obtain ⟨Da, hDa, hhDa, hfreeDa⟩ := hfam afterTime (Or.inr rfl)
  have horder := hlabels δ hδ hhδ w he
  have W : CollaredCuspMove.CollaredAttachment (normalizedFamily h) δ b (Db 1) (Da 1) := by
    refine {
      planeChart := planeChart h δ (ne_of_gt hδ)
      sourceArc := w.innerArc
      before_eq := ?_
      after_eq := ?_
      no_other_strands := ?_
      exterior_eq := ?_
      exterior_over := ?_
      before_over := ?_
      after_over := ?_ }
    · intro s hs
      rw [hDb 1]
      exact curve_innerArc h δ (ne_of_gt hδ) w he beforeTime s hs
    · intro s hs
      rw [hDa 1]
      exact curve_innerArc h δ (ne_of_gt hδ) w he afterTime s hs
    · intro x hx
      rcases hx with hb | ha
      · apply hisolation δ hδ hdδ w he beforeTime (Or.inl rfl) 1 (by norm_num) x
        simpa [hDb 1 x, endpointCurve] using hb
      · apply hisolation δ hδ hdδ w he afterTime (Or.inr rfl) 1 (by norm_num) x
        simpa [hDa 1 x, endpointCurve] using ha
    · intro x hx
      rw [hDa 1, hDb 1]
      exact curve_common_off_innerArc h δ (ne_of_gt hδ) w he 1 afterTime beforeTime x hx
    · intro c d hv _
      exact over_eq_of_shared_height (Db 1) (Da 1) (centralHeight H a t₀) (hhDb 1) (hhDa 1) c d hv
    · intro s t hs ht c hc
      exact local_over_of_height_order (Db 1) (centralHeight H a t₀) (hhDb 1) w b horder s t hs ht c hc
    · intro s t hs ht c hc
      exact local_over_of_height_order (Da 1) (centralHeight H a t₀) (hhDa 1) w b horder s t hs ht c hc
  have hri : FreeEquiv (Db 1) (Da 1) := hmove δ hmδ b (Db 1) (Da 1) ⟨W⟩
  refine ⟨w, he, Db 0, Da 0, ?_, ?_, hhDb 0, hhDa 0,
    hfreeDb.trans (hri.trans hfreeDa.symm)⟩
  · intro x
    rw [hDb 0]
    exact curve_lambda_zero h δ (ne_of_gt hδ) w beforeTime x
  · intro x
    rw [hDa 0]
    exact curve_lambda_zero h δ (ne_of_gt hδ) w afterTime x

end ActualEvent
end KnotHolonomy.Unknotting.DiagramEquivalence.CuspActualCollaredMove


