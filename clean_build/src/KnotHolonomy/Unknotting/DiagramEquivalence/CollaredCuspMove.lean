import KnotHolonomy.Unknotting.DiagramEquivalence.CuspArcDeformation
import KnotHolonomy.Unknotting.DiagramEquivalence.SourceArcDiffeomorphism
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction

/-!
# Fixed RI reduction for actual collared cusp attachments

The local normalized cusp supplies actual source changes and plane motions.
This module extends those source changes through a genuine source arc and
constructs genuine normalized endpoint Diagrams. An explicit common collared
attachment is then converted into the fixed RI generator of DiagramMoves.

The attachment below specifies actual endpoint curves, an isolated disk,
common exterior data, and local crossing choices. It does not contain a
FreeEquiv field or an RI-classification field. Obtaining this common attachment
from an arbitrary generic cusp movie remains a separate open obligation.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspMove

open Reidemeister CuspBlowup CollaredCuspArcStability CuspArcDeformation

abbrev PlaneDiffeomorphism := Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane

/-- Actual common endpoint attachment, expressed only in raw planar data. -/
structure CollaredAttachment (γ : ℝ × ℝ → Plane) (δ : ℝ) (b : Bool)
    (D E : Diagram) where
  planeChart : PlaneDiffeomorphism
  sourceArc : SourceArc
  before_eq : ∀ s, s ∈ Ioo (-10 : ℝ) 10 →
    D.curve (sourceArc.chart s) = planeChart (arc γ beforeTime (δ, s))
  after_eq : ∀ s, s ∈ Ioo (-10 : ℝ) 10 →
    E.curve (sourceArc.chart s) = planeChart (arc γ afterTime (δ, s))
  no_other_strands : ∀ x,
    D.curve x ∈ planeChart '' modelDisk ∨ E.curve x ∈ planeChart '' modelDisk →
    x ∈ sourceArc.chart.target
  exterior_eq : ∀ x, x ∉ sourceArc.chart.target → E.curve x = D.curve x
  exterior_over : ∀ (c : OrderedDouble D.curve) (d : OrderedDouble E.curve),
    c.val = d.val → D.curve c.val.1 ∉ planeChart '' modelDisk → D.over c = E.over d
  before_over : ∀ s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
    ∀ c : OrderedDouble D.curve,
      c.val = (sourceArc.chart s, sourceArc.chart t) → D.over c = riOver b 0 s 0 t
  after_over : ∀ s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
    ∀ c : OrderedDouble E.curve,
      c.val = (sourceArc.chart s, sourceArc.chart t) → E.over c = riOver b 0 s 0 t

section Endpoint

variable {γ : ℝ × ℝ → Plane} {τ δ : ℝ}

/-- The inverse normalization transported through the common plane chart.
Its initial slice remains the identity even when that chart reflects the plane. -/
def endpointMotion (e : PlaneDiffeomorphism) (N : EndpointNormalization γ τ δ) :
    TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane :=
  N.motion.symm.transDiffeomorph e

@[simp] theorem endpointMotion_final (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) (y : Plane) :
    (endpointMotion e N).final y = e (N.motion.final.symm (e.symm y)) := by
  change e (N.motion.symm (1, e.symm y)) = _
  rfl

theorem endpointMotion_fixed (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) (t : unitInterval) (y : Plane)
    (hy : y ∉ e '' N.support) : endpointMotion e N (t, y) = y := by
  have hs : e.symm y ∉ N.support := fun h => hy ⟨e.symm y, h, e.apply_symm_apply y⟩
  have hf : N.motion.timeSlice t (e.symm y) = e.symm y := N.motion_fixed t _ hs
  have hi : (N.motion.timeSlice t).symm (e.symm y) = e.symm y := by
    apply (N.motion.timeSlice t).injective
    exact ((N.motion.timeSlice t).apply_symm_apply _).trans hf.symm
  change e ((N.motion.timeSlice t).symm (e.symm y)) = y
  rw [hi, e.apply_symm_apply]

theorem endpointMotion_fixed_outside_disk (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) (t : unitInterval) (y : Plane)
    (hy : y ∉ e '' modelDisk) : endpointMotion e N (t, y) = y :=
  endpointMotion_fixed e N t y (fun h => hy (image_mono N.support_in_disk h))

/-- Actual source change on the circle, using the fixed source collar. -/
def endpointSource (a : SourceArc) (N : EndpointNormalization γ τ δ) :
    Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  SourceArcDiffeomorphism.extend a N.source N.source_fixed

/-- Genuine endpoint Diagram, with all geometry transported by actual maps. -/
def normalized (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) : Diagram :=
  (D.reparam (endpointSource a N)).mapPlane (endpointMotion e N).final

/-- The normalizing maps give the independent source and plane generators. -/
theorem freeEquiv_normalized (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) : FreeEquiv D (normalized D a e N) := by
  exact (D.freeEquiv_reparam (endpointSource a N)).trans
    ((D.reparam (endpointSource a N)).mapPlane_freeEquiv (endpointMotion e N)
      (e '' N.support) (N.support_compact.image e.contMDiff.continuous)
      (endpointMotion_fixed e N))

/-- Exact fixed-template curve equality after the constructed normalization. -/
theorem normalized_chart (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ)
    (hcurve : ∀ s, s ∈ Ioo (-10 : ℝ) 10 →
      D.curve (a.chart s) = e (arc γ τ (δ, s)))
    (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    (normalized D a e N).curve (a.chart s) = e (riTemplate τ 0 s) := by
  have he : N.source s ∈ Ioo (-10 : ℝ) 10 := by
    simpa only [a.source_eq] using
      SourceArcDiffeomorphism.mapsTo_source a N.source N.source_fixed
        (by simpa only [a.source_eq] using hs)
  change (endpointMotion e N).final (D.curve (endpointSource a N (a.chart s))) = _
  rw [endpointSource, SourceArcDiffeomorphism.extend_chart _ _ _ _ hs,
    hcurve _ he, endpointMotion_final, e.symm_apply_apply, ← N.curve_eq,
    N.motion.final.symm_apply_apply]

/-- Outside the actual arc, isolation makes both actual maps fix the curve. -/
theorem normalized_off_target (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ)
    (hisolated : ∀ x, D.curve x ∈ e '' modelDisk → x ∈ a.chart.target)
    (x : Circle) (hx : x ∉ a.chart.target) :
    (normalized D a e N).curve x = D.curve x := by
  change endpointMotion e N (1, D.curve (endpointSource a N x)) = _
  rw [endpointSource, SourceArcDiffeomorphism.extend_fixed _ _ _ _ hx]
  exact endpointMotion_fixed_outside_disk e N 1 _ (fun h => hx (hisolated x h))

/-- Pull the actual double pair through both actual normalization maps. -/
def normalizedDouble (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ)
    (c : OrderedDouble (normalized D a e N).curve) : OrderedDouble D.curve :=
  DiagramReparametrization.reparamDouble D (endpointSource a N)
    ((D.reparam (endpointSource a N)).mapPlaneDouble (endpointMotion e N).final c)

@[simp] theorem normalized_over (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ)
    (c : OrderedDouble (normalized D a e N).curve) :
    (normalized D a e N).over c = D.over (normalizedDouble D a e N c) := rfl

/-- The actual real source change preserves the RI crossing order. -/
theorem riOver_source (N : EndpointNormalization γ τ δ) (b : Bool) (s t : ℝ) :
    riOver b 0 (N.source s) 0 (N.source t) = riOver b 0 s 0 t := by
  simp only [riOver, (SourceArcDiffeomorphism.strictMono N.source N.source_fixed).lt_iff_lt]

/-- A point with normalized image outside the model disk is fixed by the
source change; its raw and normalized plane images are equal. -/
theorem normalized_exterior_point (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) (hτ : |τ| ≤ 1/4)
    (hcurve : ∀ s, s ∈ Ioo (-10 : ℝ) 10 →
      D.curve (a.chart s) = e (arc γ τ (δ, s)))
    (x : Circle) (hx : (normalized D a e N).curve x ∉ e '' modelDisk) :
    endpointSource a N x = x ∧ (normalized D a e N).curve x = D.curve x := by
  have hsource : endpointSource a N x = x := by
    by_cases ht : x ∈ a.chart.target
    · let s := a.chart.symm x
      have hs : s ∈ Ioo (-10 : ℝ) 10 := by
        simpa only [a.source_eq] using a.chart.map_target ht
      have hxs : a.chart s = x := a.chart.right_inv ht
      have hbound : 3/2 < |s| := by
        by_contra hbad
        have hmem := template_mem_modelDisk τ s hτ (le_of_not_gt hbad)
        apply hx
        refine ⟨riTemplate τ 0 s, hmem, ?_⟩
        exact (normalized_chart D a e N hcurve s hs).symm.trans (congrArg _ hxs)
      rw [← hxs, endpointSource, SourceArcDiffeomorphism.extend_chart _ _ _ _ hs,
        N.source_fixed s (by linarith)]
    · exact SourceArcDiffeomorphism.extend_fixed a N.source N.source_fixed x ht
  refine ⟨hsource, ?_⟩
  have heq : (normalized D a e N).curve x = (endpointMotion e N).final (D.curve x) := by
    change (endpointMotion e N).final (D.curve (endpointSource a N x)) = _
    rw [hsource]
  have hraw : D.curve x ∉ e '' modelDisk := by
    intro hmem
    have hfixed := endpointMotion_fixed_outside_disk e N 1 _ hx
    have hinv : D.curve x = (normalized D a e N).curve x := by
      apply (endpointMotion e N).final.injective
      exact heq.symm.trans hfixed.symm
    exact hx (hinv ▸ hmem)
  rw [heq]
  exact endpointMotion_fixed_outside_disk e N 1 _ hraw

/-- The raw local crossing choices transport to the same fixed RI choices. -/
theorem normalized_local_over (D : Diagram) (a : SourceArc) (e : PlaneDiffeomorphism)
    (N : EndpointNormalization γ τ δ) (b : Bool)
    (hover : ∀ s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
      ∀ c : OrderedDouble D.curve,
        c.val = (a.chart s, a.chart t) → D.over c = riOver b 0 s 0 t)
    (s t : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (ht : t ∈ Ioo (-10 : ℝ) 10)
    (c : OrderedDouble (normalized D a e N).curve)
    (hc : c.val = (a.chart s, a.chart t)) :
    (normalized D a e N).over c = riOver b 0 s 0 t := by
  have hes : N.source s ∈ Ioo (-10 : ℝ) 10 := by
    simpa only [a.source_eq] using
      SourceArcDiffeomorphism.mapsTo_source a N.source N.source_fixed
        (by simpa only [a.source_eq] using hs)
  have het : N.source t ∈ Ioo (-10 : ℝ) 10 := by
    simpa only [a.source_eq] using
      SourceArcDiffeomorphism.mapsTo_source a N.source N.source_fixed
        (by simpa only [a.source_eq] using ht)
  rw [normalized_over]
  refine (hover _ _ hes het (normalizedDouble D a e N c) ?_).trans
    (riOver_source N b s t)
  change (endpointSource a N c.val.1, endpointSource a N c.val.2) = _
  rw [hc]
  simp only [endpointSource, SourceArcDiffeomorphism.extend_chart _ _ _ _ hs,
    SourceArcDiffeomorphism.extend_chart _ _ _ _ ht]

end Endpoint

namespace CollaredAttachment

variable {γ : ℝ × ℝ → Plane} {δ : ℝ} {b : Bool} {D E : Diagram}

/-- Actual lower normalized endpoint Diagram. -/
def beforeDiagram (W : CollaredAttachment γ δ b D E)
    (N : EndpointNormalization γ beforeTime δ) : Diagram :=
  normalized D W.sourceArc W.planeChart N

/-- Actual upper normalized endpoint Diagram. -/
def afterDiagram (W : CollaredAttachment γ δ b D E)
    (N : EndpointNormalization γ afterTime δ) : Diagram :=
  normalized E W.sourceArc W.planeChart N

/-- The normalized endpoint curves have a common exterior outside the model
 disk; this follows from the exact polynomial collars and the raw exterior. -/
theorem normalized_common_exterior (W : CollaredAttachment γ δ b D E)
    (Nb : EndpointNormalization γ beforeTime δ)
    (Na : EndpointNormalization γ afterTime δ) (x : Circle)
    (hx : (W.beforeDiagram Nb).curve x ∉ W.planeChart '' modelDisk) :
    (W.afterDiagram Na).curve x = (W.beforeDiagram Nb).curve x := by
  by_cases ht : x ∈ W.sourceArc.chart.target
  · let s := W.sourceArc.chart.symm x
    have hs : s ∈ Ioo (-10 : ℝ) 10 := by
      simpa only [W.sourceArc.source_eq] using W.sourceArc.chart.map_target ht
    have hxs : W.sourceArc.chart s = x := W.sourceArc.chart.right_inv ht
    have hbound : 3/2 < |s| := by
      by_contra hbad
      apply hx
      refine ⟨riTemplate beforeTime 0 s,
        template_mem_modelDisk beforeTime s (by norm_num [beforeTime]) (le_of_not_gt hbad), ?_⟩
      exact (normalized_chart D W.sourceArc W.planeChart Nb W.before_eq s hs).symm.trans
        (congrArg _ hxs)
    rw [← hxs, beforeDiagram, afterDiagram,
      normalized_chart E W.sourceArc W.planeChart Na W.after_eq s hs,
      normalized_chart D W.sourceArc W.planeChart Nb W.before_eq s hs]
    exact congrArg W.planeChart (ri_collar afterTime beforeTime 0 (le_of_lt hbound))
  · rw [beforeDiagram, afterDiagram,
      normalized_off_target E W.sourceArc W.planeChart Na
        (fun x h => W.no_other_strands x (Or.inr h)) x ht,
      normalized_off_target D W.sourceArc W.planeChart Nb
        (fun x h => W.no_other_strands x (Or.inl h)) x ht]
    exact W.exterior_eq x ht

/-- Construct the independently specified fixed RI witness from actual raw
attachment data and the two actually constructed endpoint normalizations. -/
def fixedReplacement (W : CollaredAttachment γ δ b D E)
    (Nb : EndpointNormalization γ beforeTime δ)
    (Na : EndpointNormalization γ afterTime δ) :
    LocalTangleReplacement 1 (riTemplate beforeTime) (riTemplate afterTime)
      (riOver b) (W.beforeDiagram Nb) (W.afterDiagram Na) := by
  refine {
    planeChart := W.planeChart
    arcs := fun _ => W.sourceArc
    disjoint_arcs := ?_
    before_eq := ?_
    after_eq := ?_
    no_other_strands := ?_
    exterior_eq := ?_
    change_in_disk := ?_
    exterior_over := ?_
    before_over := ?_
    after_over := ?_ }
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i s hs
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact normalized_chart D W.sourceArc W.planeChart Nb W.before_eq s hs
  · intro i s hs
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact normalized_chart E W.sourceArc W.planeChart Na W.after_eq s hs
  · intro x hx
    have ht : x ∈ W.sourceArc.chart.target := by
      by_contra ht
      have hb := normalized_off_target D W.sourceArc W.planeChart Nb
        (fun x h => W.no_other_strands x (Or.inl h)) x ht
      have ha := normalized_off_target E W.sourceArc W.planeChart Na
        (fun x h => W.no_other_strands x (Or.inr h)) x ht
      change (normalized D W.sourceArc W.planeChart Nb).curve x ∈ _ ∨
        (normalized E W.sourceArc W.planeChart Na).curve x ∈ _ at hx
      rw [hb, ha] at hx
      exact ht (W.no_other_strands x hx)
    exact ⟨0, W.sourceArc.chart.symm x,
      by simpa only [W.sourceArc.source_eq] using W.sourceArc.chart.map_target ht,
      W.sourceArc.chart.right_inv ht⟩
  · intro x hx
    have ht : x ∉ W.sourceArc.chart.target := by
      intro ht
      apply hx
      exact ⟨0, W.sourceArc.chart.symm x,
        by simpa only [W.sourceArc.source_eq] using W.sourceArc.chart.map_target ht,
        W.sourceArc.chart.right_inv ht⟩
    change (normalized E W.sourceArc W.planeChart Na).curve x =
      (normalized D W.sourceArc W.planeChart Nb).curve x
    rw [normalized_off_target E W.sourceArc W.planeChart Na
        (fun x h => W.no_other_strands x (Or.inr h)) x ht,
      normalized_off_target D W.sourceArc W.planeChart Nb
        (fun x h => W.no_other_strands x (Or.inl h)) x ht]
    exact W.exterior_eq x ht
  · intro x hchange
    have ht : x ∈ W.sourceArc.chart.target := by
      by_contra ht
      apply hchange
      change (normalized D W.sourceArc W.planeChart Nb).curve x =
        (normalized E W.sourceArc W.planeChart Na).curve x
      rw [normalized_off_target D W.sourceArc W.planeChart Nb
          (fun x h => W.no_other_strands x (Or.inl h)) x ht,
        normalized_off_target E W.sourceArc W.planeChart Na
          (fun x h => W.no_other_strands x (Or.inr h)) x ht]
      exact (W.exterior_eq x ht).symm
    let s := W.sourceArc.chart.symm x
    have hs : s ∈ Ioo (-10 : ℝ) 10 := by
      simpa only [W.sourceArc.source_eq] using W.sourceArc.chart.map_target ht
    have hxs : W.sourceArc.chart s = x := W.sourceArc.chart.right_inv ht
    have hbound : |s| ≤ 3/2 := by
      by_contra hbad
      apply hchange
      rw [← hxs, beforeDiagram, afterDiagram,
        normalized_chart D W.sourceArc W.planeChart Nb W.before_eq s hs,
        normalized_chart E W.sourceArc W.planeChart Na W.after_eq s hs]
      exact congrArg W.planeChart (ri_collar beforeTime afterTime 0 (le_of_lt (lt_of_not_ge hbad)))
    constructor
    · refine ⟨riTemplate beforeTime 0 s,
        template_mem_modelDisk beforeTime s (by norm_num [beforeTime]) hbound, ?_⟩
      exact (normalized_chart D W.sourceArc W.planeChart Nb W.before_eq s hs).symm.trans
        (congrArg _ hxs)
    · refine ⟨riTemplate afterTime 0 s,
        template_mem_modelDisk afterTime s (by norm_num [afterTime]) hbound, ?_⟩
      exact (normalized_chart E W.sourceArc W.planeChart Na W.after_eq s hs).symm.trans
        (congrArg _ hxs)
  · intro c d hval hx
    let c' := normalizedDouble D W.sourceArc W.planeChart Nb c
    let d' := normalizedDouble E W.sourceArc W.planeChart Na d
    have hc1 := normalized_exterior_point D W.sourceArc W.planeChart Nb
      (by norm_num [beforeTime]) W.before_eq c.val.1 hx
    have hc2 := normalized_exterior_point D W.sourceArc W.planeChart Nb
      (by norm_num [beforeTime]) W.before_eq c.val.2
      (by change (W.beforeDiagram Nb).curve c.val.2 ∉ _; rw [← c.property.2]; exact hx)
    have hd1outside : (W.afterDiagram Na).curve d.val.1 ∉ W.planeChart '' modelDisk := by
      rw [← hval]
      rw [W.normalized_common_exterior Nb Na c.val.1 hx]
      exact hx
    have hd1 := normalized_exterior_point E W.sourceArc W.planeChart Na
      (by norm_num [afterTime]) W.after_eq d.val.1 hd1outside
    have hd2 := normalized_exterior_point E W.sourceArc W.planeChart Na
      (by norm_num [afterTime]) W.after_eq d.val.2
      (by change (W.afterDiagram Na).curve d.val.2 ∉ _; rw [← d.property.2]; exact hd1outside)
    change D.over c' = E.over d'
    apply W.exterior_over c' d'
    · change (endpointSource W.sourceArc Nb c.val.1, endpointSource W.sourceArc Nb c.val.2) =
        (endpointSource W.sourceArc Na d.val.1, endpointSource W.sourceArc Na d.val.2)
      rw [hc1.1, hc2.1, hd1.1, hd2.1]
      exact hval
    · change D.curve (endpointSource W.sourceArc Nb c.val.1) ∉ _
      rw [hc1.1, ← hc1.2]
      exact hx
  · intro i j s t hs ht c hc
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact normalized_local_over D W.sourceArc W.planeChart Nb b W.before_over s t hs ht c hc
  · intro i j s t hs ht c hc
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact normalized_local_over E W.sourceArc W.planeChart Na b W.after_over s t hs ht c hc

/-- The only local event generator used is the independently fixed RI model;
the other links are the actual source changes and supported plane motions. -/
theorem freeEquiv (W : CollaredAttachment γ δ b D E)
    (Nb : EndpointNormalization γ beforeTime δ)
    (Na : EndpointNormalization γ afterTime δ) : FreeEquiv D E := by
  have hb : FreeEquiv D (W.beforeDiagram Nb) :=
    freeEquiv_normalized D W.sourceArc W.planeChart Nb
  have ha : FreeEquiv E (W.afterDiagram Na) :=
    freeEquiv_normalized E W.sourceArc W.planeChart Na
  have hri : FreeEquiv (W.beforeDiagram Nb) (W.afterDiagram Na) :=
    (FreeStep.ri ⟨b, ⟨W.fixedReplacement Nb Na⟩⟩).freeEquiv
  exact hb.trans (hri.trans ha.symm)

end CollaredAttachment

/-- A normalized actual cusp supplies one common small-scale interval on
which every explicit common collared endpoint attachment is freely equivalent.
This does not assert that an arbitrary generic movie has such an attachment. -/
theorem exists_freeEquiv_of_collaredAttachment {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ (b : Bool) (D E : Diagram),
      Nonempty (CollaredAttachment γ δ b D E) → FreeEquiv D E := by
  obtain ⟨r, hr, hn⟩ := exists_supported_ri_endpoint_normalizations hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ b D E hW
  obtain ⟨hb, ha⟩ := hn δ hδ
  obtain ⟨Nb⟩ := hb
  obtain ⟨Na⟩ := ha
  obtain ⟨W⟩ := hW
  exact W.freeEquiv Nb Na

end KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspMove


