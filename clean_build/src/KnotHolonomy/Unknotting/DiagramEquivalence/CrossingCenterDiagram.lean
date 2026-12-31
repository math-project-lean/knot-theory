import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram

/-!
# An actual central diagram for one genuine spatial double pair

The spatial curve is smooth and has exactly one unordered physical double pair.
Its actual planar projection satisfies ProjectionDiagram.Regular. We construct
the Diagram geometry, deriving finiteness from Regular.finite_double. The chosen
ordering of the physical pair is declared over, its reverse under, and every
other projected crossing uses its actual strict third-coordinate order.

No spatial embedding, diagram existence, realization equality, or knot-class
conclusion is an input. The resulting scalar/order interface feeds the proved
SingleCrossingDiagramChambers theorem.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.CrossingCenterDiagram
open ProjectionDiagram
abbrev Space := PlanarLift.Space

/-- The actual distinguished projected pair, obtained from its physical equality. -/
def eventPair {f : Circle → Space} {p q : Circle} (hpq : p ≠ q) (hvalue : f p = f q) :
    OrderedDouble (curve f) :=
  ⟨(p, q), hpq, congrArg PlanarLift.projection hvalue⟩

@[simp] theorem eventPair_fst {f : Circle → Space} {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q) : (eventPair hpq hvalue).val.1 = p := rfl

@[simp] theorem eventPair_snd {f : Circle → Space} {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q) : (eventPair hpq hvalue).val.2 = q := rfl

/-- Every other actual projected pair has unequal physical heights: equality
would produce an additional actual spatial double pair. -/
theorem height_ne_of_other_pair {f : Circle → Space} {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (d : OrderedDouble (curve f))
    (hd : d ≠ eventPair hpq hvalue) (hds : d ≠ swapDouble (eventPair hpq hvalue)) :
    height f d.val.1 ≠ height f d.val.2 := by
  intro hh
  have hspace : f d.val.1 = f d.val.2 := by
    funext i
    fin_cases i
    · exact congrFun d.property.2 0
    · exact congrFun d.property.2 1
    · exact hh
  rcases honly d.val.1 d.val.2 d.property.1 hspace with h | h
  · exact hd (Subtype.ext (Prod.ext h.1 h.2))
  · exact hds (Subtype.ext (Prod.ext h.1 h.2))

/-- Declare the selected order over and its reverse under; use the actual
height comparison for every remaining projected pair. -/
def crossingChoice (f : Circle → Space) (c d : OrderedDouble (curve f)) : Bool := by
  classical
  exact if d = c then true else if d = swapDouble c then false
    else decide (height f d.val.1 > height f d.val.2)

@[simp] theorem crossingChoice_self (f : Circle → Space) (c : OrderedDouble (curve f)) :
    crossingChoice f c c = true := by
  classical
  simp [crossingChoice]

@[simp] theorem crossingChoice_reverse (f : Circle → Space) (c : OrderedDouble (curve f)) :
    crossingChoice f c (swapDouble c) = false := by
  classical
  simp [crossingChoice, swapDouble_ne_self]

/-- The complete swap law is proved, including both tied physical orders and
all strictly height-separated noncritical pairs. -/
theorem crossingChoice_swap (f : Circle → Space) (c : OrderedDouble (curve f))
    (hsep : ∀ d : OrderedDouble (curve f), d ≠ c → d ≠ swapDouble c →
      height f d.val.1 ≠ height f d.val.2) (d : OrderedDouble (curve f)) :
    crossingChoice f c (swapDouble d) = !crossingChoice f c d := by
  classical
  by_cases hd : d = c
  · subst d
    simp
  by_cases hds : d = swapDouble c
  · subst d
    simp
  have hs₀ : swapDouble d ≠ c := fun h => hds ((swapDouble_eq_iff d c).mp h)
  have hs₁ : swapDouble d ≠ swapDouble c := fun h => hd ((swapDouble_eq_swapDouble_iff d c).mp h)
  have hn := hsep d hd hds
  by_cases ho : height f d.val.1 > height f d.val.2
  · have hr : ¬ height f d.val.2 > height f d.val.1 := not_lt.mpr ho.le
    simp [crossingChoice, hd, hds, hs₀, hs₁, ho, hr]
  · have hr : height f d.val.2 > height f d.val.1 := lt_of_le_of_ne (le_of_not_gt ho) hn
    simp [crossingChoice, hd, hds, hs₀, hs₁, ho, hr]

/-- Construct the actual central Diagram. Finiteness is a proved consequence
of the actual regular projection, and no global spatial injectivity is assumed. -/
def diagram {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) : Diagram where
  curve := curve f
  smooth := curve_contMDiff hf
  regular := regular_of_angularTangent_ne_zero (curve_contMDiff hf) hregular.velocity_nonzero
  finite_double := hregular.finite_double (curve_contMDiff hf)
  noTriple := hregular.noTriple
  transverse := hregular.transverse
  «over» := crossingChoice f (eventPair hpq hvalue)
  over_swap := crossingChoice_swap f (eventPair hpq hvalue) (height_ne_of_other_pair hpq hvalue honly)

/-- The distinguished ordered crossing of the constructed actual Diagram. -/
def distinguishedPair {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) : OrderedDouble (diagram hf hpq hvalue honly hregular).curve :=
  eventPair hpq hvalue

@[simp] theorem diagram_curve {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) : (diagram hf hpq hvalue honly hregular).curve = curve f := rfl

@[simp] theorem distinguishedPair_fst {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) : (distinguishedPair hf hpq hvalue honly hregular).val.1 = p := rfl

@[simp] theorem distinguishedPair_snd {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) : (distinguishedPair hf hpq hvalue honly hregular).val.2 = q := rfl

@[simp] theorem distinguishedPair_over {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) :
    (diagram hf hpq hvalue honly hregular).over (distinguishedPair hf hpq hvalue honly hregular) = true :=
  crossingChoice_self f (eventPair hpq hvalue)

@[simp] theorem distinguishedPair_swap_over {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) :
    (diagram hf hpq hvalue honly hregular).over (swapDouble (distinguishedPair hf hpq hvalue honly hregular)) = false :=
  crossingChoice_reverse f (eventPair hpq hvalue)

theorem distinguishedPair_height_eq {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) :
    height f (distinguishedPair hf hpq hvalue honly hregular).val.1 =
      height f (distinguishedPair hf hpq hvalue honly hregular).val.2 := congrFun hvalue 2

/-- The exact noncritical order hypothesis required by SingleCrossingDiagramChambers. -/
theorem noncritical_order {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f))
    (d : OrderedDouble (diagram hf hpq hvalue honly hregular).curve)
    (hd : ¬ (diagram hf hpq hvalue honly hregular).SameCrossing
      (distinguishedPair hf hpq hvalue honly hregular) d) :
    height f d.val.1 > height f d.val.2 ↔ (diagram hf hpq hvalue honly hregular).over d = true := by
  classical
  have h₀ : d ≠ eventPair hpq hvalue := fun h => hd (Or.inl h)
  have h₁ : d ≠ swapDouble (eventPair hpq hvalue) := fun h => hd (Or.inr h)
  change height f d.val.1 > height f d.val.2 ↔ crossingChoice f (eventPair hpq hvalue) d = true
  simp [crossingChoice, h₀, h₁]

/-- Every other projected pair has a genuine nonzero physical height gap. -/
theorem noncritical_height_ne {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f))
    (d : OrderedDouble (diagram hf hpq hvalue honly hregular).curve)
    (hd : ¬ (diagram hf hpq hvalue honly hregular).SameCrossing
      (distinguishedPair hf hpq hvalue honly hregular) d) :
    height f d.val.1 ≠ height f d.val.2 :=
  height_ne_of_other_pair hpq hvalue honly d (fun h => hd (Or.inl h)) (fun h => hd (Or.inr h))

/-- Package the constructed actual diagram and distinguished pair with exactly
the actual projection/height/order facts needed by the chamber classifier. -/
theorem exists_diagram_and_crossing {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p q : Circle}
    (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hregular : Regular (curve f)) :
    ∃ D : Diagram, ∃ c : OrderedDouble D.curve,
      (∀ x, D.curve x = PlanarLift.projection (f x)) ∧ c.val.1 = p ∧ c.val.2 = q ∧
      D.over c = true ∧ height f c.val.1 = height f c.val.2 ∧
      (∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d → height f d.val.1 ≠ height f d.val.2) ∧
      (∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d →
        (height f d.val.1 > height f d.val.2 ↔ D.over d = true)) := by
  refine ⟨diagram hf hpq hvalue honly hregular, distinguishedPair hf hpq hvalue honly hregular,
    (fun _ => rfl), rfl, rfl, distinguishedPair_over hf hpq hvalue honly hregular,
    distinguishedPair_height_eq hf hpq hvalue honly hregular, ?_, ?_⟩
  · exact noncritical_height_ne hf hpq hvalue honly hregular
  · exact noncritical_order hf hpq hvalue honly hregular

end KnotHolonomy.Unknotting.DiagramEquivalence.CrossingCenterDiagram
