import KnotHolonomy.Dots.Development.ImmersedCobordism.AmbientPuncture
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Restricting a genuine ambient chart to a locally cut-out half-space -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

abbrev EN (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero n] {S : Set (EN n)}
local instance : Coe (EuclideanHalfSpace n) (EN n) := ⟨fun x => x.val⟩

def halfspaceTo (e : OpenPartialHomeomorph (EN n) (EN n)) (x : S) : EuclideanHalfSpace n :=
  if h : 0 ≤ e x 0 then ⟨e x, h⟩ else 0

def halfspaceFrom (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (y : EuclideanHalfSpace n) : S := by
  classical
  exact if h : e.symm y ∈ S then ⟨e.symm y, h⟩ else x₀

theorem halfspaceTo_val (e : OpenPartialHomeomorph (EN n) (EN n)) (x : S)
    (h : 0 ≤ e x 0) : (halfspaceTo e x : EN n) = e x := by
  simp [halfspaceTo, h]

theorem halfspaceFrom_val (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (y : EuclideanHalfSpace n) (h : e.symm y ∈ S) :
    (halfspaceFrom x₀ e y : EN n) = e.symm y := by
  simp [halfspaceFrom, h]

/-- Restrict a true ambient local homeomorphism to the literal domain subtype and
literal Euclidean half-space. Its topology is the existing subspace topology. -/
def halfspaceChart (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (hcut : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x 0) :
    OpenPartialHomeomorph S (EuclideanHalfSpace n) where
  toFun := halfspaceTo e
  invFun := halfspaceFrom x₀ e
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' x hx := by
    change (halfspaceTo e x : EN n) ∈ e.target
    rw [halfspaceTo_val e x ((hcut x hx).mp x.property)]
    exact e.map_source hx
  map_target' y hy := by
    have hmem : e.symm y ∈ S := (hcut _ (e.map_target hy)).mpr (by
      rw [e.right_inv hy]
      exact y.property)
    change (halfspaceFrom x₀ e y : EN n) ∈ e.source
    rw [halfspaceFrom_val x₀ e y hmem]
    exact e.map_target hy
  left_inv' x hx := by
    apply Subtype.ext
    have hpos := (hcut x hx).mp x.property
    have ht := halfspaceTo_val e x hpos
    have hi : e.symm (halfspaceTo e x) = x := by rw [ht, e.left_inv hx]
    rw [halfspaceFrom_val x₀ e _ (hi ▸ x.property), hi]
  right_inv' y hy := by
    apply Subtype.ext
    have hmem : e.symm y ∈ S := (hcut _ (e.map_target hy)).mpr (by
      rw [e.right_inv hy]
      exact y.property)
    have hi := halfspaceFrom_val x₀ e y hmem
    have hpos : 0 ≤ e (halfspaceFrom x₀ e y) 0 := by rw [hi, e.right_inv hy]; exact y.property
    rw [halfspaceTo_val e _ hpos, hi, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    have hc : ContinuousOn (fun x : S => e x) (Subtype.val ⁻¹' e.source) :=
      e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
    have heq : EqOn (fun x : S => (halfspaceTo e x : EN n)) (fun x => e x)
        (Subtype.val ⁻¹' e.source) :=
      fun x hx => halfspaceTo_val e x ((hcut x hx).mp x.property)
    intro x hx
    rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    exact (hc.congr heq) x hx
  continuousOn_invFun := by
    have hc : ContinuousOn (fun y : EuclideanHalfSpace n => e.symm y)
        (Subtype.val ⁻¹' e.target) :=
      e.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun _ hy => hy)
    have heq : EqOn (fun y : EuclideanHalfSpace n => (halfspaceFrom x₀ e y : EN n))
        (fun y => e.symm y) (Subtype.val ⁻¹' e.target) := by
      intro y hy
      apply halfspaceFrom_val x₀ e y
      apply (hcut _ (e.map_target hy)).mpr
      rw [e.right_inv hy]
      exact y.property
    intro y hy
    rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    exact (hc.congr heq) y hy

@[simp] theorem halfspaceChart_source (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (hcut : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x 0) :
    (halfspaceChart x₀ e hcut).source = Subtype.val ⁻¹' e.source := rfl

@[simp] theorem halfspaceChart_target (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (hcut : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x 0) :
    (halfspaceChart x₀ e hcut).target = Subtype.val ⁻¹' e.target := rfl

theorem halfspaceChart_apply_val (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (hcut : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x 0) {x : S} (hx : x ∈ (halfspaceChart x₀ e hcut).source) :
    ((halfspaceChart x₀ e hcut) x : EN n) = e x :=
  halfspaceTo_val e x ((hcut x hx).mp x.property)

theorem halfspaceChart_symm_val (x₀ : S) (e : OpenPartialHomeomorph (EN n) (EN n))
    (hcut : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x 0) {y : EuclideanHalfSpace n}
    (hy : y ∈ (halfspaceChart x₀ e hcut).target) :
    ((halfspaceChart x₀ e hcut).symm y : EN n) = e.symm y := by
  apply halfspaceFrom_val x₀ e y
  apply (hcut _ (e.map_target hy)).mpr
  rw [e.right_inv hy]
  exact y.property

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
