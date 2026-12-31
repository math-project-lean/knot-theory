import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A diagram from the actual regular projection of a spatial curve

Only actual derivatives, actual double pairs, absence of triples, and spatial
injectivity are inputs. Finiteness of double pairs is proved by the existing
compactness/IFT theorem. The crossing choice is the actual third-coordinate
order. No perturbation coefficient, diagram existence, or move equivalence is
assumed.
-/

noncomputable section
open Set Function Manifold Module
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram
open PlanarLift

/-- A nonzero actual local angular tangent certifies differential immersion. -/
theorem regular_of_angularTangent_ne_zero {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hn : ∀ z, angularTangent γ z ≠ 0) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z := by
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => z * Circle.exp s) :=
    contMDiff_const.mul contMDiff_circleExp
  have hv := FiniteDiagramCrossings.angularTangent_hasDerivAt hγ z
  have hf := hγ.mdifferentiable (by simp) (z * Circle.exp 0)
  have he := circle_isDiffImmersionAt_of_hasDerivAt_comp hf
    (hcurve.mdifferentiable (by simp) 0) hv (hn z)
  simpa using he

/-- Actual independent branch tangents make the actual angle-pair differential onto. -/
theorem pair_fderiv_surjective_of_transverse {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (ht : ∀ c : OrderedDouble γ,
      LinearIndependent ℝ ![angularTangent γ c.val.1, angularTangent γ c.val.2])
    (x : ℝ × ℝ) (hne : Circle.exp x.1 ≠ Circle.exp x.2)
    (hx : FiniteDiagramCrossings.pairDifference γ x = 0) :
    Surjective (fderiv ℝ (FiniteDiagramCrossings.pairDifference γ) x) := by
  let c : OrderedDouble γ := ⟨(Circle.exp x.1, Circle.exp x.2), hne, sub_eq_zero.mp hx⟩
  let b : Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank (ht c) (by simp [Plane])
  have hb (i : Fin 2) : b i = ![angularTangent γ (Circle.exp x.1),
      angularTangent γ (Circle.exp x.2)] i := by simp [b, c]
  let L := fderiv ℝ (FiniteDiagramCrossings.pairDifference γ) x
  intro y
  let a := b.repr y
  refine ⟨(a 0, -(a 1)), ?_⟩
  have hsplit : (a 0, -(a 1)) = a 0 • ((1 : ℝ), (0 : ℝ)) +
      a 1 • ((0 : ℝ), (-1 : ℝ)) := by ext <;> simp
  change L (a 0, -(a 1)) = y
  rw [hsplit, map_add, map_smul, map_smul]
  have hfirst : L (1, 0) = angularTangent γ (Circle.exp x.1) :=
    FiniteDiagramCrossings.pair_fderiv_first hγ x.1 x.2
  have hsecond : L (0, -1) = angularTangent γ (Circle.exp x.2) := by
    rw [show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg]
    change -fderiv ℝ (FiniteDiagramCrossings.pairDifference γ) x (0, 1) = _
    rw [FiniteDiagramCrossings.pair_fderiv_second hγ x.1 x.2, neg_neg]
  rw [hfirst, hsecond]
  have hs := b.sum_repr y
  simpa only [Fin.sum_univ_two, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using hs

/-- The derivative/no-triple conditions needed for an actual diagram.
There is no finiteness, height, isotopy, or realization field. -/
structure Regular (γ : Circle → Plane) : Prop where
  velocity_nonzero : ∀ z, angularTangent γ z ≠ 0
  transverse : ∀ c : OrderedDouble γ,
    LinearIndependent ℝ ![angularTangent γ c.val.1, angularTangent γ c.val.2]
  noTriple : ∀ x y z, γ x = γ y → γ x = γ z → x = y ∨ x = z ∨ y = z

/-- Differential immersion forces the literal angular tangent to be nonzero. -/
theorem angularTangent_ne_zero_of_regular {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hr : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z) (z : Circle) :
    angularTangent γ z ≠ 0 := by
  have hi : Injective (mvfderiv (𝓡 1) γ z) :=
    (NormedSpace.fromTangentSpace (γ z)).injective.comp (hr z).mfderiv_injective
  have he := DiagramReparametrization.deriv_comp_angularCurve hγ z
  change angularTangent γ z =
    mvfderiv (𝓡 1) γ z (DiagramReparametrization.angularDirection z) at he
  intro hz
  apply DiagramReparametrization.angularDirection_ne_zero z
  apply hi
  rw [← he, hz, map_zero]

/-- Every already valid independent diagram supplies the actual regular-projection data. -/
theorem ofDiagram (D : Diagram) : Regular D.curve :=
  ⟨angularTangent_ne_zero_of_regular D.smooth D.regular, D.transverse, D.noTriple⟩

/-- All actual ordered double pairs are finite as a consequence of regularity. -/
theorem Regular.finite_double {γ : Circle → Plane}
    (h : Regular γ) (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) :
    (orderedDouble γ).Finite :=
  FiniteDiagramCrossings.finite_orderedDouble hγ
    (regular_of_angularTangent_ne_zero hγ h.velocity_nonzero)
    (pair_fderiv_surjective_of_transverse hγ h.transverse)

/-- The actual projection and actual height of a spatial curve. -/
def curve (f : Circle → Space) (z : Circle) : Plane := projection (f z)
def height (f : Circle → Space) (z : Circle) : ℝ := f z 2

theorem curve_contMDiff {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (curve f) := projection.contMDiff.comp hf

theorem height_contMDiff {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (height f) := (contMDiff_pi_space.mp hf) 2

theorem height_ne_of_double {f : Circle → Space} (hi : Injective f)
    (c : OrderedDouble (curve f)) : height f c.val.1 ≠ height f c.val.2 := by
  intro hh
  apply c.property.1
  apply hi
  funext i
  fin_cases i
  · exact congrFun c.property.2 0
  · exact congrFun c.property.2 1
  · exact hh

/-- Construct the diagram, rather than assuming one as an additional witness. -/
def ofRegular {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hi : Injective f)
    (h : Regular (curve f)) : Diagram := by
  classical
  exact {
    curve := curve f
    smooth := curve_contMDiff hf
    regular := regular_of_angularTangent_ne_zero (curve_contMDiff hf) h.velocity_nonzero
    finite_double := h.finite_double (curve_contMDiff hf)
    noTriple := h.noTriple
    transverse := h.transverse
    «over» := fun c => decide (height f c.val.1 > height f c.val.2)
    over_swap := by
      intro c
      have hn := height_ne_of_double hi c
      by_cases hx : height f c.val.1 > height f c.val.2
      · have hr : ¬ height f c.val.2 > height f c.val.1 := not_lt.mpr (le_of_lt hx)
        simp [hx, hr]
      · have hr : height f c.val.2 > height f c.val.1 := lt_of_le_of_ne (le_of_not_gt hx) hn
        simp [hx, hr]
  }

@[simp] theorem ofRegular_curve {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hi : Injective f) (h : Regular (curve f)) :
    (ofRegular hf hi h).curve = curve f := rfl

theorem ofRegular_compatibleHeight {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hi : Injective f) (h : Regular (curve f)) :
    CompatibleHeight (ofRegular hf hi h) (height f) := by
  refine ⟨height_contMDiff hf, ?_⟩
  intro c
  simp [ofRegular]

theorem ofRegular_lift {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hi : Injective f) (h : Regular (curve f)) :
    lift (ofRegular hf hi h).curve (height f) = f := by
  funext z
  funext i
  fin_cases i <;> rfl

end KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram

