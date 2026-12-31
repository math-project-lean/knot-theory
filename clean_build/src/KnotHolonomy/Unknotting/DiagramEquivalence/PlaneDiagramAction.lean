import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability

/-!
# Actual action of plane diffeomorphisms on diagrams

All diagram geometry is transported through an actual smooth plane
diffeomorphism, including the differential independence of the two branches.
Free equivalence is constructed only for an actual identity-based compactly
supported plane diffeotopy. An arbitrary plane diffeomorphism is not declared
free; it may reverse the plane orientation.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace Diagram

/-- The actual differential of a smooth plane diffeomorphism is injective,
as follows from the derivative chain rule for its actual inverse. -/
theorem planeDiffeomorph_fderiv_injective
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (x : Plane) :
    Injective (fderiv ℝ e x) := by
  have hf := e.contMDiff.contDiff.differentiable (by simp)
  have hg := e.symm.contMDiff.contDiff.differentiable (by simp)
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  have hcomp := fderiv_comp x (hg (e x)) (hf x)
  rw [he, fderiv_id] at hcomp
  intro u v huv
  have hu : (fderiv ℝ e.symm (e x)) ((fderiv ℝ e x) u) = u := by
    exact (congrArg (fun L : Plane →L[ℝ] Plane => L u) hcomp).symm
  have hv : (fderiv ℝ e.symm (e x)) ((fderiv ℝ e x) v) = v := by
    exact (congrArg (fun L : Plane →L[ℝ] Plane => L v) hcomp).symm
  exact hu.symm.trans ((congrArg (fderiv ℝ e.symm (e x)) huv).trans hv)

/-- The actual angular tangent obeys the actual plane differential chain rule. -/
theorem angularTangent_mapPlane_curve (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (x : Circle) :
    angularTangent (fun z => e (D.curve z)) x =
      fderiv ℝ e (D.curve x) (angularTangent D.curve x) := by
  have h := ((e.contMDiff.contDiff.differentiable (by simp)
    (D.curve (x * Circle.exp 0))).hasFDerivAt).comp_hasDerivAt 0
      (DiagramStability.angular_hasDerivAt D.smooth x)
  simpa only [Function.comp_def, Circle.exp_zero, mul_one, angularTangent] using h.deriv

/-- Injectivity leaves the complete actual source double-pair set unchanged. -/
theorem orderedDouble_mapPlane_curve (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) :
    orderedDouble (fun z => e (D.curve z)) = orderedDouble D.curve := by
  ext p
  exact and_congr Iff.rfl e.injective.eq_iff

/-- Pull an actual double pair back through the actual plane diffeomorphism. -/
def mapPlaneDouble (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)
    (c : OrderedDouble (fun z => e (D.curve z))) : OrderedDouble D.curve :=
  ⟨c.val, c.property.1, e.injective c.property.2⟩

/-- Both branches meet at the same actual plane point, so the same injective
differential transports their linear independence. -/
theorem mapPlane_transverse (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)
    (c : OrderedDouble (fun z => e (D.curve z))) :
    LinearIndependent ℝ ![angularTangent (fun z => e (D.curve z)) c.val.1,
      angularTangent (fun z => e (D.curve z)) c.val.2] := by
  let d := D.mapPlaneDouble e c
  have hd : D.curve c.val.1 = D.curve c.val.2 := d.property.2
  let L := fderiv ℝ e (D.curve c.val.1)
  have hli := (D.transverse d).map' L.toLinearMap
    (LinearMap.ker_eq_bot.mpr (planeDiffeomorph_fderiv_injective e (D.curve c.val.1)))
  rw [D.angularTangent_mapPlane_curve e, D.angularTangent_mapPlane_curve e, ← hd]
  convert hli using 1
  funext i
  fin_cases i <;> rfl

/-- A genuine Diagram obtained by an actual plane diffeomorphism. Geometry
and over information are constructed from the original Diagram. -/
def mapPlane (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) : Diagram where
  curve := fun z => e (D.curve z)
  smooth := e.contMDiff.comp D.smooth
  regular x := ((e.isLocalDiffeomorph (D.curve x)).isDiffImmersionAt (by simp)).comp (D.regular x)
  finite_double := by rw [D.orderedDouble_mapPlane_curve e]; exact D.finite_double
  noTriple x y z hxy hxz := D.noTriple x y z (e.injective hxy) (e.injective hxz)
  transverse := D.mapPlane_transverse e
  «over» c := D.over (D.mapPlaneDouble e c)
  over_swap c := D.over_swap (D.mapPlaneDouble e c)

@[simp] theorem mapPlane_curve (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (x : Circle) :
    (D.mapPlane e).curve x = e (D.curve x) := rfl

@[simp] theorem mapPlane_over (D : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)
    (c : OrderedDouble (D.mapPlane e).curve) :
    (D.mapPlane e).over c = D.over (D.mapPlaneDouble e c) := rfl

/-- An actual identity-starting compactly supported plane diffeotopy supplies
the independent free planar generator for its constructed endpoint diagram. -/
def mapPlane_planarMotion (D : Diagram) (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane)
    (K : Set Plane) (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t, x) = x) :
    PlanarMotion D (D.mapPlane Φ.final) where
  motion := Φ
  support := K
  support_compact := hK
  fixed_off_support := hfix
  curve_eq _ := rfl
  over_eq _ := rfl

/-- Only an actual allowed plane motion is used to obtain free equivalence. -/
theorem mapPlane_freeEquiv (D : Diagram) (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane)
    (K : Set Plane) (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t, x) = x) :
    FreeEquiv D (D.mapPlane Φ.final) :=
  (FreeStep.planar (D.mapPlane_planarMotion Φ K hK hfix)).freeEquiv

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence
