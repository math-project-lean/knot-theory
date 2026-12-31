import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie

/-!
# Actual diagram and height transport by source and plane motions

The independent source generator and a genuine compactly supported planar
motion construct free equivalences for the transported Diagram. Heights are
pulled through the actual source map and retain their actual crossing orders.
An arbitrary plane diffeomorphism is used only for geometric transport; a free
plane move still requires a genuine identity-starting compact diffeotopy.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMotionTransport

abbrev SourceChange := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
abbrev PlaneChange := Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane

/-- Actual height compatibility is pulled back through a genuine source change. -/
theorem compatible_reparam (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (r : SourceChange) :
    CompatibleHeight (D.reparam r) (fun x => h (r x)) := by
  refine ⟨hh.smooth.comp r.contMDiff, ?_⟩
  intro c
  exact hh.order (DiagramReparametrization.reparamDouble D r c)

/-- The same literal height remains compatible under any actual plane change. -/
theorem compatible_mapPlane (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (e : PlaneChange) :
    CompatibleHeight (D.mapPlane e) h := by
  refine ⟨hh.smooth, ?_⟩
  intro c
  exact hh.order (D.mapPlaneDouble e c)

/-- The actual Diagram resulting from the two actual changes. -/
def transport (D : Diagram) (r : SourceChange) (e : PlaneChange) : Diagram :=
  (D.reparam r).mapPlane e

@[simp] theorem transport_curve (D : Diagram) (r : SourceChange) (e : PlaneChange)
    (x : Circle) : (transport D r e).curve x = e (D.curve (r x)) := rfl

theorem compatible_transport (D : Diagram) (h : Circle → ℝ)
    (hh : CompatibleHeight D h) (r : SourceChange) (e : PlaneChange) :
    CompatibleHeight (transport D r e) (fun x => h (r x)) :=
  compatible_mapPlane _ _ (compatible_reparam D h hh r) e

/-- Pointwise identification with an actual compact motion endpoint suffices;
no arbitrary-plane-change free-equivalence rule is introduced. -/
theorem freeEquiv_mapPlane_of_endpoint (D : Diagram) (e : PlaneChange)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (K : Set Plane)
    (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t,x) = x)
    (hfinal : ∀ x, Φ.final x = e x) : FreeEquiv D (D.mapPlane e) := by
  apply FreeStep.freeEquiv
  apply FreeStep.planar
  refine { motion := Φ
           support := K
           support_compact := hK
           fixed_off_support := hfix
           curve_eq := ?_
           over_eq := ?_ }
  · intro x
    exact (hfinal (D.curve x)).symm
  · intro c
    rfl

/-- Both actual zero-cost generators connect the transported Diagram. -/
theorem freeEquiv_transport (D : Diagram) (r : SourceChange) (e : PlaneChange)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (K : Set Plane)
    (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t,x) = x)
    (hfinal : ∀ x, Φ.final x = e x) : FreeEquiv D (transport D r e) :=
  (D.freeEquiv_reparam r).trans
    (freeEquiv_mapPlane_of_endpoint (D.reparam r) e Φ K hK hfix hfinal)

/-- An independently constructed endpoint Diagram with the exact transported
curve and actual pulled height lies in the same independent free class. -/
theorem freeEquiv_of_transport_curve_height (D E : Diagram)
    (h : Circle → ℝ) (hh : CompatibleHeight D h) (r : SourceChange) (e : PlaneChange)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (K : Set Plane)
    (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t,x) = x)
    (hfinal : ∀ x, Φ.final x = e x)
    (hcurve : ∀ x, E.curve x = e (D.curve (r x)))
    (hE : CompatibleHeight E (fun x => h (r x))) : FreeEquiv D E := by
  apply (freeEquiv_transport D r e Φ K hK hfix hfinal).trans
  exact RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height
    (transport D r e) E hcurve (compatible_transport D h hh r e) hE

/-- The inverse actual motion fixes the same support complement. -/
theorem inverse_motion_fixed
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (K : Set Plane)
    (hfix : ∀ t x, x ∉ K → Φ (t,x) = x) :
    ∀ t x, x ∉ K → Φ.symm (t,x) = x := by
  intro t x hx
  change (Φ.timeSlice t).symm x = x
  apply (Φ.timeSlice t).injective
  change Φ.timeSlice t ((Φ.timeSlice t).symm x) = Φ.timeSlice t x
  rw [(Φ.timeSlice t).apply_symm_apply]
  exact (hfix t x hx).symm

/-- The inverse of a constructed compact ambient motion is also an actual
allowed plane generator, as needed when freezing the moving exterior. -/
theorem freeEquiv_mapPlane_inverse (D : Diagram)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (K : Set Plane)
    (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ (t,x) = x) :
    FreeEquiv D (D.mapPlane Φ.final.symm) := by
  apply freeEquiv_mapPlane_of_endpoint D Φ.final.symm Φ.symm K hK
    (inverse_motion_fixed Φ K hfix)
  intro x
  rfl

end KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMotionTransport