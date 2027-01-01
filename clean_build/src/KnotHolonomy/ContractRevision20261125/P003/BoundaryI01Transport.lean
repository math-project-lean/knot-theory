import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore

/-!
The literal 3D scalar-plus-covector transport used in the concrete I01 core.
Colour acts by the original SU2 adjoint action. The covector uses the inverse
of the actual coordinate derivative in every slot.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Transport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace CompatibleCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas

abbrev E3 := BoundaryI01Atlas.E3
abbrev SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2
abbrev Fiber := HilbertSU2 × (E3 →L[ℝ] HilbertSU2)

def colourMap (G : SU2) : HilbertSU2 →L[ℝ] HilbertSU2 :=
  (gaugeIsometry G).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem colourMap_apply (G : SU2) (v : HilbertSU2) :
    colourMap G v = gaugeLinear G v := rfl

def pairTransportLinear (G : SU2) (D : E3 ≃L[ℝ] E3) : Fiber →ₗ[ℝ] Fiber where
  toFun u := (gaugeLinear G u.1, (colourMap G).comp (u.2.comp D.symm.toContinuousLinearMap))
  map_add' u v := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply ContinuousLinearMap.ext
      intro w
      change gaugeLinear G (u.2 (D.symm w) + v.2 (D.symm w)) = _
      exact map_add _ _ _
  map_smul' r u := by
    apply Prod.ext
    · exact map_smul _ _ _
    · apply ContinuousLinearMap.ext
      intro w
      change gaugeLinear G (r • u.2 (D.symm w)) = _
      exact map_smul _ _ _

def pairTransport (G : SU2) (D : E3 ≃L[ℝ] E3) : Fiber →L[ℝ] Fiber :=
  (pairTransportLinear G D).toContinuousLinearMap

theorem pairTransport_apply (G : SU2) (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    pairTransport G D u =
      (gaugeLinear G u.1, (colourMap G).comp (u.2.comp D.symm.toContinuousLinearMap)) := rfl

/-- The derivative acts on the argument, independently of the colour action. -/
theorem pairTransport_covector_apply (G : SU2) (D : E3 ≃L[ℝ] E3) (u : Fiber) (w : E3) :
    (pairTransport G D u).2 (D w) = gaugeLinear G (u.2 w) := by
  change gaugeLinear G (u.2 (D.symm (D w))) = _
  rw [D.symm_apply_apply]

theorem pairTransport_one (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    pairTransport 1 D u = (u.1, u.2.comp D.symm.toContinuousLinearMap) := by
  apply Prod.ext
  · exact gaugeLinear_one u.1
  · apply ContinuousLinearMap.ext
    intro w
    exact gaugeLinear_one _

theorem pairTransport_inverse (G : SU2) (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    pairTransport G⁻¹ D.symm (pairTransport G D u) = u := by
  apply Prod.ext
  · change gaugeLinear G⁻¹ (gaugeLinear G u.1) = u.1
    rw [← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one]
  · apply ContinuousLinearMap.ext
    intro w
    change gaugeLinear G⁻¹ (gaugeLinear G (u.2 (D.symm (D w)))) = u.2 w
    rw [D.symm_apply_apply, ← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one]

theorem pairTransport_injective (G : SU2) (D : E3 ≃L[ℝ] E3) :
    Injective (pairTransport G D) :=
  Function.LeftInverse.injective (pairTransport_inverse G D)

def transitionColour (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    Transition K n hn → E3 → SU2
  | .regular _ _, _ => 1
  | .full _ _ g, _ => deckGauge ell (deckRoot n hn g)
  | .outward s _, x => (killingGauge ell ((fullChart s).symm x).2)⁻¹
  | .inward s p y hy, x => killingGauge ell
      ((fullChart s).symm ((inverseArrowAt (fullRegularArrow K n hn s p) y hy).toFun x)).2

def transport (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    NativeLinearTransport (taggedAtlas K n hn) (fun _ => Fiber) where
  deck := fun i => match i with
    | .inl _ => fun g _ => pairTransport (deckGauge ell (deckRoot n hn g)) (fullDeck n hn g)
    | .inr _ => fun _ _ => ContinuousLinearMap.id ℝ Fiber
  overlap := fun a x => pairTransport (transitionColour K n ell hn a x)
    (arrowDerivative (transitionArrow K n hn a) x)

theorem transport_overlap_covector (K : Representative) (n ell : ℕ) (hn : n ≠ 0)
    (a : Transition K n hn) (x : E3) (u : Fiber) (w : E3) :
    ((transport K n ell hn).overlap a x u).2
      ((taggedAtlas K n hn).derivative a x w) =
        gaugeLinear (transitionColour K n ell hn a x) (u.2 w) :=
  pairTransport_covector_apply _ _ _ _

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Transport
