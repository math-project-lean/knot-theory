import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorAverage
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

theorem nativeDeckDerivative_smooth (i : A.Chart) (g : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (fun x => (A.deckDerivative i g x).toContinuousLinearMap) (A.domain i) := by
  have hh : ContDiffOn ℝ ∞ (fderivWithin ℝ (A.deck i g) (A.domain i)) (A.domain i) :=
    (A.deck_smooth i g).fderivWithin (A.domain_open i).uniqueDiffOn (by simp)
  exact hh.congr (fun x hx => A.deckDerivative_eq i g x hx)

theorem nativeDeckDerivative_symm_apply (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (w : A.Model) :
    (A.deckDerivative i g x).symm w = A.deckDerivative i (-g) (A.deck i g x) w := by
  have hh := nativeDeckDerivative_add_apply A i (-g) g x hx ((A.deckDerivative i g x).symm w)
  rw [neg_add_cancel,ContinuousLinearEquiv.apply_symm_apply] at hh
  have hz := congrArg (fun L : A.Model →L[ℝ] A.Model => L ((A.deckDerivative i g x).symm w))
    (nativeDeckDerivative_zero A i x hx)
  change A.deckDerivative i 0 x ((A.deckDerivative i g x).symm w) = (A.deckDerivative i g x).symm w at hz
  rw [hz] at hh
  exact hh

theorem nativeDeckDerivative_symm_eq (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    (A.deckDerivative i g x).symm.toContinuousLinearMap =
      (A.deckDerivative i (-g) (A.deck i g x)).toContinuousLinearMap := by
  apply DFunLike.ext
  intro w
  exact nativeDeckDerivative_symm_apply A i g x hx w

theorem nativeDeckInverseDerivative_smooth (i : A.Chart) (g : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (fun x => (A.deckDerivative i g x).symm.toContinuousLinearMap) (A.domain i) := by
  have hh := (nativeDeckDerivative_smooth A i (-g)).comp (A.deck_smooth i g)
    (fun x hx => A.deck_mem i g x hx)
  exact hh.congr (fun x hx => nativeDeckDerivative_symm_eq A i g x hx)

#print axioms nativeDeckDerivative_smooth
#print axioms nativeDeckInverseDerivative_smooth
#print axioms nativeColourSmoothed_readback
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
