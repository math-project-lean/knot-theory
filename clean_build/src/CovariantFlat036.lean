import I13OriginalOperatorNormalization
import NeutralJet036
import Portion036

noncomputable section
open Set
open Filter
open Topology
open Function
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open NativeTargetJets
open NativeInvariantSmoothing
open NativeExteriorJets
open KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart
open Knot036.Trivial
open GG29Construction
open P053E28

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

theorem cov_flat (g : NativeMetricData A) (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension 1 (V i)) (z : A.Model) (u v : A.Model) :
    orderedCovariantTensor (silent A V g) i s z ![u, v] =
      fderiv ℝ s z u ![v] - s z ![P026LC.nativeLC A g i z u v] := by
  rw [orderedCovariantTensor_apply, tangentSlotDifferential_apply, Fin.sum_univ_one]
  have hTail : Fin.tail (![u, v] : Fin 2 → A.Model) = ![v] := by
    funext j
    fin_cases j
    rfl
  rw [hTail]
  change fderiv ℝ s z u ![v] +
      (0 : A.Model →L[ℝ] V i →L[ℝ] V i) u (s z ![v]) -
      s z (Function.update ![v] 0 (P026LC.nativeLC A g i z u v)) =
    fderiv ℝ s z u ![v] - s z ![P026LC.nativeLC A g i z u v]
  have hUpdate (w : A.Model) : Function.update ![v] 0 w = ![w] := by
    funext j
    fin_cases j
    exact Function.update_self _ _ _
  simp only [ContinuousLinearMap.zero_apply, add_zero, hUpdate]

theorem alt_flat (g : NativeMetricData A) (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension 1 (V i)) (z : A.Model)
    (hsym : ∀ u v, P026LC.nativeLC A g i z u v = P026LC.nativeLC A g i z v u)
    (u v : A.Model) :
    realAlternationLinear A.dimension 2 (V i)
        (orderedCovariantTensor (silent A V g) i s z) ![u, v] =
      fderiv ℝ s z u ![v] - fderiv ℝ s z v ![u] := by
  rw [KnotHolonomy.P007I13.OperatorNormalization.realAlternationLinear_two,
    cov_flat g i s z u v, cov_flat g i s z v u, hsym v u]
  abel

#print axioms cov_flat
#print axioms alt_flat

end Knot036.Coh
end
