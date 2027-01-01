import P037NativeFlatCoefficient
import P037CalibratedHodge
import P026HodgeLowDegreeSlots

/-! Full genuine alternating-tensor Hodge readouts on a positively oriented
native atlas.  The two-form formula is the actual metric inverse-Gram
Hodge. Zero/one inputs produce all four/three alternating output slots.
Every covariance law is derived from the same metric, true base derivative,
and original coefficient transport. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre P026Hodge
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (g : NativeMetricData A)
  (b : Module.Basis (Fin 4) ℝ A.Model)

def nativeHodge2 (i : A.Chart) (z : A.Model)
    (t : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor)) :=
  P037Hodge.calibratedHodge b (g.tensor i z) 1 t

def nativeHodge0 (i : A.Chart) (z : A.Model)
    (t : NativeAlternating A.dimension 0 (InitialFibre x d S hS hAb anchor)) :=
  topForm b (tensorZeroHodge b (g.tensor i z) t)

def nativeHodge1 (i : A.Chart) (z : A.Model)
    (t : NativeAlternating A.dimension 1 (InitialFibre x d S hS hAb anchor)) :=
  threeForm b (tensorOneHodge b (g.tensor i z) t)

include L in
theorem nativeHodge2_arrow_all_slots (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor))
    (v : Fin 2 → A.Model) :
    nativeHodge2 x d S hS hAb anchor A g b (A.targetChart a) (A.arrow a z)
      ((nativeAlternating x d S hS hAb anchor A 2).overlap a z t)
      (fun j => A.derivative a z (v j)) =
    nativeHodge2 x d S hS hAb anchor A g b (A.sourceChart a) z t v := by
  have hcal : 0 < (1:ℝ) * (A.derivative a z).toLinearMap.det * 1 := by
    simpa using L.arrow_orientation a z hz
  have ht : ∀ v w : A.Model,
      (nativeAlternating x d S hS hAb anchor A 2).overlap a z t
        ![A.derivative a z v,A.derivative a z w] =
      (ContinuousLinearMap.id ℝ (InitialFibre x d S hS hAb anchor)) (t ![v,w]) := by
    intro v w
    rw [nativeAlternating_arrow_all_slots x d S hS hAb anchor A 2 a z hz]
    change t _ = t ![v,w]
    apply congrArg t
    funext j
    fin_cases j <;> exact (A.derivative a z).symm_apply_apply _
  have h := P037Hodge.calibratedHodge_covariant b
    (g.tensor (A.sourceChart a) z) (g.tensor (A.targetChart a) (A.arrow a z))
    (A.derivative a z) (ContinuousLinearMap.id ℝ (InitialFibre x d S hS hAb anchor))
    1 1 (by norm_num) (by norm_num) hcal (g.arrow_covariant a z hz)
    t ((nativeAlternating x d S hS hAb anchor A 2).overlap a z t) ht
  exact congrArg (fun T => T v) h

include L in
theorem nativeHodge2_arrow (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor)) :
    nativeHodge2 x d S hS hAb anchor A g b (A.targetChart a) (A.arrow a z)
      ((nativeAlternating x d S hS hAb anchor A 2).overlap a z t) =
    (nativeAlternating x d S hS hAb anchor A 2).overlap a z
      (nativeHodge2 x d S hS hAb anchor A g b (A.sourceChart a) z t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := nativeHodge2_arrow_all_slots x d S hS hAb anchor A L g b a z hz t
    (fun j => (A.derivative a z).symm (v j))
  rw [nativeAlternating_arrow_all_slots x d S hS hAb anchor A 2 a z hz]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

include L in
theorem nativeHodge2_deck_all_slots (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ A.domain i)
    (t : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor))
    (v : Fin 2 → A.Model) :
    nativeHodge2 x d S hS hAb anchor A g b i (A.deck i k z)
      ((nativeAlternating x d S hS hAb anchor A 2).deck i k z t)
      (fun j => A.deckDerivative i k z (v j)) =
    nativeHodge2 x d S hS hAb anchor A g b i z t v := by
  have hcal : 0 < (1:ℝ) * (A.deckDerivative i k z).toLinearMap.det * 1 := by
    simpa using L.deck_orientation i k z hz
  have ht : ∀ v w : A.Model,
      (nativeAlternating x d S hS hAb anchor A 2).deck i k z t
        ![A.deckDerivative i k z v,A.deckDerivative i k z w] =
      (ContinuousLinearMap.id ℝ (InitialFibre x d S hS hAb anchor)) (t ![v,w]) := by
    intro v w
    rw [nativeAlternating_deck_all_slots x d S hS hAb anchor A 2 i k z hz]
    change t _ = t ![v,w]
    apply congrArg t
    funext j
    fin_cases j <;> exact (A.deckDerivative i k z).symm_apply_apply _
  have h := P037Hodge.calibratedHodge_covariant b (g.tensor i z) (g.tensor i (A.deck i k z))
    (A.deckDerivative i k z) (ContinuousLinearMap.id ℝ (InitialFibre x d S hS hAb anchor))
    1 1 (by norm_num) (by norm_num) hcal (g.deck_covariant i k z hz)
    t ((nativeAlternating x d S hS hAb anchor A 2).deck i k z t) ht
  exact congrArg (fun T => T v) h

include L in
theorem nativeHodge0_arrow_all_slots (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeAlternating A.dimension 0 (InitialFibre x d S hS hAb anchor))
    (v : Fin 4 → A.Model) :
    nativeHodge0 x d S hS hAb anchor A g b (A.targetChart a) (A.arrow a z)
      ((nativeAlternating x d S hS hAb anchor A 0).overlap a z t)
      (fun j => A.derivative a z (v j)) =
    nativeHodge0 x d S hS hAb anchor A g b (A.sourceChart a) z t v := by
  unfold nativeHodge0
  rw [topForm_pullback,native_zeroHodge_arrow A L g _
    (nativeCoefficients x d S hS hAb anchor A)
    (nativeAlternating x d S hS hAb anchor A 0) b a z hz]
  rfl

include L in
theorem nativeHodge1_arrow_all_slots (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeAlternating A.dimension 1 (InitialFibre x d S hS hAb anchor))
    (v : Fin 3 → A.Model) :
    nativeHodge1 x d S hS hAb anchor A g b (A.targetChart a) (A.arrow a z)
      ((nativeAlternating x d S hS hAb anchor A 1).overlap a z t)
      (fun j => A.derivative a z (v j)) =
    nativeHodge1 x d S hS hAb anchor A g b (A.sourceChart a) z t v := by
  unfold nativeHodge1
  rw [threeForm_pullback,native_oneHodge_arrow A L g _
    (nativeCoefficients x d S hS hAb anchor A)
    (nativeAlternating x d S hS hAb anchor A 1) b a z hz]
  rfl

#print axioms nativeHodge2_arrow
#print axioms nativeHodge2_deck_all_slots
#print axioms nativeHodge0_arrow_all_slots
#print axioms nativeHodge1_arrow_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
