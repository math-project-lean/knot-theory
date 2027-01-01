import P037GlobalSignedCore
import P026NativeTensorOperator

/-! Full ordered and alternating tensor readout for the constructed auxiliary
reference. The coefficient connection is proved to be zero; the same actual
base metric still supplies every Levi-Civita correction in positive tensor
rank. All arrows use their actual derivatives. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open GG28Construction GG29Construction I17FlatCapCoreInternal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] (A : NativeAtlasData M)

/-- Every ordered slot uses the actual inverse native base derivative. -/
def nativeOrdered (r : ℕ) :
    NativeOrderedTensorData A (nativeFibres x d S hS hAb anchor A)
      (nativeCoefficients x d S hS hAb anchor A) r :=
  orderedData A _ (nativeCoefficients x d S hS hAb anchor A) r

theorem nativeOrdered_arrow_all_slots (r : ℕ) (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor))
    (w : Fin r → A.Model) :
    (nativeOrdered x d S hS hAb anchor A r).overlap a z t w =
      t (fun j => (A.derivative a z).symm (w j)) := by
  rw [(nativeOrdered x d S hS hAb anchor A r).overlap_apply a z hz]
  rfl

theorem nativeOrdered_deck_all_slots (r : ℕ) (i : A.Chart)
    (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (t : NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor))
    (w : Fin r → A.Model) :
    (nativeOrdered x d S hS hAb anchor A r).deck i k z t w =
      t (fun j => (A.deckDerivative i k z).symm (w j)) := by
  rw [(nativeOrdered x d S hS hAb anchor A r).deck_apply i k z hz]
  rfl

def flatCoefficients : ∀ i : A.Chart,
    A.Model → A.Model →L[ℝ] nativeFibres x d S hS hAb anchor A i →L[ℝ]
      nativeFibres x d S hS hAb anchor A i := fun _ _ => 0

theorem flatCoefficients_arrow (a : A.Arrow) (z : A.Model)
    (w : A.Model) (v : InitialFibre x d S hS hAb anchor) :
    (nativeCoefficients x d S hS hAb anchor A).transition a z
        (flatCoefficients x d S hS hAb anchor A (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => ((nativeCoefficients x d S hS hAb anchor A).transition a y).toContinuousLinearMap) z w v +
        flatCoefficients x d S hS hAb anchor A (A.targetChart a) (A.arrow a z)
          (A.derivative a z w) ((nativeCoefficients x d S hS hAb anchor A).transition a z v) := by
  simp [flatCoefficients,nativeCoefficients]

theorem flatCoefficients_metric (i : A.Chart) (z w : A.Model)
    (v v' : InitialFibre x d S hS hAb anchor) :
    inner ℝ (flatCoefficients x d S hS hAb anchor A i z w v) v' +
      inner ℝ v (flatCoefficients x d S hS hAb anchor A i z w v') = 0 := by
  simp [flatCoefficients]

theorem flatCoefficients_lie (i : A.Chart) (z w : A.Model)
    (v v' : InitialFibre x d S hS hAb anchor) :
    flatCoefficients x d S hS hAb anchor A i z w (capBracket S hS hAb anchor v v') =
      capBracket S hS hAb anchor (flatCoefficients x d S hS hAb anchor A i z w v) v' +
      capBracket S hS hAb anchor v (flatCoefficients x d S hS hAb anchor A i z w v') := by
  simp [flatCoefficients]

variable (g : NativeMetricData A)

def orderedFlatDerivative {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor)) :=
  P026NativeTensorOperator.operator A g (nativeFibres x d S hS hAb anchor A)
    (flatCoefficients x d S hS hAb anchor A) i s

theorem orderedFlatDerivative_all_slots {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor))
    (z : A.Model) (b : Fin (r+1) → A.Model) :
    orderedFlatDerivative x d S hS hAb anchor A g i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) -
        ∑ j, s z (Function.update (Fin.tail b) j
          (P026LC.nativeLC A g i z (b 0) (b j.succ))) := by
  rw [orderedFlatDerivative,P026NativeTensorOperator.operator,P026TensorAllSlots.derivative_apply]
  simp only [flatCoefficients,ContinuousLinearMap.zero_apply,add_zero]

theorem orderedFlatDerivative_smooth {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) :
    ContDiffOn ℝ ∞ (orderedFlatDerivative x d S hS hAb anchor A g i s) (A.domain i) :=
  P026NativeTensorOperator.operator_smooth A g _ (flatCoefficients x d S hS hAb anchor A)
    i contDiffOn_const s hs

theorem orderedFlatDerivative_arrow {r : ℕ} (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (s t : A.Model → NativeOrdered A.dimension r (InitialFibre x d S hS hAb anchor))
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hread : ∀ y ∈ A.arrowDomain a,
      t (A.arrow a y) = (nativeOrdered x d S hS hAb anchor A r).overlap a y (s y)) :
    orderedFlatDerivative x d S hS hAb anchor A g (A.targetChart a) t (A.arrow a z) =
      (nativeOrdered x d S hS hAb anchor A (r+1)).overlap a z
        (orderedFlatDerivative x d S hS hAb anchor A g (A.sourceChart a) s z) :=
  P026NativeTensorOperator.operator_preserves_arrow A g _
    (nativeCoefficients x d S hS hAb anchor A) (flatCoefficients x d S hS hAb anchor A)
    (nativeOrdered x d S hS hAb anchor A r) (nativeOrdered x d S hS hAb anchor A (r+1))
    a z hz s t hs ht hread (flatCoefficients_arrow x d S hS hAb anchor A a z)

/-- In rank zero only the original auxiliary coefficient derivative remains. -/
theorem orderedFlatDerivative_rank_zero (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension 0 (InitialFibre x d S hS hAb anchor))
    (z : A.Model) (b : Fin 1 → A.Model) :
    orderedFlatDerivative x d S hS hAb anchor A g i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) := by
  rw [orderedFlatDerivative_all_slots]
  simp

def localFlatExterior {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeAlternating A.dimension r (InitialFibre x d S hS hAb anchor)) :=
  P026NativeExteriorOperator.operator A (nativeFibres x d S hS hAb anchor A)
    (flatCoefficients x d S hS hAb anchor A) i s

theorem localFlatExterior_literal {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeAlternating A.dimension r (InitialFibre x d S hS hAb anchor)) :
    localFlatExterior x d S hS hAb anchor A i s = extDeriv s :=
  P026NativeExteriorOperator.operator_cap_literal_d A _
    (flatCoefficients x d S hS hAb anchor A) i rfl s

theorem localFlatExterior_arrow {r : ℕ} (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (s t : A.Model → NativeAlternating A.dimension r (InitialFibre x d S hS hAb anchor))
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hread : ∀ y ∈ A.arrowDomain a,
      t (A.arrow a y) = (nativeAlternating x d S hS hAb anchor A r).overlap a y (s y)) :
    localFlatExterior x d S hS hAb anchor A (A.targetChart a) t (A.arrow a z) =
      (nativeAlternating x d S hS hAb anchor A (r+1)).overlap a z
        (localFlatExterior x d S hS hAb anchor A (A.sourceChart a) s z) :=
  P026NativeExteriorOperator.operator_preserves_arrow A _
    (nativeCoefficients x d S hS hAb anchor A) (flatCoefficients x d S hS hAb anchor A)
    (nativeAlternating x d S hS hAb anchor A r) (nativeAlternating x d S hS hAb anchor A (r+1))
    a z hz s t hs ht hread (flatCoefficients_arrow x d S hS hAb anchor A a z)

#print axioms orderedFlatDerivative_arrow
#print axioms orderedFlatDerivative_all_slots
#print axioms localFlatExterior_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
