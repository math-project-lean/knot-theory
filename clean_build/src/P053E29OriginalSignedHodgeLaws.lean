import P053E29OriginalCapHodge
/-! Naturality of the original calibrated inverse-Gram Hodge star for the
actual coefficient transport. This includes the nontrivial finite signed
action; no identity-coefficient simplification is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043SignedHodgeLaws
open P037OriginalFlat P039CalibratedHodge
open Geometry Geometry.GG26CanonicalFibre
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
  (B : NativeAdjointData A (nativeFibres x d S hS hAb anchor A))
  (R : NativeAlternatingTensorData A (nativeFibres x d S hS hAb anchor A) B 2)

include L

theorem arrow_all_slots (a : A.Arrow) (z : A.Model) (hz : z∈A.arrowDomain a)
    (T : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor))
    (v : Fin 2 → A.Model) :
    nativeHodge2 x d S hS hAb anchor A g b (A.targetChart a) (A.arrow a z)
      (R.overlap a z T) (fun j => A.derivative a z (v j)) =
      B.transition a z (nativeHodge2 x d S hS hAb anchor A g b (A.sourceChart a) z T v) := by
  have hc : 0 < (1:ℝ)*(A.derivative a z).toLinearMap.det*1 := by
    simpa using L.arrow_orientation a z hz
  have ht : ∀ v w : A.Model,
      R.overlap a z T ![A.derivative a z v,A.derivative a z w]=
      (B.transition a z).toContinuousLinearMap (T ![v,w]) := by
    intro v w
    rw [R.overlap_apply a z hz]
    apply congrArg (B.transition a z)
    apply congrArg T
    funext j
    fin_cases j <;> exact (A.derivative a z).symm_apply_apply _
  have h := P037Hodge.calibratedHodge_covariant b
    (g.tensor (A.sourceChart a) z) (g.tensor (A.targetChart a) (A.arrow a z))
    (A.derivative a z) (B.transition a z).toContinuousLinearMap
    1 1 (by norm_num) (by norm_num) hc (g.arrow_covariant a z hz)
    T (R.overlap a z T) ht
  exact congrArg (fun U => U v) h

theorem deck_all_slots (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model)
    (hz : z∈A.domain i)
    (T : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor))
    (v : Fin 2 → A.Model) :
    nativeHodge2 x d S hS hAb anchor A g b i (A.deck i k z)
      (R.deck i k z T) (fun j => A.deckDerivative i k z (v j)) =
      B.deck i k (nativeHodge2 x d S hS hAb anchor A g b i z T v) := by
  have hc : 0 < (1:ℝ)*(A.deckDerivative i k z).toLinearMap.det*1 := by
    simpa using L.deck_orientation i k z hz
  have ht : ∀ v w : A.Model,
      R.deck i k z T ![A.deckDerivative i k z v,A.deckDerivative i k z w]=
      (B.deck i k).toContinuousLinearMap (T ![v,w]) := by
    intro v w
    rw [R.deck_apply i k z hz]
    apply congrArg (B.deck i k)
    apply congrArg T
    funext j
    fin_cases j <;> exact (A.deckDerivative i k z).symm_apply_apply _
  have h := P037Hodge.calibratedHodge_covariant b
    (g.tensor i z) (g.tensor i (A.deck i k z))
    (A.deckDerivative i k z) (B.deck i k).toContinuousLinearMap
    1 1 (by norm_num) (by norm_num) hc (g.deck_covariant i k z hz)
    T (R.deck i k z T) ht
  exact congrArg (fun U => U v) h

def laws : NativeHodgeTwoLaws A (nativeFibres x d S hS hAb anchor A) B R
    (P039ActualCapHodge.nativeData x d S hS hAb anchor A g b) := by
  constructor
  · intro i k z hz T
    rw [P039ActualCapHodge.nativeData_actual,P039ActualCapHodge.nativeData_actual]
    apply ContinuousAlternatingMap.ext
    intro v
    have h := deck_all_slots x d S hS hAb anchor A L g b B R i k z hz T
      (fun j => (A.deckDerivative i k z).symm (v j))
    rw [R.deck_apply i k z hz]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  · intro a z hz T
    rw [P039ActualCapHodge.nativeData_actual,P039ActualCapHodge.nativeData_actual]
    apply ContinuousAlternatingMap.ext
    intro v
    have h := arrow_all_slots x d S hS hAb anchor A L g b B R a z hz T
      (fun j => (A.derivative a z).symm (v j))
    rw [R.overlap_apply a z hz]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

#print axioms arrow_all_slots
#print axioms deck_all_slots
#print axioms laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043SignedHodgeLaws
