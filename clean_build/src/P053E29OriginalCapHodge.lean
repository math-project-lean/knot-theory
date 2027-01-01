import P053E29OriginalCalibratedHodgeOperator
import P053E29OriginalCalibratedHodgeAlgebra
/-! Actual NativeHodgeTwoData/Laws for the original calibrated auxiliary
atlases. These are the original inverse-Gram Hodge readouts, with proved
smoothness, involution, all deck directions, and all overlap directions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapHodge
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

def nativeData : NativeHodgeTwoData A (nativeFibres x d S hS hAb anchor A) where
  star i z := starOperator b (InitialFibre x d S hS hAb anchor) (g.tensor i z)
  smooth i := starOperator_smooth b (InitialFibre x d S hS hAb anchor)
    (g.tensor i) (A.domain i) (g.smooth i) (fun z hz =>
      P039CalibratedHodge.metricGram_positive b (g.tensor i z)
        (g.symmetric i z hz) (g.positive i z hz))
  involution i z hz T := by
    rw [starOperator_actual,starOperator_actual]
    exact calibratedHodge_twice b (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz) T

theorem nativeData_actual (i : A.Chart) (z : A.Model)
    (T : NativeAlternating A.dimension 2 (InitialFibre x d S hS hAb anchor)) :
    (nativeData x d S hS hAb anchor A g b).star i z T =
      nativeHodge2 x d S hS hAb anchor A g b i z T :=
  starOperator_actual b (InitialFibre x d S hS hAb anchor) (g.tensor i z) T

def nativeLaws : NativeHodgeTwoLaws A (nativeFibres x d S hS hAb anchor A)
    (nativeCoefficients x d S hS hAb anchor A)
    (nativeAlternating x d S hS hAb anchor A 2)
    (nativeData x d S hS hAb anchor A g b) := by
  constructor
  · intro i k z hz T
    rw [nativeData_actual,nativeData_actual]
    apply ContinuousAlternatingMap.ext
    intro v
    have he := nativeHodge2_deck_all_slots x d S hS hAb anchor A L g b i k z hz T
      (fun j => (A.deckDerivative i k z).symm (v j))
    rw [nativeAlternating_deck_all_slots x d S hS hAb anchor A 2 i k z hz]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using he
  · intro a z hz T
    rw [nativeData_actual,nativeData_actual]
    exact nativeHodge2_arrow x d S hS hAb anchor A L g b a z hz T


#print axioms nativeData
#print axioms nativeLaws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapHodge
