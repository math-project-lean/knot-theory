import P053SignedGlobalJets
import P037AuxiliaryTensorReadout

/-! The literal original constant coefficient connection and native metric
supply the full first-covariant overlap law on any raw atlas. This prefix
has no sign-refinement or packet dependency. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedPairing
open P037OriginalFlat
open NativeFiniteJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
local notation "V" => InitialFibre x d S hS hAb anchor

section Generic
variable {M : Type v} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)
local notation "Conn" => P053.SignedGlobalJets.connection A g V
local notation "B" => nativeCoefficients x d S hS hAb anchor A

theorem covariant_is_flat {q : ℕ} (i : A.Chart)
    (f : A.Model → NativeOrdered A.dimension q V) (z : A.Model) :
    orderedCovariantTensor Conn i f z = orderedFlatDerivative x d S hS hAb anchor A g i f z := by
  rw [P053.SignedGlobalJets.covariant_is_operator]
  rfl

theorem firstArrow : ActualFirstCovariantArrowLaw B Conn := by
  intro q f hs hf a z hz v
  let Rq := nativeOrdered x d S hS hAb anchor A q
  let Rq1 := nativeOrdered x d S hS hAb anchor A (q+1)
  have hr : ∀ y ∈ A.arrowDomain a,
      f (A.targetChart a) (A.arrow a y) = Rq.overlap a y (f (A.sourceChart a) y) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro w
    rw [Rq.overlap_apply a y hy]
    have hh := hf a y hy (fun j => (A.derivative a y).symm (w j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  have hd := orderedFlatDerivative_arrow x d S hS hAb anchor A g a z hz
    (f (A.sourceChart a)) (f (A.targetChart a)) (hs _) (hs _) hr
  rw [← covariant_is_flat x d S hS hAb anchor A g,
    ← covariant_is_flat x d S hS hAb anchor A g] at hd
  have hv := congrArg (fun T => T (fun j => A.derivative a z (v j))) hd
  rw [Rq1.overlap_apply a z hz] at hv
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv
end Generic

#print axioms covariant_is_flat
#print axioms firstArrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedPairing
end
