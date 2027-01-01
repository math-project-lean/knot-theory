import P026SelectedDerivative

/-! The actual GG31 ordered operator in degree zero is the same d+C
used to construct GG32. The empty-slot tensor is derived from the fibre
section by the canonical continuous linear isometry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG28Construction P026Connection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7

def rankZero (i : D7.native.Chart) (s : E4 → F i) : E4 → NativeOrdered 4 0 (F i) :=
  fun z => ContinuousMultilinearMap.uncurry0 ℝ E4 (s z)

theorem rankZero_smooth (i : D7.native.Chart) (s : E4 → F i)
    (hs : ContDiffOn ℝ ∞ s (D7.native.domain i)) :
    ContDiffOn ℝ ∞ (rankZero x d S hS hAb anchor hn D7 i s) (D7.native.domain i) :=
  ((continuousMultilinearCurryFin0 ℝ E4 (F i)).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn hs

/-- Exact one-slot readback of the actual D8/GG31 ordered operator. -/
theorem ordered_rankZero (i : D7.native.Chart) (s : E4 → F i) (z v : E4)
    (hs : DifferentiableAt ℝ s z) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i
      (rankZero x d S hS hAb anchor hn D7 i s) z ![v] =
    localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s z v := by
  let L : F i →L[ℝ] NativeOrdered 4 0 (F i) :=
    (continuousMultilinearCurryFin0 ℝ E4 (F i)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : fderiv ℝ (rankZero x d S hS hAb anchor hn D7 i s) z =
      L.comp (fderiv ℝ s z) :=
    (L.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  rw [ordered_all_slots, hd]
  simp only [Matrix.cons_val_zero, Finset.univ_eq_empty, Finset.sum_empty,
    sub_zero, ContinuousLinearMap.comp_apply, rankZero,
    ContinuousMultilinearMap.uncurry0_apply]
  rfl

#print axioms ordered_rankZero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
