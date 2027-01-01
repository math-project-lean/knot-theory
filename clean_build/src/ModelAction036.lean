import FastBound
import ActualColour

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open GG28Construction Geometry.GG02.NormalizedFamily809
open SourceActualDeckCharacter SourceActualDeckCurvature SourceAdjointTrace SourceIdentityHeatCurvature
open SourceCliffordTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open Geometry.GG21PositiveAxisPoint Geometry.GG06.Rescue809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)


def rotationAnchor (i : Normalized809Index x d n S) : Completion.Surface d.disk :=
  match i with
  | .inr (.inr (.inl q)) => q.fst
  | _ => positiveAxisSurface anchor


open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable [NeZero n]

private theorem inverse_iso (p : Completion.Surface d.disk) (k : ZMod n) :
    (Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) k).symm =
      (S.atlas.charts p).isotropy (-(k.val:ℤ)) := by
  rw [← Geometry.GG26.originalFiniteIsometry_intCast, Int.cast_neg,Int.cast_natCast,
    ZMod.natCast_zmod_val]
  apply LinearIsometryEquiv.ext
  intro v
  let f := Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) k
  have h := Geometry.GG26.originalFiniteIsometry_inverse S.bundle (S.atlas.charts p) k (f.symm v)
  rw [show Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) k (f.symm v) = v
    from f.apply_symm_apply v] at h
  exact h.symm

theorem chart_inverse_iso (β : ℝ) (i : Normalized809Index x d n S)
    (k : ZMod (normalized809Family x d n S hn β i).order) (hk : k ≠ 0) :
    (originalChartNativeDeck x d n S anchor hn β i k).symm =
      (S.atlas.charts (rotationAnchor x d n S anchor i)).isotropy (-(k.val:ℤ)) := by
  rcases i with ⟨e|p,hp⟩|q
  · change ZMod 1 at k
    exact False.elim (hk (Subsingleton.elim (α := ZMod 1) _ _))
  · exact inverse_iso x d n S (positiveAxisSurface anchor) k
  rcases q with q|q
  · exact inverse_iso x d n S (positiveAxisSurface anchor) k
  rcases q with q|q
  · exact inverse_iso x d n S q.fst k
  · exact False.elim (hk (Subsingleton.elim (α := ZMod 1) _ _))

theorem selected_inverse_iso (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (D7 : GG07Data x d n S hn)
    (i : D7.native.Chart) (k : ZMod (D7.native.order i)) (hk : k ≠ 0)
    (v : selectedFibre x d n S hS hAb anchor hn D7 i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      ((selectedDeck x d n S hS hAb anchor hn D7 i k).symm v) =
    (S.atlas.charts (rotationAnchor x d n S anchor (D7.charts.finite.index i))).isotropy
      (-(k.val:ℤ)) (selectedCoordinates x d n S hS hAb anchor hn D7 i v) := by
  let f := selectedCoordinates x d n S hS hAb anchor hn D7 i
  let T := originalChartNativeDeck x d n S anchor hn D7.charts.beta (D7.charts.finite.index i) k
  have he := chart_inverse_iso x d n hn S anchor D7.charts.beta (D7.charts.finite.index i) k hk
  have hl : f (f.symm (T.symm (f v))) = T.symm (f v) := f.apply_symm_apply _
  have hr := DFunLike.congr_fun he (f v)
  k036_done hl.trans hr

#print axioms rotationAnchor
#print axioms chart_inverse_iso
#print axioms selected_inverse_iso
end Knot036.Chart
end
