import P043GlobalRemainingGeometryAssembly
import P043InitialFibreInstances
import P043CovariantLocalNaturality
import P043NativeMultiplierEnergy
import P053E29OriginalFlatSignedFoundation
import P043GlobalAddedChartReadback
import P043GlobalAddedScalarBounds
import P043RotationNativeLocalField
import P043GlobalOutgoingChartJetsPrefixAssembly

set_option linter.unusedSectionVars false


set_option maxErrors 1 -- P043_OUTGOING_CHART_DIAGNOSTIC
/-! Preserved helper: P043GlobalOutgoingChartEnergy. -/
section P043GlobalOutgoingChartEnergyAssemblyPart2


/-! Actual outgoing cap covariant jets on an open copy domain.  Only the
zeroth, all-slot field readback is assumed of the receiving core; the true
Levi-Civita pullback is derived from the original same-Q metric. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartEnergy
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG26CanonicalFibre GG28Construction P026Connection P026SelectedDerivative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas NativeFiniteJets P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationNativeLocalField P043GlobalOutgoingChartJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (q : actual962FullPiece x d n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outgoingChartLocal0 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance outgoingChartLocal1 : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance outgoingChartLocal2 : T2Space (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  SourceActualTwoCapGluing001.actualTwoCapAttachment_t2Space x d S.completion
local notation "C0" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "A0" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "D7" => P037PairedNative.atlas x d n S hn anchor w (.inl q)
local notation "D8" => P043GlobalAddedChartData.D8 x d n S hn anchor w hS (.inl q)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local instance selectedPointNormed : NormedAddCommGroup (F (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  selectedFibreNormed x d n S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))
local instance selectedPointInner : InnerProductSpace ℝ (F (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  selectedFibreInner x d n S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))
local instance selectedPointSpace : NormedSpace ℝ (F (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  (selectedFibreInner x d n S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
local instance selectedPointModule : Module ℝ (F (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule
local instance selectedPointMulAction : MulAction ℝ (F (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule.toDistribMulAction.toMulAction
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "Conn" => D01NativeCore.originalCoefficients (D7).native (D8).metric F C
local notation "Conn0" => coefficients x d S hS hAb anchor A0 g0
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "V" => InitialFibre x d S hS hAb anchor
local instance outgoingChartLocal3 : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outgoingChartLocal4 : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ} (s : CapCore x d n hn S hS hAb anchor w r)


open P043GlobalOutgoingChartJets


theorem raw_local_energy
    (j : (A0).Chart)
    (t : E4→NativeOrdered 4 r (F (0 : Fin (w.Q.D7.charts.finite.size + 1))))
    (U : Set E4) (hU : IsOpen U)
    (hUi : U⊆P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (ht : ContDiffOn ℝ ∞ t U)
    (hread : letI := CS
      ∀y∈U,∀b : Fin r→E4,
        colour x d n hn S hS hAb anchor w q (t y b)=
          localField x d S hS hAb anchor (𝓡 4) C0 cov s (param q) y b)
    (k : ℕ) (z : E4) (hz : z∈U) :
    letI := CS
    P043NativeTensorAlgebra.jetEnergy (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (C (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      t k (Geometry.GG37.nativeMetricFrame (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z) z=
      nativeJetEnergy Conn0 g0 s k j
        (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j z) := by
  letI := CS
  let f := P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j
  let eQ := Geometry.GG37.nativeMetricFrame (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z
  let e0 := fun a=>fderiv ℝ f z (eQ a)
  have heQ := Geometry.GG37.nativeMetricFrame_orthonormal (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z (hUi hz).1
  have he0 (a b : Fin 4) : (g0).tensor j (f z) (e0 a) (e0 b)=if a=b then 1 else 0 :=
    (P043GlobalOutgoingChartMetric.metric_pullback x d n hn S anchor w hS q j z
      (hUi hz) (eQ a) (eQ b)).trans (heQ a b)
  have hj : f z∈(A0).domain j := (C0 j).map_source (hUi hz).2.2
  have hEnergy := nativeJetPairing_self_eq_energy
    (A := A0) («V» := fun _ : (A0).Chart => V) (q := r) Conn0 g0 s k j (f z) hj
  refine Eq.trans ?_ hEnergy
  unfold P043NativeTensorAlgebra.jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro a ha
  have hFrame := pairing_in_any_actual_orthonormalFrame
    (A := A0) («V» := fun _ : (A0).Chart => V) (q := r+a) g0 j (f z) e0 he0
    (orderedCovariantTensorJet Conn0 s a j (f z))
    (orderedCovariantTensorJet Conn0 s a j (f z))
  refine Eq.trans ?_ hFrame
  unfold P043NativeTensorAlgebra.coefficientEnergy
  apply Finset.sum_congr rfl
  intro b hb
  have hr := raw_local_all_jets x d n hn S hS hAb anchor w q s j t U hU hUi ht hread
    a z hz (fun c=>eQ (b c))
  change ‖P043NativeTensorAlgebra.jet (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (C (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      t a z (fun c=>eQ (b c))‖^2=
    inner ℝ (orderedCovariantTensorJet Conn0 s a j (f z) (fun c=>e0 (b c)))
      (orderedCovariantTensorJet Conn0 s a j (f z) (fun c=>e0 (b c)))
  have hPairing := congrArg (fun v : V => inner ℝ v v) hr
  have hSelf := real_inner_self_eq_norm_sq
    (colour x d n hn S hS hAb anchor w q
      (P043NativeTensorAlgebra.jet (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)))
        (C (0 : Fin (w.Q.D7.charts.finite.size + 1))) t a z (fun c=>eQ (b c))))
  have hNorm := congrArg (fun value : ℝ => value^2)
    ((colour x d n hn S hS hAb anchor w q).norm_map
      (P043NativeTensorAlgebra.jet (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)))
        (C (0 : Fin (w.Q.D7.charts.finite.size + 1))) t a z (fun c=>eQ (b c))))
  exact (hPairing.trans (hSelf.trans hNorm)).symm


#print axioms raw_local_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartEnergy
end

end P043GlobalOutgoingChartEnergyAssemblyPart2

