import P043GlobalRemainingGeometryAssembly
import P043InitialFibreInstances
import P043CovariantLocalNaturality
import P043NativeMultiplierEnergy
import P053E29OriginalFlatSignedFoundation
import P043GlobalAddedChartReadback
import P043GlobalAddedScalarBounds
import P043RotationNativeLocalField

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_OUTGOING_CHART_DIAGNOSTIC
/-! Preserved helper: P043GlobalOutgoingChartJets. -/
section P043GlobalOutgoingChartEnergyAssemblyPart1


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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG26CanonicalFibre GG28Construction P026Connection P026SelectedDerivative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas NativeFiniteJets P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe uE uV uW


/-- The unchanged zero-connection identity with a constant colour map,
proved once over generic normed spaces before its actual selected-fibre use. -/
private theorem constant_colour_zero
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E → E →L[ℝ] V →L[ℝ] V) (T : V →L[ℝ] W)
    (hA : A = 0) (z a z' a' : E) (v : V) :
    T (A z a v) =
      fderiv ℝ (fun _ : E => T) z a v +
        (0 : E → E →L[ℝ] W →L[ℝ] W) z' a' (T v) := by
  subst A
  simp

#print axioms constant_colour_zero


/-- Reuse the proved flat naturality theorem at the original coefficient
function when its equality to zero has been proved. -/
private theorem constant_zero_source_jets
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Γ Δ : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] V →L[ℝ] V) (hA : A = 0)
    (f : E → E) (T : V →L[ℝ] W)
    {r : ℕ} (s : E → P026TensorAllSlots.Tensor r E V)
    (t : E → P026TensorAllSlots.Tensor r E W)
    (U Q : Set E) (hU : IsOpen U) (hQ : IsOpen Q) (hm : MapsTo f U Q)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΔ : ContDiffOn ℝ ∞ Δ Q)
    (hf : ContDiffOn ℝ ∞ f U)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t Q)
    (hread : ∀ z∈U, ∀ a : Fin r → E,
      t (f z) (fun j => fderiv ℝ f z (a j)) = T (s z a))
    (hmetric : ∀ z∈U, ∀ w v,
      fderiv ℝ f z (Γ z w v) = fderiv ℝ (fderiv ℝ f) z w v +
        Δ (f z) (fderiv ℝ f z w) (fderiv ℝ f z v))
    (k : ℕ) (z : E) (hz : z∈U) (a : Fin (r+k) → E) :
    P043NativeTensorAlgebra.jet Δ (0 : E → E →L[ℝ] W →L[ℝ] W) t k
      (f z) (fun j => fderiv ℝ f z (a j)) =
      T (P043NativeTensorAlgebra.jet Γ A s k z a) := by
  subst A
  exact P043CovariantLocalNaturality.flat_all_jets Γ Δ f T s t U Q
    hU hQ hm hΓ hΔ hf hs ht hread hmetric k z hz a

#print axioms constant_zero_source_jets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (q : actual962FullPiece x d n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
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
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
abbrev CapCore (r : ℕ) :=
  letI := CS
  OrderedCore x d S hS hAb anchor (𝓡 4) C0 cov r

variable {r : ℕ} (s : CapCore x d n hn S hS hAb anchor w r)



def colour : F (0 : Fin (w.Q.D7.charts.finite.size + 1))≃ₗᵢ[ℝ]V :=
  (e (0 : Fin (w.Q.D7.charts.finite.size + 1))).trans (P043InitialFibreInstances.frame x d S hS hAb anchor)


set_option diagnostics false in
theorem raw_local_all_jets
    (j : (A0).Chart)
    (t : E4→NativeOrdered 4 r (F (0 : Fin (w.Q.D7.charts.finite.size + 1))))
    (U : Set E4) (hU : IsOpen U)
    (hUi : U⊆P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (ht : ContDiffOn ℝ ∞ t U)
    (hread : letI := CS
      ∀y∈U,∀b : Fin r→E4,
        colour x d n hn S hS hAb anchor w q (t y b)=
          localField x d S hS hAb anchor (𝓡 4) C0 cov s (param q) y b)
    (k : ℕ) (z : E4) (hz : z∈U) (b : Fin (r+k)→E4) :
    letI := CS
    orderedCovariantTensorJet Conn0 s k j
        (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j z)
        (fun a=>fderiv ℝ (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j) z (b a))=
      colour x d n hn S hS hAb anchor w q
        (P043NativeTensorAlgebra.jet (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (C (0 : Fin (w.Q.D7.charts.finite.size + 1))) t k z b) := by
  letI := CS
  let f := P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j
  let T : F (0 : Fin (w.Q.D7.charts.finite.size + 1)) →L[ℝ] V := (colour x d n hn S hS hAb anchor w q).toContinuousLinearEquiv.toContinuousLinearMap
  have hmap : MapsTo f U ((A0).domain j) := fun y hy=>(C0 j).map_source (hUi hy).2.2
  have hf : ContDiffOn ℝ ∞ f U := f.contMDiffOn_toFun.contDiffOn.mono (fun _ hy=>(hUi hy).2)
  have hzero := outgoing_coefficient_zero x d S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1)) q rfl
  have hNative := congrArg
    (fun J : E4 → NativeOrdered 4 (r+k) V =>
      J (f z) (fun a : Fin (r+k) => fderiv ℝ f z (b a)))
    (P043NativeMultiplierEnergy.orderedCovariantTensorJet_eq_jet
      (A := A0) («V» := fun _ : (A0).Chart => V) (q := r) Conn0 s k j)
  have hJets := constant_zero_source_jets
    (E := E4) («V» := F (0 : Fin (w.Q.D7.charts.finite.size + 1))) (W := V)
    (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (P026LC.nativeLC A0 g0 j)
    (C (0 : Fin (w.Q.D7.charts.finite.size + 1))) hzero
    f T t (s.val j) U ((A0).domain j) hU ((A0).domain_open j) hmap
    ((P026LC.nativeLC_smooth (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hy=>(hUi hy).1))
    (P026LC.nativeLC_smooth A0 g0 j)
    hf ht (NativeCompactCore.core_smooth s j)
    (by
      intro y hy a
      exact (localField_chart x d S hS hAb anchor (𝓡 4) C0 cov s (param q)
        j y (hUi hy).2 a).symm.trans (hread y hy a).symm)
    (by
      intro y hy a v
      have hMetric := P043GlobalOutgoingChartMetric.lc_pullback x d n hn S anchor w hS q j y (hUi hy) a v
      exact hMetric)
    k z hz b
  exact hNative.trans hJets


#print axioms raw_local_all_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartJets
end

end P043GlobalOutgoingChartEnergyAssemblyPart1
