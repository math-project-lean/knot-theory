import P043OutgoingRawChartEnergy

set_option linter.unusedSectionVars false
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
attribute [local instance] outgoingChartLocal0
attribute [local instance] outgoingChartLocal1
attribute [local instance] outgoingChartLocal2
local notation "C0" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "A0" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "D7" => P037PairedNative.atlas x d n S hn anchor w (.inl q)
local notation "D8" => P043GlobalAddedChartData.D8 x d n S hn anchor w hS (.inl q)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
attribute [local instance] selectedPointNormed
attribute [local instance] selectedPointInner
attribute [local instance] selectedPointSpace
attribute [local instance] selectedPointModule
attribute [local instance] selectedPointMulAction
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "Conn" => D01NativeCore.originalCoefficients (D7).native (D8).metric F C
local notation "Conn0" => coefficients x d S hS hAb anchor A0 g0
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "V" => InitialFibre x d S hS hAb anchor
attribute [local instance] outgoingChartLocal3
attribute [local instance] outgoingChartLocal4
variable {r : ℕ} (s : CapCore x d n hn S hS hAb anchor w r)


open P043GlobalOutgoingChartJets


local instance selectedPointOrderedSMul :
    SMul ℝ (NativeOrdered 4 r (F (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
  ContinuousMultilinearMap.instSMul (R' := ℝ) (A := ℝ)
    (M₁ := fun _ : Fin r => NativeE 4)
    (M₂ := F (0 : Fin (w.Q.D7.charts.finite.size + 1)))


theorem multiplied_energy (j : (A0).Chart)
    (t : E4→NativeOrdered 4 r (F (0 : Fin (w.Q.D7.charts.finite.size + 1)))) (rho : E4→ℝ)
    (U : Set E4) (hU : IsOpen U)
    (hUi : U⊆P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (ht : ContDiffOn ℝ ∞ t U) (hrho : ContDiffOn ℝ ∞ rho U)
    (hread : letI := CS
      ∀y∈U,∀b : Fin r→E4,
        colour x d n hn S hS hAb anchor w q (t y b)=
          localField x d S hS hAb anchor (𝓡 4) C0 cov s (param q) y b)
    (m : ℕ) (B : ℝ) (hB : 0≤B) (z : E4) (hz : z∈U)
    (hb : ∀k≤m,P043NativeTensorAlgebra.coefficientL1
      (Geometry.GG37.nativeMetricFrame (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z)
      (P043NativeTensorAlgebra.jet (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)))
        (0 : E4→E4→L[ℝ]ℝ→L[ℝ]ℝ) (P043NativeTensorAlgebra.scalarSeed rho) k z)≤B) :
    letI := CS
    P043NativeTensorAlgebra.jetEnergy (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (C (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (fun y=>rho y • t y) m (Geometry.GG37.nativeMetricFrame (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z) z≤
    (P043NativeTensorAlgebra.multiplierBudget 4 r m B)^2 *
      nativeJetEnergy Conn0 g0 s m j
        (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j z) := by
  letI := CS
  have h := P043NativeTensorAlgebra.scalar_mul_jet_energy_bound
    (P026LC.nativeLC (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))) (C (0 : Fin (w.Q.D7.charts.finite.size + 1))) hU
    ((P026LC.nativeLC_smooth (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hy=>(hUi hy).1))
    ((selectedCoefficients_smooth x d S hS hAb anchor hn D7 (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hy=>(hUi hy).1))
    rho t hrho ht m z hz (Geometry.GG37.nativeMetricFrame (D7).native (D8).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) z) B hB hb
  have hEnergy := raw_local_energy x d n hn S hS hAb anchor w q s j t U hU hUi ht hread m z hz
  exact le_of_le_of_eq h
    (congrArg (fun E : ℝ => (P043NativeTensorAlgebra.multiplierBudget 4 r m B)^2 * E) hEnergy)

#print axioms multiplied_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartEnergy
end

end P043GlobalOutgoingChartEnergyAssemblyPart2

