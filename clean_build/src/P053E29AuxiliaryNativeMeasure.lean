import P053E29AuxiliaryNativeForms
import P053IncomingBallChartMeasure
import P053OutgoingCapChartMeasure
import P053CylinderChartMeasure
import P053TailChartMeasure

/-! The four literal original raw chart measures. Caps include their full
interior and both seam sides; cylinders include every original translate.
The raw chart order appears once, independently of the global 1/n quotient. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeSobolevCompletion

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "C" => connection x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part
local notation "hC" => connection_coefficient_smooth x d S hS hAb anchor hn G part
local notation "hΓ" => connection_christoffel_smooth x d S hS hAb anchor hn G part
local notation "LC" => rawAtlas_liftComplete x d S hS anchor hn G part
local notation "hCov" => auxiliary_firstArrow x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "μ" => nativeMeasure x d S hS anchor hn G part

local instance measureAmbientNativeFinite : IsFiniteMeasureOnCompacts μ :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part



theorem nativeChart_measure : ∀ i,
    Measure.map ((atlas x d S hS anchor hn G part).projection i)
      (P053.NativeChartMeasure.coordinateMeasure (atlas x d S hS anchor hn G part) i
        (fun z => ((atlas x d S hS anchor hn G part).order i : ℝ)⁻¹ *
          I06956.metricDensity (metric x d S hS anchor hn G part) i z)) =
      (nativeMeasure x d S hS anchor hn G part).restrict
        ((atlas x d S hS anchor hn G part).projection i ''
          (atlas x d S hS anchor hn G part).domain i) := by
  cases part with
  | incomingCylinder => exact P053CylinderMeasure.incoming_nativeChart_measure x d n hn S hS
  | outgoingCylinder => exact P053CylinderMeasure.outgoing_nativeChart_measure x d n hn S anchor G
  | incomingCap =>
      intro i
      rcases i with p | ia
      · cases p
        have ho : (atlas x d S hS anchor hn G .incomingCap).order (.inl ()) = 1 := rfl
        simp only [P053.NativeChartMeasure.coordinateMeasure,ho,Nat.cast_one,inv_one,one_mul]
        exact P053CapChartMeasure.incoming_ball_atlas_measure x d n hn S anchor G hS
      · exact P053CapChartMeasure.incoming_tail_atlas_measure x d n hn S anchor G hS ia
  | outgoingCap =>
      intro i
      rcases i with p | ia
      · have ho : (atlas x d S hS anchor hn G .outgoingCap).order (.inl p) = 1 := rfl
        simp only [P053.NativeChartMeasure.coordinateMeasure,ho,Nat.cast_one,inv_one,one_mul]
        exact P053CapChartMeasure.outgoing_cap_atlas_measure x d n hn S anchor G hS p
      · exact P053CapChartMeasure.outgoing_tail_atlas_measure x d n hn S anchor G hS ia

#print axioms nativeChart_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
