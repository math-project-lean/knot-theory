import P043CoreCapCylinderGlobalTarget

/-! Equality transport for the actual alternating-to-ordered quotient pullback,
proved before specializing to the original physical channel dictionaries. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalSignedTwo
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C0 : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cal : P037OrientedGeometry.CalibrationData I C0)
  (covers0 : ∀p : M,∃i,p∈(C0 i).source)
  (L : Diffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (base : ZMod n→Diffeomorph I I M M ∞)
  {X : Type} [TopologicalSpace X] (D : P043RotationQuotientAtlas.LinearCover X 4 n)
  (hconj : ∀k z,L.symm (D.deck k z)=base k (L.symm z))
local notation "C" => P037OrientedGeometry.charts I C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover I C0 cal covers0
local notation "A" => ofDiffeomorphicCover I C cv
local notation "Aq" => P043RotationQuotientAtlas.atlas D
local notation "Vq" => nativeFibres x d S hS hAb anchor Aq
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A
local notation "Roq" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A 2
local notation "Raq" => P043QuotientCoefficients.alternating x d S hS hAb anchor D26 D 2
local notation "ACq" => ActualNativeCores.TwoForm Aq Vq Bq Raq

include hconj in
theorem two_ordered_signed (s : ACq) :
    OrderedSigned x d S hS hAb anchor D26 I C cv base
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
        (P043CoreCapCylinderGlobalTarget.two x d S hS hAb anchor D26 I C0 cal covers0 L D s)) := by
  have heq := P043CoreCapCylinderGlobalTarget.two_inclusion
    x d S hS hAb anchor D26 I C0 cal covers0 L D s
  have hs := P043CoreCapCylinderGlobalTarget.ordered_signed
    x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj 2
      (NativeTargetJets.alternatingCoreToOrdered Raq (Roq 2) s)
  exact Eq.mpr
    (congrArg
      (fun t : OrderedCore x d S hS hAb anchor I C cv 2 =>
        OrderedSigned x d S hS hAb anchor D26 I C cv base t) heq) hs

#print axioms two_ordered_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalSignedTwo
