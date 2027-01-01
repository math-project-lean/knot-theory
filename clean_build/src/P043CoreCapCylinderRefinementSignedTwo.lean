import P043CoreCapCylinderRefinementTwo

/-! The actual all-centre quotient two-form inclusion is signed by equality
transport at generic geometric parameters before physical specialization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementSignedTwo
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043QuotientAtlasAllRefinement
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I
    (charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => P043LocalQuotientAtlas.atlas I Cs base D
local notation "V1" => nativeFibres x d S hS hAb anchor A1
local notation "B1" => P043LocalQuotientCoefficients.adjoint x d S hS hAb anchor D26 I Cs base D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A0
local notation "Ro1" => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I Cs base D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A0 2
local notation "Ra1" => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I Cs base D 2
local notation "AC1" => ActualNativeCores.TwoForm A1 V1 B1 Ra1

theorem upTwo_ordered_signed (s : AC1) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
        (P043CoreCapCylinderRefinementTarget.upTwo
          x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)) := by
  have heq := P043CoreCapCylinderRefinementTarget.upTwo_inclusion
    x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s
  have hs := P043CoreCapCylinderRefinementTarget.upOrdered_signed
    x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2) s)
  exact Eq.mpr
    (congrArg
      (fun t : OrderedCore x d S hS hAb anchor I C covers 2 =>
        OrderedSigned x d S hS hAb anchor D26 I C covers base t) heq) hs

#print axioms upTwo_ordered_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementSignedTwo
