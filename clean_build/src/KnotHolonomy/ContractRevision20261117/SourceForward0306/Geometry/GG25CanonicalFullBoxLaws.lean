import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CanonicalFullBoxFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG22 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21EndCoverFrameChange GG21AdjointConjugation
open GG13CoverLift GG13CoverNative GG21WithinEndpoint GG21EndBoundaryCurve
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
  (p : Completion.Surface d.disk)
  (U : Set (Model 4)) (hU : IsOpen U) (z0 : Model 4) (hz0 : z0∈U)
  (hoffU : U ⊆ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hendU : ∀z : U,(coverPoint n (S.atlas.charts p).chart ⟨z.val,hoffU z.property⟩).val∈actualEndOpen S.completion true)
open GG01 GG13

open GG24 GG25Axis GG14 GG16 GG24Overlap GG26CanonicalFibre


variable (c : Model 4) (hc : c∈actualStrictTail S p)
    (a : Model 4) (ha : a∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))

def actualCanonicalFullBoxColumn (v : V S hS hAb anchor) : Model 4→AdjointModel :=
  actualComparedColumnExtension S hS hAb p c hc
    (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v) a ha

theorem actualCanonicalFullBoxColumn_smooth (v : V S hS hAb anchor) :
    ContDiffOn ℝ ∞ (actualCanonicalFullBoxColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha v)
      (fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc)) :=
  actualComparedColumnExtension_smooth S hS hAb p c hc _ a ha

theorem actualCanonicalFullBoxColumn_parallel (v : V S hS hAb anchor) (q w : Model 4)
    (hq : q∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc)) :
    fderiv ℝ (actualCanonicalFullBoxColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha v) q w+
      actualReferenceCoverCoefficients S hS p q w
        (actualCanonicalFullBoxColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha v q)=0 :=
  actualComparedColumnExtension_parallel S hS hAb p c hc _ a ha q hq w

theorem actualCanonicalFullBoxColumn_initial (v : V S hS hAb anchor) :
    actualCanonicalFullBoxColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha v a=
      actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v a :=
  actualComparedColumnExtension_initial S hS hAb p c hc _ a ha

theorem actualCanonicalFullBoxFrame_volume (q : Model 4)
    (hq : q∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (v w r : V S hS hAb anchor) :
    (1/2:ℝ)*inner ℝ
      (actualModelBracket
        (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq v)
        (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq w))
      (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq r)=
        fibreVolume S hS hAb anchor v w r := by
  rw [←actualCanonicalFullBoxFrame_bracket,
    (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq).inner_map_map]
  rfl

include hPositive D20 hU in
theorem actualCanonicalFullBoxColumn_matches_global
    (A : Set (Model 4)) (hopen : IsOpen A) (hconn : IsPreconnected A)
    (hdom : A⊆actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU)
    (hbox : A⊆fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (htime : ∀(q : Model 4)(hq : q∈A),1<actualAttachedTime d.disk
      (coverPoint n (S.atlas.charts p).chart ⟨q,hoffU (hdom hq).1⟩).val)
    (haA : a∈A) (v : V S hS hAb anchor) :
    EqOn (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v)
      (actualCanonicalFullBoxColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha v) A :=
  actualGG24Data_to_GG25 x d S hS hAb hPositive anchor D20 p U hU z0 hz0 hoffU hendU
    c hc A hopen hconn hdom hbox htime v a haA
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalFullBoxColumn_matches_global
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalFullBoxColumn_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalFullBoxFrame_volume
