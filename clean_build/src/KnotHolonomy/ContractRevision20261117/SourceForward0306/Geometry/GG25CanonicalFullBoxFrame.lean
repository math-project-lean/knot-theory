import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24DataConsumerGG25
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ColumnExtensionLaws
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

/-- The actual original V_D frame in the native trivialization, with the
literal cap-cover local branch. No freely chosen frame equivalence. -/
def actualCanonicalNativePointFrame (a : Model 4) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  let gamma := actualCoordinateTotalizer U z0
  let hoff := actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU
  let hend := actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU
  let L := actualNativeSpatialBranch x d S p gamma hoff hend z0
  let he := actualNativeSpatialBranch_projection x d S p gamma hoff hend z0
  (actualCanonicalPhysicalFrame x d S hS hAb anchor
    (actualNativeParameterLift x d S p gamma hoff hend L he a)).trans
      ((S.atlas.charts p).fiberIsometry ⟨gamma a,hoff a⟩)

theorem actualCanonicalNativePointFrame_readback (a : Model 4) (v : V S hS hAb anchor) :
    actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a v=
      actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v a := rfl

theorem actualCanonicalNativePointFrame_bracket (a : Model 4) (v w : V S hS hAb anchor) :
    actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a (originalFibreBracket v w)=
      actualModelBracket
        (actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a v)
        (actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a w) := by
  simp only [actualCanonicalNativePointFrame,LinearIsometryEquiv.trans_apply,
    actualCanonicalPhysicalFrame_bracket]
  exact originalChart_bracket S p
    ⟨actualCoordinateTotalizer U z0 a,actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU a⟩ _ _

def actualCanonicalFullBoxFrame (c : Model 4) (hc : c∈actualStrictTail S p)
    (a : Model 4) (ha : a∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (q : Model 4) (hq : q∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc)) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a).trans
    (actualFlatMetricFrame S hS hAb p c hc a ha).symm).trans
      (actualFlatMetricFrame S hS hAb p c hc q hq)

theorem actualCanonicalFullBoxFrame_readback (c : Model 4) (hc : c∈actualStrictTail S p)
    (a : Model 4) (ha : a∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (q : Model 4) (hq : q∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (v : V S hS hAb anchor) :
    actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq v=
      actualComparedColumnExtension S hS hAb p c hc
        (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v) a ha q := rfl

theorem actualCanonicalFullBoxFrame_initial (c : Model 4) (hc : c∈actualStrictTail S p)
    (a : Model 4) (ha : a∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc)) :
    actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha a ha=
      actualCanonicalNativePointFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU a := by
  ext v
  simp only [actualCanonicalFullBoxFrame,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem actualCanonicalFullBoxFrame_bracket (c : Model 4) (hc : c∈actualStrictTail S p)
    (a : Model 4) (ha : a∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (q : Model 4) (hq : q∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (v w : V S hS hAb anchor) :
    actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq (originalFibreBracket v w)=
      actualModelBracket
        (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq v)
        (actualCanonicalFullBoxFrame x d S hS hAb anchor p U z0 hz0 hoffU hendU c hc a ha q hq w) := by
  simp only [actualCanonicalFullBoxFrame,LinearIsometryEquiv.trans_apply,
    actualCanonicalNativePointFrame_bracket,actualFlatMetricFrame_inverse_bracket,actualFlatMetricFrame_bracket]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalFullBoxFrame_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalFullBoxFrame_readback
