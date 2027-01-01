import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativeCoordinateDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ColumnComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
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

include hU in

theorem actualNativeCoordinateDomain_open :
    IsOpen (actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hg := actualCoordinateTotalizer_smoothAt U hU z0 z hz.1
  have hc := actualNativeEndPoint_continuousAt x d S p (actualCoordinateTotalizer U z0)
    (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
    (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z hg
  have hb := hc.eventually ((actualPhysicalBranchDomain_open x d S.completion n
    (actualNativeEndPoint x d S p (actualCoordinateTotalizer U z0)
      (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
      (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z0)).mem_nhds hz.2)
  exact inter_mem (hU.mem_nhds hz.1) hb

open GG25Axis GG14 GG16 GG24Overlap
include hPositive D20 hU in
theorem actualCanonicalColumn_GG25_comparison
    (c : Model 4) (hc : c∈actualStrictTail S p)
    (A : Set (Model 4)) (hopen : IsOpen A) (hconn : IsPreconnected A)
    (hdom : A⊆actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU)
    (hbox : A⊆fixedNativeBox c (actualFlatMetricRadius S hS hAb p c hc))
    (htime : ∀(z : Model 4)(hz : z∈A), 1<actualAttachedTime d.disk
      (coverPoint n (S.atlas.charts p).chart ⟨z,hoffU (hdom hz).1⟩).val)
    (v : GG26CanonicalFibre.V S hS hAb anchor)
    (a : Model 4) (ha : a∈A) :
    EqOn (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v)
      (actualComparedColumnExtension S hS hAb p c hc
        (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v) a (hbox ha)) A := by
  apply actualComparedColumnExtension_eq S hS hAb p c hc A hopen hconn hbox
  · exact (actualNativeCoordinateColumn_smoothOn x d S hS hAb hPositive anchor D20 p U hU z0 hz0 hoffU hendU v).mono hdom
  · intro z hz w
    exact actualNativeCoordinateColumn_native_equation x d S hS hAb hPositive anchor D20 p U hU z0 hz0 hoffU hendU v z w (hdom hz) (htime z hz)
  · exact ha
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalColumn_GG25_comparison
