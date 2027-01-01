import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24ActualLocalDomain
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

def actualCoordinateTotalizer (z : Model 4) : Model 4 := by
  classical
  exact if z∈U then z else z0

include hz0 in
theorem actualCoordinateTotalizer_mem (z : Model 4) : actualCoordinateTotalizer U z0 z∈U := by
  classical
  unfold actualCoordinateTotalizer
  split_ifs with hz
  · exact hz
  · exact hz0

include hz0 hoffU in
theorem actualCoordinateTotalizer_off (z : Model 4) :
    actualCoordinateTotalizer U z0 z∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart :=
  hoffU (actualCoordinateTotalizer_mem U z0 hz0 z)

include hendU in
theorem actualCoordinateTotalizer_end (z : Model 4) :
    (coverPoint n (S.atlas.charts p).chart
      ⟨actualCoordinateTotalizer U z0 z,actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU z⟩).val∈actualEndOpen S.completion true :=
  hendU ⟨actualCoordinateTotalizer U z0 z,actualCoordinateTotalizer_mem U z0 hz0 z⟩

include hU in
theorem actualCoordinateTotalizer_germ (z : Model 4) (hz : z∈U) :
    actualCoordinateTotalizer U z0 =ᶠ[𝓝 z] id := by
  classical
  filter_upwards [hU.mem_nhds hz] with y hy
  simp only [actualCoordinateTotalizer,if_pos hy,id_eq]

include hU in
theorem actualCoordinateTotalizer_smoothAt (z : Model 4) (hz : z∈U) :
    ContDiffAt ℝ ∞ (actualCoordinateTotalizer U z0) z :=
  contDiffAt_id.congr_of_eventuallyEq (actualCoordinateTotalizer_germ U hU z0 z hz)

def actualNativeCoordinateColumn (v : GG26CanonicalFibre.V S hS hAb anchor) : Model 4→AdjointModel :=
  actualLocalCanonicalNativeColumn x d S hS hAb anchor p (actualCoordinateTotalizer U z0)
    (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
    (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z0 v

def actualNativeCoordinateDomain : Set (Model 4) :=
  U ∩ actualLocalColumnDomain x d S p (actualCoordinateTotalizer U z0)
    (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
    (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z0

theorem actualNativeCoordinateDomain_center :
    z0∈actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU :=
  ⟨hz0,actualLocalColumnDomain_center x d S p _ _ _ z0⟩

include hPositive D20 hU in
theorem actualNativeCoordinateColumn_smoothOn (v : GG26CanonicalFibre.V S hS hAb anchor) :
    ContDiffOn ℝ ∞ (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v)
      (actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU) := by
  intro z hz
  have hg := actualCoordinateTotalizer_smoothAt U hU z0 z hz.1
  exact (actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20 p _ _ _
    (actualNativeSpatialBranch x d S p (actualCoordinateTotalizer U z0)
      (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
      (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z0)
    (actualNativeSpatialBranch_projection x d S p _ _ _ z0) v z
    (actualNativeSpatialBranch_continuousAt_on x d S p _ _ _ z0 z hz.2 hg) hg).contDiffWithinAt

include hPositive D20 hU in
theorem actualNativeCoordinateColumn_native_equation (v : GG26CanonicalFibre.V S hS hAb anchor)
    (z w : Model 4) (hz : z∈actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU)
    (ht : 1<actualAttachedTime d.disk (coverPoint n (S.atlas.charts p).chart ⟨z,hoffU hz.1⟩).val) :
    fderiv ℝ (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v) z w +
      actualReferenceCoverCoefficients S hS p z w
        (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v z)=0 := by
  have he := actualCoordinateTotalizer_germ U hU z0 z hz.1
  have hzv : actualCoordinateTotalizer U z0 z=z := he.self_of_nhds
  have hd : fderiv ℝ (actualCoordinateTotalizer U z0) z=ContinuousLinearMap.id ℝ (Model 4) := by
    rw [he.fderiv_eq]
    exact fderiv_id
  have hg := actualCoordinateTotalizer_smoothAt U hU z0 z hz.1
  have htime : 1<actualAttachedTime d.disk
      (actualNativeParameterPoint S p (actualCoordinateTotalizer U z0)
        (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU) z).val := by
    simpa only [actualNativeParameterPoint,hzv] using ht
  have h := actualLocalCanonicalNativeColumn_native_equation x d S hS hAb hPositive anchor D20
    p (actualCoordinateTotalizer U z0) (actualCoordinateTotalizer_off x d S p U z0 hz0 hoffU)
    (actualCoordinateTotalizer_end x d S p U z0 hz0 hoffU hendU) z0 z w v hg hz.2 htime
  simpa only [actualNativeCoordinateColumn,hzv,hd,ContinuousLinearMap.id_apply] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeCoordinateColumn_smoothOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeCoordinateColumn_native_equation
