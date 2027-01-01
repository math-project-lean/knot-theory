import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalPuncturedSeedNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance newSeedMoveGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance newSeedMoveGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance newSeedMoveGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance newSeedMoveGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
def seedRegion (A : OriginalColumnSeed x d S hS hAb p) :=
  (actualNativeCoordinateDomain x d S p A.U A.z A.zin A.off A.out ∩ seedBox x d S hS hAb A) ∩ actualStrictTail S p
def moveSeed (A : OriginalColumnSeed x d S hS hAb p) (b : Model 4) (hb : b∈seedBox x d S hS hAb A) : OriginalColumnSeed x d S hS hAb p :=
  {A with seed := b, within := hb}
include hPositive D20 in
theorem genuine_connected_seed_transport (A : OriginalColumnSeed x d S hS hAb p) (O : Set (Model 4))
    (oO : IsOpen O) (cO : IsPreconnected O) (sub : O⊆seedRegion x d S hS hAb A)
    (ha : A.seed∈O) (b : Model 4) (hb : b∈O) :
    ∀ y∈seedBox x d S hS hAb A, ∀ l, originalCol x d S hS hAb anchor A l y =
      originalCol x d S hS hAb anchor (moveSeed x d S hS hAb A b (sub hb).1.2) l y := by
  intro y hy l
  let B := moveSeed x d S hS hAb A b (sub hb).1.2
  have H := actualCanonicalFullBoxColumn_matches_global x d S hS hAb hPositive anchor D20 p A.U A.op A.z A.zin A.off A.out A.c A.strict A.seed A.within
    O oO cO (fun _ h=>(sub h).1.1) (fun _ h=>(sub h).1.2)
    (fun q h=>actualStrictTail_coverPoint_time S p ⟨q,A.off (sub h).1.1.1⟩ (sub h).2) ha l hb
  let flat := fun (z : Model 4) (h : z∈seedBox x d S hS hAb A) => actualFlatMetricFrame S hS hAb p A.c A.strict z h
  let X := actualNativeCoordinateColumn x d S hS hAb anchor p A.U A.z A.zin A.off A.out l
  change X b=flat b (sub hb).1.2 ((flat A.seed A.within).symm (X A.seed)) at H
  change flat y hy ((flat A.seed A.within).symm (X A.seed))=flat y hy ((flat b (sub hb).1.2).symm (X b))
  rw [H,LinearIsometryEquiv.symm_apply_apply]
#print axioms genuine_connected_seed_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
