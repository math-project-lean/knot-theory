import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualCrossChartFrameGram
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
local instance seedDeckNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance seedDeckNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance seedDeckOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance seedDeckOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
variable {p : Completion.Surface d.disk}
def seedPoint (A : OriginalColumnSeed x d S hS hAb p) : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart :=
  ⟨actualCoordinateTotalizer A.U A.z A.seed,actualCoordinateTotalizer_off x d S p A.U A.z A.zin A.off A.seed⟩
def seedLift (A : OriginalColumnSeed x d S hS hAb p) : ActualPulledEndCover x d S :=
  let g := actualCoordinateTotalizer A.U A.z
  let o := actualCoordinateTotalizer_off x d S p A.U A.z A.zin A.off
  let h := actualCoordinateTotalizer_end x d S p A.U A.z A.zin A.off A.out
  actualNativeParameterLift x d S p g o h (actualNativeSpatialBranch x d S p g o h A.z)
    (actualNativeSpatialBranch_projection x d S p g o h A.z) A.seed
theorem original_seed_column_physical (A : OriginalColumnSeed x d S hS hAb p) (l : V S hS hAb anchor) :
    originalCol x d S hS hAb anchor A l A.seed =
      (S.atlas.charts p).fiberIsometry (seedPoint x d S hS hAb A)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (seedLift x d S hS hAb A) l) :=
  actualCanonicalFullBoxColumn_initial x d S hS hAb anchor p A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within l
include hPositive D20 in
theorem actual_signed_full_seed [NeZero n] (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂)
    (ha : A.seed∈A.U) (hb : B.seed∈B.U) (hw : A.seed∈P.W) (nr : normalProjection A.seed≠0)
    (matchB : boxTotal P.base A.seed=B.seed) :
    ∃ k : ℕ,k<n ∧ (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb A)=seedLift x d S hS hAb B ∧
    ∀ l, P.J A.seed (originalCol x d S hS hAb anchor A l A.seed)=
      originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) l) B.seed := by
  let z := seedPoint x d S hS hAb A
  let w := seedPoint x d S hS hAb B
  let e := seedLift x d S hS hAb A
  let f := seedLift x d S hS hAb B
  have rd := P.read A.seed hw nr
  have zz : (⟨P.u A.seed,P.posting.o₁ A.seed⟩ : OffAxisSource (G:=S.completion) n C₁)=z :=
    Subtype.ext (rd.1.trans (actualCoordinateTotalizer_germ A.U A.op A.z A.seed ha).eq_of_nhds.symm)
  have ww : (⟨P.v A.seed,P.posting.o₂ A.seed⟩ : OffAxisSource (G:=S.completion) n C₂)=w :=
    Subtype.ext (rd.2.1.trans (matchB.trans (actualCoordinateTotalizer_germ B.U B.op B.z B.seed hb).eq_of_nhds.symm))
  have cp : coverPoint n C₁ z=coverPoint n C₂ w := (congrArg (coverPoint n C₁) zz.symm).trans ((P.posting.eq A.seed).trans (congrArg (coverPoint n C₂) ww))
  have ep : e.val.2=f.val.2 := Subtype.ext cp
  obtain ⟨k,kn,kp⟩ := actualOutgoingSheet_orbit_positive x d n S.completion e f ep
  refine ⟨k,kn,kp,?_⟩; intro l
  have ph := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k e l
  rw [kp] at ph
  have ch := change_of_heq x d S p₁ p₂ z w cp (originalCol x d S hS hAb anchor A l A.seed)
    (originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) l) B.seed) (by
      simp only [original_seed_column_physical,LinearIsometryEquiv.symm_apply_apply,z,w]; exact ph.symm)
  rw [rd.2.2]
  have same : gaugeAlong x d S p₁ p₂ P.u P.v P.posting A.seed = nativePhysicalChange x d S p₁ p₂ z w cp := by
    unfold gaugeAlong; congr 1
  rw [same]; exact ch
#print axioms actual_signed_full_seed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
