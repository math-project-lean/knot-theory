import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualIsotropySeedReadback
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
local instance fullAxisChartGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance fullAxisChartGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance fullAxisChartGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fullAxisChartGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
def originalSeedCoefficient (A : OriginalColumnSeed x d S hS hAb p) (v : V S hS hAb anchor) :=
  (actualFlatMetricFrame S hS hAb p A.c A.strict A.seed A.within).symm
    (actualNativeCoordinateColumn x d S hS hAb anchor p A.U A.z A.zin A.off A.out v A.seed)
theorem original_seed_coefficient_read (A : OriginalColumnSeed x d S hS hAb p) (v : V S hS hAb anchor) (y : Model 4) :
    originalCol x d S hS hAb anchor A v y = actualLocalColourField S hS p A.c y (originalSeedCoefficient x d S hS hAb anchor A v) := rfl
include hPositive D20 in
theorem actual_chart_isotropy_full_axis [NeZero n] (a : axisPlane) (i : ℤ) (ha : a.val∈actualStrictTail S p)
    (out : uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈actualEndOpen S.completion true) :
    ∃ (δ : ℝ) (A B : OriginalColumnSeed x d S hS hAb p) (k : ℕ),
      0<δ ∧ A.c=a.val ∧ B.c=a.val ∧ B.seed=deckCoordinates n i A.seed ∧ k<n ∧
      (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb A)=seedLift x d S hS hAb B ∧
      ∀ y∈fixedNativeBox a.val δ, ∀ v, (S.atlas.charts p).isotropy i (originalCol x d S hS hAb anchor A v y)=
        originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) v) (deckCoordinates n i y) := by
  obtain ⟨δ,pos,_,sub,mp,law⟩ := GG17DeckFrame.exists_actual_deck_frame_equivariance S hS p hAb a.val ha i a.property
  obtain ⟨P⟩ := actual_outgoing_window x d S p p hS hAb hPositive anchor D20 a ha ha rfl out
  let O := P.W ∩ fixedNativeBox a.val δ
  obtain ⟨t,⟨tw,td⟩,nz⟩ := actualNormalComplement_dense.inter_open_nonempty O (P.isOpen.inter (fixedNativeBox_isOpen _ _))
    ⟨a.val,P.center,fixedNativeBox_center _ pos⟩
  let D := deckCoordinates n i
  have ot := P.posting.o₁ t; rw [(P.read t tw nz).1] at ot
  have ht : t∈outgoing_seed_domain x d S p := ⟨ot,P.endW _ tw⟩
  have dt : D t∈outgoing_seed_domain x d S p := ⟨GG17ConnectionDeck.actualDeck_offAxis S p i t ot,
    by change uniformizingMap S.completion n (S.atlas.charts p).chart (deckCoordinates n i t)∈actualEndOpen S.completion true; rw [(S.atlas.charts p).deck_base i t ot.1]; exact P.endW _ tw⟩
  let A := seeded_original_chart x d S hS hAb p a.val ha t ht (sub td)
  let B := seeded_original_chart x d S hS hAb p a.val ha (D t) dt (mp td)
  have sa : (seedPoint x d S hS hAb A).val=t := (actualCoordinateTotalizer_germ A.U A.op A.z A.seed ht).eq_of_nhds
  have sb : (seedPoint x d S hS hAb B).val=D t := (actualCoordinateTotalizer_germ B.U B.op B.z B.seed dt).eq_of_nhds
  obtain ⟨k,kn,kp,hseed⟩ := native_deck_rotated_seeds x d S hS hAb hPositive anchor D20 i A B (by rw [sa,sb])
  refine ⟨δ,A,B,k,pos,rfl,rfl,rfl,kn,kp,?_⟩
  intro y hy v
  let l := originalSeedCoefficient x d S hS hAb anchor A v
  let m := originalSeedCoefficient x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) v)
  have ss := hseed v
  change (S.atlas.charts p).isotropy i (actualLocalColourField S hS p a.val t l)=actualLocalColourField S hS p a.val (D t) m at ss
  have eq : (S.atlas.charts p).isotropy i l=m :=
    (actualFlatMetricFrame S hS hAb p a.val ha (D t) (mp td)).injective ((law t td l).trans ss)
  change (S.atlas.charts p).isotropy i (actualLocalColourField S hS p a.val y l)=actualLocalColourField S hS p a.val (D y) m
  rw [←eq]; exact (law y hy l).symm
#print axioms actual_chart_isotropy_full_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
