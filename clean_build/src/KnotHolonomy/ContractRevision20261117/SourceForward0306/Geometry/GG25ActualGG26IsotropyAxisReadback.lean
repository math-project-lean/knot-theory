import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ChartIsotropyOnOriginalBox

set_option maxHeartbeats 8000000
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
local instance originalGG26GNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance originalGG26GNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance originalGG26GOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalGG26GOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
def targetOnActualDeck (B : OriginalColumnSeed x d S hS hAb p) (k i : ℕ) (v : V S hS hAb anchor) :=
  originalCol x d S hS hAb anchor B (rho S hS hAb anchor ((k:ZMod n) + -(i:ZMod n)) v)
include hPositive D20 in
theorem original_GG26_deck_axis [NeZero n] (a : axisPlane) (i : ℕ) (ha : a.val∈actualStrictTail S p)
    (out : uniformizingMap S.completion n (S.atlas.charts p).chart a.val∈actualEndOpen S.completion true) :
    ∃ (δ : ℝ) (A B : OriginalColumnSeed x d S hS hAb p) (k : ℕ),
      0<δ ∧ A.c=a.val ∧ B.c=a.val ∧ B.seed=deckCoordinates n (i:ℤ) A.seed ∧ k<n ∧
      (∀ v, HEq (((S.atlas.charts p).fiberIsometry (seedPoint x d S hS hAb B)).symm
          (targetOnActualDeck x d S hS hAb anchor B k i v B.seed))
        (actualCanonicalPhysicalFrame x d S hS hAb anchor ((actualOutgoingPositiveDeck x d S.completion n)^[i] (seedLift x d S hS hAb A)) v)) ∧
      ∀ y∈fixedNativeBox a.val δ, ∀ v, GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) (i:ZMod n)
          (originalCol x d S hS hAb anchor A v y)=
        targetOnActualDeck x d S hS hAb anchor B k i (rho S hS hAb anchor (i:ZMod n) v) (deckCoordinates n (i:ℤ) y) := by
  obtain ⟨δ,A,B,k,pos,ac,bc,rot,kn,kp,h⟩ := actual_chart_isotropy_full_axis x d S hS hAb hPositive anchor D20 a (i:ℤ) ha out
  refine ⟨δ,A,B,k,pos,ac,bc,rot,kn,?_,?_⟩
  · intro v
    have f := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k (seedLift x d S hS hAb A) (rho S hS hAb anchor (-(i:ZMod n)) v)
    rw [kp,←rho_add] at f
    simp only [targetOnActualDeck,original_seed_column_physical,LinearIsometryEquiv.symm_apply_apply]
    exact f.trans (actualFrame_iterate_signedReverse x d S hS hAb hPositive anchor D20 i (seedLift x d S hS hAb A) v)
  · intro y hy v
    have id := (originalIsotropyCore S.bundle (S.atlas.charts p)).integer_readback (i:ℤ)
    simp only [Int.cast_natCast] at id
    rw [id,targetOnActualDeck,←rho_add,add_assoc,neg_add_cancel,add_zero]
    exact h y hy v
#print axioms original_GG26_deck_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
