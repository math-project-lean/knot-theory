import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FullSeedPhysicalDeck
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SeededCommonBallComparison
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
local instance signedFrameGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance signedFrameGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance signedFrameGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance signedFrameGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
def seedFrame {p : Completion.Surface d.disk} (A : OriginalColumnSeed x d S hS hAb p) (y : Model 4) (hy : y∈seedBox x d S hS hAb A) :=
  actualCanonicalFullBoxFrame x d S hS hAb anchor p A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within y hy
include hPositive D20 in
theorem full_signed_frame_equality [NeZero n] (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂)
    (z : Model 4) (r : ℝ) (sub : ∀ q∈Metric.ball z r, q∈P.W ∧ q∈seedBox x d S hS hAb A ∧ boxTotal P.base q∈seedBox x d S hS hAb B)
    (ha : A.seed∈A.U) (hb : B.seed∈B.U) (inBall : A.seed∈Metric.ball z r) (nr : normalProjection A.seed≠0)
    (matchB : boxTotal P.base A.seed=B.seed) :
    ∃ k : ℕ,k<n ∧ (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb A)=seedLift x d S hS hAb B ∧
    ∀ y∈Metric.ball z r, ∀ l, P.J y (originalCol x d S hS hAb anchor A l y)=
      originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) l) (boxTotal P.base y) := by
  obtain ⟨k,kn,kp,seed⟩ := actual_signed_full_seed x d S p₁ p₂ hS hAb hPositive anchor D20 P A B ha hb (sub _ inBall).1 nr matchB
  refine ⟨k,kn,kp,?_⟩; intro y hy l
  let F := boxTotal P.base
  let Y := originalCol x d S hS hAb anchor B
  let X := originalCol x d S hS hAb anchor A
  let T := rho S hS hAb anchor (k:ZMod n)
  let E := seedFrame x d S hS hAb anchor B (F y) (sub y hy).2.2
  let E₀ := seedFrame x d S hS hAb anchor B B.seed B.within
  apply ext_inner_right ℝ; intro v
  obtain ⟨v,rfl⟩ := E.surjective v
  have g := actual_gram_on_specified_ball x d S p₁ p₂ hS hAb anchor P A B z r sub l v y A.seed hy inBall
  rw [matchB,seed l] at g
  change inner ℝ (P.J y (X l y)) (E v)=inner ℝ (E₀ (T l)) (E₀ v) at g
  change inner ℝ (P.J y (X l y)) (E v)=inner ℝ (E (T l)) (E v)
  rw [g,E₀.inner_map_map,E.inner_map_map]
#print axioms full_signed_frame_equality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
