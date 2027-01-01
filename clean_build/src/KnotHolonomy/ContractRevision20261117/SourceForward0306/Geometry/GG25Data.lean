import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OneGlobalSectionWithActualCrossDivisorSmoothParallelRepresentatives
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25JointSmoothLieTrivializationAndInverseOnTheTrueFullPatch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalGlobalDeckAndNormalizationOnEveryRegularFibre
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalPinnedPunctureForcesTheWholeNormalizedColumn
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG25Canonical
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
local instance contractGG25RootGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance contractGG25RootGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance contractGG25RootGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance contractGG25RootGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
open GG21PhysicalCoefficient
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
/-- Actual outgoing filled boundary family. No model fibre at a coarse singular point. -/
structure GG25Data where
  punctured : GG24Data x d S hS hAb anchor
  frame : ∀ z : ActualOutgoingFilledSeam x d n, V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor z
  regular (z : ActualOutgoingFilledSeam x d n) (h : z.val.1.1∉range d.representative) (v : V S hS hAb anchor) :
    HEq (frame z v) (GG24Data.frame x d S hS hAb anchor punctured (actualGG24FromRegularSeam x d n S.completion ⟨z,h⟩) v)
  divisor (z : ActualOutgoingFilledSeam x d n) (br : z.val.2∈range (capBranchInclusion x d n))
    (u : RegisteredAt x d S hS hAb anchor z) (v : V S hS hAb anchor) :
    HEq (frame z v) (inTrueChart x d S hS hAb anchor z u (registeredFrameAtCenter x d S hS hAb anchor u.val v))
  normalized (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈actualStrictTail S p)
      (X : FullClockedPosting x d n (NeZero.pos n) S p a) : Nonempty (ChartFrameDatum x d S hS hAb anchor p a ha X)
  covered (z : ActualOutgoingFilledSeam x d n) (br : z.val.2∈range (capBranchInclusion x d n)) :
    ∃ T : TC, registeredCenter x d S hS hAb anchor T=z
  smoothParallel (T : TC) (v : V S hS hAb anchor) :
    ∃ F : Model 4 → AdjointModel,
      ContDiffOn ℝ ∞ F (fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)) ∧
      (∀ (q : axisBox T.a T.A.r) (w : Model 4), fderiv ℝ F (boxPost q) w+
        actualReferenceCoverCoefficients S hS T.p (boxPost q) w (F (boxPost q))=0) ∧
      (∀ (q : axisBox T.a T.A.r) (z : ActualOutgoingFilledSeam x d n), q.2.val=0 → T.X.F (boxIncl T.A.le q)=z →
        ∃ u : RegisteredAt x d S hS hAb anchor z,HEq (frame z v)
          (inTrueChart x d S hS hAb anchor z u (F (boxPost q)))) ∧
      (∀ (q : punctBox (a:=T.a) (R:=T.A.r)) (z : ActualOutgoingFilledSeam x d n),
        T.X.F (boxIncl T.A.le (incDiskBox q))=z →
        HEq (frame z v)
          (((S.atlas.charts T.p).fiberIsometry ⟨origPunctPos q,T.X.off_axis (punctResize (T.A.le.trans T.X.le) q)⟩).symm (F (origPunctPos q))))
  smoothInverse (T : TC) :
    let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
    ∃ (f : Model 4 × V S hS hAb anchor → AdjointModel) (g : Model 4 × AdjointModel → V S hS hAb anchor),
      ContDiffOn ℝ ∞ f (W ×ˢ univ) ∧ ContDiffOn ℝ ∞ g (W ×ˢ univ) ∧
      (∀ (q : axisBox T.a T.A.r) v,f (boxPost q,v)=fullRealPostingFrame x d S hS hAb anchor T.A q v) ∧
      ∀ (q : axisBox T.a T.A.r) l,g (boxPost q,l)=(fullRealPostingFrame x d S hS hAb anchor T.A q).symm l
  densityUnique (T : TC) (v : V S hS hAb anchor)
    (g : Model 4 → AdjointModel) :
    let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
    let F := fun y=>actualLocalColourField S hS T.p T.a.val y (T.A.seedIso v)
    ContinuousOn g W → EqOn g F (W ∩ {y | normalProjection y≠0}) → EqOn g F W
  initial (b : regularInterior x d n) (v : AdjointModel) :
    let e := actualGG24FromRegularSeam x d n S.completion b
    HEq (frame b.val (initialFrame S hS hAb anchor v))
      ((originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).symm
        (actualChosenCoverModelFrame x d S hAb e.val.1 (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
          (actualInitialToEndTransition x d S hS hAb anchor v))))
  regularClock (b : regularInterior x d n) (v : V S hS hAb anchor) :
    HEq (frame
        (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n) b.val) (rho S hS hAb anchor 1 v))
      (frame b.val v)
  fullChartIsometry (T : TC) (q : axisBox T.a T.A.r) (v w : V S hS hAb anchor) :
    inner ℝ (fullRealPostingFrame x d S hS hAb anchor T.A q v) (fullRealPostingFrame x d S hS hAb anchor T.A q w)=inner ℝ v w
  fullChartLie (T : TC) (q : axisBox T.a T.A.r) (v w : V S hS hAb anchor) :
    fullRealPostingFrame x d S hS hAb anchor T.A q (originalFibreBracket v w)=
      actualModelBracket (fullRealPostingFrame x d S hS hAb anchor T.A q v) (fullRealPostingFrame x d S hS hAb anchor T.A q w)
  allChartPowers (T : TC) (j : ℕ) (q : axisBox T.a T.A.r) (v : V S hS hAb anchor) :
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (j:ZMod n) (fullRealPostingFrame x d S hS hAb anchor T.A q v)=
      fullRealPostingFrame x d S hS hAb anchor T.A ((physicalFullPositive n (NeZero.pos n))^[j] q) (rho S hS hAb anchor (j:ZMod n) v)
  divisorClock (z : ActualOutgoingFilledSeam x d n) (br : z.val.2∈range (capBranchInclusion x d n))
    (u : RegisteredAt x d S hS hAb anchor z) (j : ℕ) (v : V S hS hAb anchor) :
    HEq (inTrueChart x d S hS hAb anchor z u (GG26.originalFiniteIsometry S.bundle (S.atlas.charts u.val.p) (j:ZMod n)
      (registeredFrameAtCenter x d S hS hAb anchor u.val v))) (frame z (rho S hS hAb anchor (j:ZMod n) v))
  glue (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (common : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val=uniformizingMap S.completion n (S.atlas.charts p₂).chart b.val) (out : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val∈actualEndOpen S.completion true) :
    ∃ P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a,
    ∃ r : ℝ, 0<r ∧ ∃ le : r≤A.r,∃ θ₀ : C(axisBox a r,axisBox b B.r),∃ k : ℕ,k<n ∧
      (∀ q, X.F (boxIncl (le.trans A.le) q)=Y.F (boxIncl B.le (θ₀ q))) ∧
      ∀ (q : axisBox a r) v,
        GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-k:ℕ):ZMod n)
          (P.J (boxPost q) (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le q) v))=
        fullRealPostingFrame x d S hS hAb anchor B (θ₀ q) v
include hPositive D20 in
def GG25Data.ofActual : GG25Data x d S hS hAb anchor where
  punctured := GG24Data.ofActual x d S hS hAb hPositive anchor D20
  frame := actualFullPhysicalFrame x d S hS hAb hPositive anchor D20
  regular := one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20
  divisor := one_actual_frame_original_chart_readback x d S hS hAb hPositive anchor D20
  normalized := actualChartFrameDatum x d S hS hAb hPositive anchor D20
  covered := original_divisor_covered_by_registered_frame x d S hS hAb hPositive anchor D20
  smoothParallel := one_global_section_has_actual_smooth_parallel_representatives x d S hS hAb hPositive anchor D20
  smoothInverse := original_full_joint_smooth_frame_and_inverse x d S hS hAb anchor
  densityUnique := original_unique_real_normalized_full_column x d S hS hAb anchor
  initial := global_full_frame_regular_initial x d S hS hAb hPositive anchor D20
  regularClock := global_full_frame_regular_clock x d S hS hAb hPositive anchor D20
  fullChartIsometry T q v w := (fullRealPostingFrame x d S hS hAb anchor T.A q).inner_map_map v w
  fullChartLie T q := fullRealPostingFrame_lie x d S hS hAb anchor T.A q
  allChartPowers T := true_GG26_every_power_in_one_specified_frame x d S hS hAb hPositive anchor D20 T.A
  divisorClock z br u j v := by
    have e := exact_original_finite_action_in_registered_fibre x d S hS hAb hPositive anchor D20 z u br j v
    have k := normalized_branch_frame_reads_every_original_chart x d S hS hAb hPositive anchor D20 z br u (rho S hS hAb anchor (j:ZMod n) v)
    exact (heq_of_eq (e.trans k.symm)).trans (one_actual_frame_original_chart_readback x d S hS hAb hPositive anchor D20 z br u _).symm
  glue := two_matched_original_frames_over_literal_same_points x d S hS hAb hPositive anchor D20
#print axioms GG25Data.ofActual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
