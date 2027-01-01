import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OneGlobalSectionWithActualCrossDivisorSmoothParallelRepresentatives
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
local instance actualJointInverseGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualJointInverseGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualJointInverseGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualJointInverseGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
open scoped InnerProductSpace BigOperators
theorem original_full_joint_smooth_frame_and_inverse (T : TC) :
    let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
    ∃ (f : Model 4 × V S hS hAb anchor → AdjointModel) (g : Model 4 × AdjointModel → V S hS hAb anchor),
      ContDiffOn ℝ ∞ f (W ×ˢ univ) ∧ ContDiffOn ℝ ∞ g (W ×ˢ univ) ∧
      (∀ (q : axisBox T.a T.A.r) v,f (boxPost q,v)=fullRealPostingFrame x d S hS hAb anchor T.A q v) ∧
      ∀ (q : axisBox T.a T.A.r) l,g (boxPost q,l)=(fullRealPostingFrame x d S hS hAb anchor T.A q).symm l := by
  classical
  let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
  let b := stdOrthonormalBasis ℝ (V S hS hAb anchor)
  let E := fun j y=>actualLocalColourField S hS T.p T.a.val y (T.A.seedIso (b j))
  let f := fun p : Model 4 × V S hS hAb anchor=>∑ j,inner ℝ (b j) p.2 • E j p.1
  let g := fun p : Model 4 × AdjointModel=>∑ j,inner ℝ (E j p.1) p.2 • b j
  have e (j) : ContDiffOn ℝ ∞ (E j) W := fullRealPostingFrame_smooth x d S hS hAb anchor T.A (b j)
  have seV (j) : ContDiffOn ℝ ∞ (fun p : Model 4 × V S hS hAb anchor=>E j p.1) (W ×ˢ univ) :=
    (e j).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  have seM (j) : ContDiffOn ℝ ∞ (fun p : Model 4 × AdjointModel=>E j p.1) (W ×ˢ univ) :=
    (e j).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  have sf : ContDiffOn ℝ ∞ f (W ×ˢ univ) := by
    apply ContDiffOn.sum; intro j _
    exact (contDiffOn_const.inner ℝ contDiff_snd.contDiffOn).smul (seV j)
  have sg : ContDiffOn ℝ ∞ g (W ×ˢ univ) := by
    apply ContDiffOn.sum; intro j _
    exact ((seM j).inner ℝ contDiff_snd.contDiffOn).smul contDiffOn_const
  refine ⟨f,g,sf,sg,?_,?_⟩
  · intro q v
    let J := fullRealPostingFrame x d S hS hAb anchor T.A q
    change ∑ j,inner ℝ (b j) v • J (b j)=J v
    simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using congrArg (fun w=>J w) (b.sum_repr v)
  · intro q l
    let J := fullRealPostingFrame x d S hS hAb anchor T.A q
    change ∑ j,inner ℝ (J (b j)) l • b j=J.symm l
    have pair (j) : inner ℝ (J (b j)) l=inner ℝ (b j) (J.symm l) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using J.inner_map_map (b j) (J.symm l)
    simpa only [pair,OrthonormalBasis.repr_apply_apply] using b.sum_repr (J.symm l)
#print axioms original_full_joint_smooth_frame_and_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
