import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25UniqueGlobalBranchFrameInEveryPosting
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
local instance actualBranchIsotropyGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualBranchIsotropyGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualBranchIsotropyGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualBranchIsotropyGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
variable (z : ActualOutgoingFilledSeam x d n)
theorem actual_physical_clock_fixes_chart_center (a : axisPlane) {r : ℝ} (hr : 0<r) (j : ℕ) :
    (physicalFullPositive n (NeZero.pos n))^[j] (boxCenter a hr)=boxCenter a hr := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',ih]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (GC01.actualNativeRotationLinear _).map_zero
include hPositive D20 in
theorem exact_original_finite_action_in_registered_fibre (u : RegisteredAt x d S hS hAb anchor z)
    (br : z.val.2∈range (capBranchInclusion x d n)) (j : ℕ) (v : V S hS hAb anchor) :
    inTrueChart x d S hS hAb anchor z u
      (GG26.originalFiniteIsometry S.bundle (S.atlas.charts u.val.p) (j:ZMod n) (registeredFrameAtCenter x d S hS hAb anchor u.val v))=
      genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z br (rho S hS hAb anchor (j:ZMod n) v) := by
  have e := true_GG26_every_power_in_one_specified_frame x d S hS hAb hPositive anchor D20 u.val.A j (boxCenter u.val.a u.val.A.hr) v
  rw [actual_physical_clock_fixes_chart_center] at e
  exact (congrArg (inTrueChart x d S hS hAb anchor z u) e).trans
    (normalized_branch_frame_reads_every_original_chart x d S hS hAb hPositive anchor D20 z br u _)
#print axioms exact_original_finite_action_in_registered_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
