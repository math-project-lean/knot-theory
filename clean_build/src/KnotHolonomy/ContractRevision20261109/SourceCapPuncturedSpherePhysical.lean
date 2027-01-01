import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedProjection
import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric

/-! One chart-independent physical map on the SAME filled cap's entire
punctured sphere collar, including its boundary. It is determined by the
literal cap projection and the generated sphere collar, with original
outgoing time 2+tau. No local root is chosen in this definition. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSpherePhysical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4 ballDefiner)
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open SourceActualCapPairCollar SourceActualBallSmoothInclusion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def capPuncturedSphereOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (capCoverInclusion x d n) ∩
    {z | (capBranchedProjection x d n z).val ∈ (capSphereCollar x d).target},
    (capCoverInclusion_isOpenEmbedding x d n).isOpen_range.inter
      ((capSphereCollar x d).open_target.preimage
        (continuous_subtype_val.comp (capBranchedProjection_continuous x d n)))⟩

def capPuncturedSphereCoordinates (y : capPuncturedSphereOpen x d n) : S3 × ℝ :=
  (capSphereCollar x d).symm (capBranchedProjection x d n y.val).val

theorem capPuncturedSphereCoordinates_source (y : capPuncturedSphereOpen x d n) :
    capPuncturedSphereCoordinates x d n y ∈ (capSphereCollar x d).source :=
  (capSphereCollar x d).map_target y.property.2

theorem capPuncturedSphereCoordinates_projection (y : capPuncturedSphereOpen x d n) :
    capSphereCollar x d (capPuncturedSphereCoordinates x d n y) =
      (capBranchedProjection x d n y.val).val :=
  (capSphereCollar x d).right_inv y.property.2

theorem capPuncturedSphereCoordinates_time_nonneg (y : capPuncturedSphereOpen x d n) :
    0 ≤ (capPuncturedSphereCoordinates x d n y).2 := by
  apply (capSphereCollar_ball_readback x d _
    (capPuncturedSphereCoordinates_source x d n y)).mp
  rw [capPuncturedSphereCoordinates_projection]
  exact (capBranchedProjection x d n y.val).property

theorem capPuncturedSphereCoordinates_time (y : capPuncturedSphereOpen x d n) :
    (capPuncturedSphereCoordinates x d n y).2 = ballDefiner (capBranchedProjection x d n y.val).val :=
  capSphereCollar_inverse_time x d _ y.property.2

theorem capPuncturedSphereCoordinates_off_knot (y : capPuncturedSphereOpen x d n) :
    (capPuncturedSphereCoordinates x d n y).1 ∉ range d.representative := by
  intro hk
  have hp := (capSphereCollar_pair_readback x d _
    (capPuncturedSphereCoordinates_source x d n y)).mpr
      ⟨hk,capPuncturedSphereCoordinates_time_nonneg x d n y⟩
  rw [capPuncturedSphereCoordinates_projection] at hp
  obtain ⟨e,he⟩ := y.property.1
  rw [←he] at hp
  exact (capCyclicCoverProjection x d n e).property hp

variable (hn : 0 < n)

theorem capPuncturedSphereProjection_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞
      (fun y : capPuncturedSphereOpen x d n => (capBranchedProjection x d n y.val).val) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hp := (capBranchedProjection_smoothOn_puncture x d n hn).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := capPuncturedSphereOpen x d n))
      (fun y => y.property.1)
  exact actualBallSubtype_contMDiff.comp hp

theorem capPuncturedSphereCoordinates_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) SphereTimeModel ∞ (capPuncturedSphereCoordinates x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (capSphereCollar x d).contMDiffOn_invFun.comp_contMDiff
    (capPuncturedSphereProjection_smooth x d n hn) (fun y => y.property.2)

def capPuncturedSphereProduct (y : capPuncturedSphereOpen x d n) :
    KnotHolonomy.Family.KnotComplement.Complement d.representative × Completion.PositiveTime :=
  (⟨(capPuncturedSphereCoordinates x d n y).1,capPuncturedSphereCoordinates_off_knot x d n y⟩,
    ⟨2+(capPuncturedSphereCoordinates x d n y).2,by
      change 0 < 2+(capPuncturedSphereCoordinates x d n y).2
      linarith [capPuncturedSphereCoordinates_time_nonneg x d n y]⟩)

theorem capPuncturedSphereProduct_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) Completion.ambientEndModel ∞ (capPuncturedSphereProduct x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hs : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ (fun y => (capPuncturedSphereProduct x d n y).1) := by
    apply (ContMDiff.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen d.representative) _).mp
    exact (capPuncturedSphereCoordinates_smooth x d n hn).fst
  have ht : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (fun y => (capPuncturedSphereProduct x d n y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
    exact contMDiff_const.add (capPuncturedSphereCoordinates_smooth x d n hn).snd
  exact hs.prodMk ht

theorem capPuncturedSphereProduct_time (y : capPuncturedSphereOpen x d n) :
    (capPuncturedSphereProduct x d n y).2.val =
      2+ballDefiner (capBranchedProjection x d n y.val).val := by
  change 2+(capPuncturedSphereCoordinates x d n y).2 = _
  rw [capPuncturedSphereCoordinates_time]

theorem capPuncturedSphereProduct_time_ge_two (y : capPuncturedSphereOpen x d n) :
    2 ≤ (capPuncturedSphereProduct x d n y).2.val := by
  change 2 ≤ 2+(capPuncturedSphereCoordinates x d n y).2
  linarith [capPuncturedSphereCoordinates_time_nonneg x d n y]

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

def capPuncturedSpherePhysical (y : capPuncturedSphereOpen x d n) : ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion true (capPuncturedSphereProduct x d n y)

theorem capPuncturedSpherePhysical_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (capPuncturedSpherePhysical x d n S) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (nativeProductEndPoint_contMDiff S.completion true).comp
    (capPuncturedSphereProduct_smooth x d n hn)

theorem capPuncturedSpherePhysical_derivative (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) y,
    mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S) y u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true)
        (capPuncturedSphereProduct x d n y)
        (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereProduct x d n) y u) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u
  exact congrArg (fun L => L u) (mfderiv_comp y
    ((nativeProductEndPoint_contMDiff S.completion true _).mdifferentiableAt (by simp))
    ((capPuncturedSphereProduct_smooth x d n hn y).mdifferentiableAt (by simp)))

#print axioms capPuncturedSphereCoordinates_off_knot
#print axioms capPuncturedSpherePhysical_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSpherePhysical
