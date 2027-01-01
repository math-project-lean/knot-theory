import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSpherePhysical
import KnotHolonomy.ContractRevision20261020.NativeProductEndInverse

/-! The chart-independent map into the SAME original S is an immersion
through the entire punctured half collar, including its time-zero boundary.
Its injective differential is supplied from the actual cover projection,
actual ball inclusion, and original end map, not an added hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereImmersion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndInverse
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open SourceActualBallSmoothInclusion SourceCapPuncturedSpherePhysical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capPuncturedSphereProjection_derivative_injective (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
      (fun y : capPuncturedSphereOpen x d n => (capBranchedProjection x d n y.val).val) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hP : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (capBranchedProjection x d n) y.val := by
    obtain ⟨e,he⟩ := y.property.1
    rw [←he]
    exact capBranchedProjection_smoothAt_cover x d n hn e
  have hPi : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) y.val) := by
    obtain ⟨e,he⟩ := y.property.1
    rw [←he]
    exact (capBranchedProjection_derivative_bijective_cover x d n hn e).1
  have hI := (contMDiff_subtype_val (I := 𝓡∂ 4) (U := capPuncturedSphereOpen x d n) (n := ∞) y).mdifferentiableAt (by simp)
  have hIi := (Manifold.IsSmoothEmbedding.of_opens (I := 𝓡∂ 4) (n := ∞)
    (capPuncturedSphereOpen x d n)).isImmersion.mfderiv_injective (by simp) y
  have hBi := actualBallSubtype_isImmersionOfComplement.mfderiv_injective
    (by simp) (capBranchedProjection x d n y.val)
  change Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
    ((Subtype.val : ClosedBall4 → E4) ∘ (capBranchedProjection x d n ∘
      (Subtype.val : capPuncturedSphereOpen x d n → CapFilledCarrier x d n))) y)
  rw [mfderiv_comp y (actualBallSubtype_contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((hP.mdifferentiableAt (by simp)).comp y hI),
    mfderiv_comp y (hP.mdifferentiableAt (by simp)) hI]
  exact hBi.comp (hPi.comp hIi)

def capProductSphereReturn (q : KnotHolonomy.Family.KnotComplement.Complement d.representative × Completion.PositiveTime) : E4 :=
  capSphereTimeMap x d (q.1.val,q.2.val-2)

theorem capProductSphereReturn_smooth :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,E4) ∞ (capProductSphereReturn x d) :=
  (capSphereTimeMap_contMDiff x d).comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk
      ((contMDiff_subtype_val.comp contMDiff_snd).sub contMDiff_const))

theorem capProductSphereReturn_coordinates :
    capProductSphereReturn x d ∘ capPuncturedSphereProduct x d n =
      fun y : capPuncturedSphereOpen x d n => (capBranchedProjection x d n y.val).val := by
  funext y
  change capSphereTimeMap x d ((capPuncturedSphereCoordinates x d n y).1,
    2+(capPuncturedSphereCoordinates x d n y).2-2) = _
  rw [show 2+(capPuncturedSphereCoordinates x d n y).2-2 =
    (capPuncturedSphereCoordinates x d n y).2 by ring]
  exact capPuncturedSphereCoordinates_projection x d n y

theorem capPuncturedSphereProduct_derivative_injective (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereProduct x d n) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have h : Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4)
      (capProductSphereReturn x d ∘ capPuncturedSphereProduct x d n) y) := by
    rw [capProductSphereReturn_coordinates]
    exact capPuncturedSphereProjection_derivative_injective x d n hn y
  rw [mfderiv_comp y
    ((capProductSphereReturn_smooth x d _).mdifferentiableAt (by simp))
    ((capPuncturedSphereProduct_smooth x d n hn y).mdifferentiableAt (by simp))] at h
  exact Injective.of_comp h

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capPuncturedSpherePhysical_derivative_injective (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  change Injective (mfderiv (𝓡∂ 4) (𝓡 4)
    (nativeProductEndPoint S.completion true ∘ capPuncturedSphereProduct x d n) y)
  rw [mfderiv_comp y
    ((nativeProductEndPoint_contMDiff S.completion true _).mdifferentiableAt (by simp))
    ((capPuncturedSphereProduct_smooth x d n hn y).mdifferentiableAt (by simp))]
  exact (nativeProductEndPoint_mfderiv_isInvertible S.completion true _).injective.comp
    (capPuncturedSphereProduct_derivative_injective x d n hn y)

#print axioms capPuncturedSphereProjection_derivative_injective
#print axioms capPuncturedSpherePhysical_derivative_injective
end KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereImmersion
