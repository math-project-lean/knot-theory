import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOverlapInverseJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas




def actualHalfspaceNormalCovector
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (z : EuclideanHalfSpace 4) : E4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 4)).comp
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z)

theorem actualHalfspaceNormalCovector_surjective
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (hS : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T.symm T.target)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source) :
    Function.Surjective (actualHalfspaceNormalCovector T z) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let L : E4 →ₗ[ℝ] E4 := (mfderiv I I T z).toLinearMap
  have hd : L.det ≠ 0 := by
    intro he
    have hc := actualHalfspaceOverlap_inverse_det T hT hS z hz
    change (mfderiv I I T.symm (T z)).toLinearMap.det * L.det = 1 at hc
    rw [he,mul_zero] at hc
    exact zero_ne_one hc
  have hs : Function.Surjective L := (LinearMap.equivOfDetNeZero L hd).surjective
  intro r
  obtain ⟨v,hv⟩ := hs (WithLp.toLp 2 (Pi.single (0 : Fin 4) r))
  refine ⟨v,?_⟩
  change (L v).ofLp 0 = r
  rw [hv]
  exact Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) r

theorem actualHalfspaceNormalCovector_nonneg
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source)
    (hz0 : z.val.ofLp 0 = 0) (ht0 : (T z).val.ofLp 0 = 0)
    (v : E4) (hv : 0 ≤ v.ofLp 0) : 0 ≤ actualHalfspaceNormalCovector T z v := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let R := modelWithCornersSelf ℝ ℝ
  let f : EuclideanHalfSpace 4 → ℝ := fun y => (I (T y)).ofLp 0
  have ht := ((hT z hz).contMDiffAt (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi : ContMDiff I (modelWithCornersSelf ℝ E4) ∞ I := I.contMDiff
  have hc := (EuclideanSpace.proj (0 : Fin 4)).hasMFDerivAt.comp z
    (((hi (T z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z ht.hasMFDerivAt)
  have he : mfderiv I R f z = actualHalfspaceNormalCovector T z := by
    apply ContinuousLinearMap.ext
    intro w
    have hh := congrArg (fun L => L w) hc.mfderiv
    have hhI := congrArg (fun L => (EuclideanSpace.proj (0 : Fin 4)) (L ((mfderiv I I T z) w)))
      (actualModelInclusion_tangent I (T z))
    exact hh.trans hhI
  have hmf : MDifferentiableAt I R f z := hc.mdifferentiableAt
  have hd := hmf.hasMFDerivAt.2
  have hder : HasFDerivWithinAt (fun a : E4 => f (I.symm a))
      (actualHalfspaceNormalCovector T z) (Set.range I) (I z) := by
    change HasFDerivWithinAt (fun a : E4 => f (I.symm a))
      (mfderiv I R f z) (Set.range I) (I z) at hd
    exact he ▸ hd
  have hr : Set.range I = {a : E4 | 0 ≤ a.ofLp 0} := by
    ext a
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
  rw [hr] at hder
  apply halfspace_differential_nonneg (fun a => f (I.symm a))
    (actualHalfspaceNormalCovector T z) (I z) hz0 _ _ hder v hv
  · change (I (T (I.symm (I z)))).ofLp 0 = 0
    rw [I.left_inv]
    exact ht0
  · intro a
    exact (T (I.symm a)).property

theorem actualHalfspaceNormalCovector_positive
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (hS : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T.symm T.target)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source)
    (hz0 : z.val.ofLp 0 = 0) (ht0 : (T z).val.ofLp 0 = 0) :
    0 < actualHalfspaceNormalCovector T z (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) :=
  halfspace_surjective_covector_positive _ (actualHalfspaceNormalCovector_surjective T hT hS z hz)
    (actualHalfspaceNormalCovector_nonneg T hT z hz hz0 ht0)

#print axioms actualHalfspaceNormalCovector_surjective
#print axioms actualHalfspaceNormalCovector_nonneg
#print axioms actualHalfspaceNormalCovector_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
