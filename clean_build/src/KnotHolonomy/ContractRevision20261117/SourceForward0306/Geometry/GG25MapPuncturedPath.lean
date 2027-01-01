import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeLengthAvoidance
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
theorem extendC1OnCompactInterval (γ : ℝ → Model 4)
    (hγ : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) :
    ∃ η : ℝ → Model 4, ContDiff ℝ 1 η ∧ ∀ t∈Icc (0:ℝ) 1,η =ᶠ[𝓝 t] γ := by
  let O := {t | ContDiffAt ℝ 1 γ t}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr (fun t ht=>(show ContDiffAt ℝ 1 γ t from ht).eventually (by simp))
  obtain ⟨V,vo,iv,cl⟩ := normal_exists_closure_subset isClosed_Icc hO hγ
  obtain ⟨W,wo,iw,wv⟩ := normal_exists_closure_subset isClosed_Icc vo iv
  obtain ⟨φ,hφ,_,sp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1) vo isClosed_closure wv
  refine ⟨φ • γ,contDiff_iff_contDiffAt.mpr (fun t=>?_ ),?_⟩
  · by_cases ht : t∈closure V
    · exact hφ.contDiffAt.smul (cl ht)
    · have ev := notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport φ by simpa [tsupport,sp] using ht)
      apply (contDiffAt_const (c:=(0:Model 4))).congr_of_eventuallyEq
      filter_upwards [ev] with y hy; simp [Pi.smul_apply,hy]
  · intro t ht
    filter_upwards [wo.mem_nhds (iw ht)] with y hy
    change φ y • γ y = γ y
    rw [(one y).mp (subset_closure hy),one_smul]

theorem mapPuncturedPath {a : axisPlane} {r : ℝ} (hS : S.GeometryConditions)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    (γ : ℝ→Model 4) (hc : ContDiff ℝ 1 γ)
    (hγ : ∀ t∈Icc (0:ℝ) 1, boxFits a r (γ t) ∧ normalProjection (γ t) ≠ 0) :
    ∃ η : ℝ→Model 4, ContDiff ℝ 1 η ∧ (∀ t∈Icc (0:ℝ) 1,η t=boxTotal f (γ t)) ∧
        nativePathLength x d S p₂ η = nativePathLength x d S p₁ γ := by
  let g := boxTotal f
  have smooth t (h : t∈Icc (0:ℝ) 1) := actualBoxLift_punctured_smooth x d S p₁ p₂ hS.metric.1 f post (γ t) (hγ t h).1 (hγ t h).2
  obtain ⟨η,cη,eq⟩ := extendC1OnCompactInterval (g ∘ γ) (fun t ht=>
    ((smooth t ht).of_le (by simp)).comp t hc.contDiffAt)
  refine ⟨η,cη,fun t ht=>(eq t ht).eq_of_nhds,?_⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  have hder := (((smooth t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hc.differentiable (by simp) t).hasDerivAt)).deriv
  change Real.sqrt (m(p₂) (η t) (deriv η t) (deriv η t)) = _
  rw [(eq t ht).eq_of_nhds,(eq t ht).deriv_eq,hder]
  exact congrArg Real.sqrt (original_box_metric_isometry x d S p₁ p₂ hS f post (γ t)
    (hγ t ht).1 (hγ t ht).2 (deriv γ t) (deriv γ t))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.mapPuncturedPath
