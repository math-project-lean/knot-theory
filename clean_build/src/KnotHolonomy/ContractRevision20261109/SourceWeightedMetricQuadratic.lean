import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A smooth scalar weight supported in the actual open domain makes a
local metric's quadratic evaluation globally smooth. The local tensor
outside that domain is not assumed smooth. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceWeightedMetricQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem weighted_metric_quadratic_smooth (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => A z.proj z.2 z.2) {z | z.proj ∈ U})
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => ρ z.proj * A z.proj z.2 z.2) := by
  have hπ : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    contMDiff_proj _
  intro z
  by_cases hz : z.proj ∈ U
  · have hV : {w : TangentBundle I M | w.proj ∈ U} ∈ 𝓝 z :=
      (U.isOpen.preimage hπ.continuous).mem_nhds hz
    exact contDiff_mul.comp_contMDiffAt
      (((hρ.comp hπ) z).prodMk_space ((hA z hz).contMDiffAt hV))
  · have hzero : ρ =ᶠ[𝓝 z.proj] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hρU h))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(hπ.continuous.tendsto z).eventually hzero] with w hw
    change ρ w.proj = 0 at hw
    simp only [hw,zero_mul,Pi.zero_apply]

#print axioms weighted_metric_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceWeightedMetricQuadratic
