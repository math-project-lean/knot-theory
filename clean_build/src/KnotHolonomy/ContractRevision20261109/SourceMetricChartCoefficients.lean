import KnotHolonomy.ContractRevision20261109.SourceModelTangentSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Actual chart coefficients of a smooth quadratic metric on a manifold
with corners. The model is unchanged at the boundary: chart inverse
vectors are derivatives between the actual model manifolds. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceMetricChartCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open SourceModelTangentSection

def metricChartCoefficient
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (u v : E) (z : H) : ℝ :=
  g ((chartAt H p).symm z)
    (mfderiv I I (chartAt H p).symm z u)
    (mfderiv I I (chartAt H p).symm z v)

theorem chart_constant_tangent_smooth (p : M) (v : E) :
    ContMDiffOn I I.tangent ∞
      (fun z : H => (⟨(chartAt H p).symm z,
        mfderiv I I (chartAt H p).symm z v⟩ : TangentBundle I M)) (chartAt H p).target := by
  let p0 : TangentBundle I M := ⟨p,0⟩
  have hc := contMDiffOn_chart_symm (I := I.tangent) (x := p0) (n := ∞)
  have hpair := (contMDiff_tangentBundleModelSpaceHomeomorph (I := I) (n := ∞)).comp
    (model_constant_tangent_smooth I v)
  have hmap : MapsTo
      ((tangentBundleModelSpaceHomeomorph I) ∘ (fun z : H => (⟨z,v⟩ : TangentBundle I H)))
      (chartAt H p).target (chartAt (ModelProd H E) p0).target := by
    intro z hz
    change (z,v) ∈ (chartAt (ModelProd H E) p0).target
    exact (TangentBundle.mem_chart_target_iff (I := I) (z,v) p0).2 hz
  have hh := hc.comp hpair.contMDiffOn hmap
  apply hh.congr
  intro z hz
  exact tangentMap_chart_symm (I := I) (p := p0) (q := (⟨z,v⟩ : TangentBundle I H)) hz

theorem metricChartCoefficient_diagonal_smooth
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hQ : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => g z.proj z.2 z.2))
    (p : M) (v : E) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (metricChartCoefficient I g p v v) (chartAt H p).target := by
  exact hQ.comp_contMDiffOn (chart_constant_tangent_smooth I p v)

theorem metricChartCoefficient_polarization
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v, g z u v=g z v u) (p : M) (u v : E) (z : H) :
    metricChartCoefficient I g p u v z =
      (1/2 : ℝ) * (metricChartCoefficient I g p (u+v) (u+v) z -
        metricChartCoefficient I g p u u z - metricChartCoefficient I g p v v z) := by
  simp only [metricChartCoefficient,map_add,ContinuousLinearMap.add_apply]
  linarith only [hs ((chartAt H p).symm z)
    (mfderiv I I (chartAt H p).symm z u) (mfderiv I I (chartAt H p).symm z v)]

theorem metricChartCoefficient_smooth
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v, g z u v=g z v u)
    (hQ : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => g z.proj z.2 z.2))
    (p : M) (u v : E) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (metricChartCoefficient I g p u v) (chartAt H p).target := by
  intro z hz
  have hsub : ContDiff ℝ ∞ (fun a : ℝ×ℝ => a.1-a.2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  have h1 := hsub.contDiffAt.comp_contMDiffWithinAt
    ((metricChartCoefficient_diagonal_smooth I g hQ p (u+v) z hz).prodMk_space
      (metricChartCoefficient_diagonal_smooth I g hQ p u z hz))
  have h2 := hsub.contDiffAt.comp_contMDiffWithinAt
    (h1.prodMk_space (metricChartCoefficient_diagonal_smooth I g hQ p v z hz))
  have h3 := contDiff_mul.contDiffAt.comp_contMDiffWithinAt
    ((contMDiffWithinAt_const (c := (1/2 : ℝ))).prodMk_space h2)
  exact h3.congr (fun w hw => metricChartCoefficient_polarization I g hs p u v w)
    (metricChartCoefficient_polarization I g hs p u v z)

theorem chartInverseDerivative_left_inverse (p : M) (z : H)
    (hz : z∈(chartAt H p).target) :
    (mfderiv I I (chartAt H p) ((chartAt H p).symm z)).comp
      (mfderiv I I (chartAt H p).symm z)=ContinuousLinearMap.id ℝ E := by
  have he : ((chartAt H p) ∘ (chartAt H p).symm)=ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt H p).open_target.mem_nhds hz] with y hy
    exact (chartAt H p).right_inv hy
  have hd := he.mfderiv_eq (I := I) (I' := I)
  have hf := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hz)
  have hg := (contMDiffOn_chart (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_source.mem_nhds ((chartAt H p).map_target hz))
  rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),mfderiv_id] at hd
  exact hd

theorem chartInverseDerivative_injective (p : M) (z : H)
    (hz : z∈(chartAt H p).target) :
    Function.Injective (mfderiv I I (chartAt H p).symm z) := by
  intro u v huv
  have h := chartInverseDerivative_left_inverse I p z hz
  have hu := congrArg (fun L => L u) h
  have hv := congrArg (fun L => L v) h
  exact hu.symm.trans ((congrArg (mfderiv I I (chartAt H p) ((chartAt H p).symm z)) huv).trans hv)

theorem metricChartCoefficient_positive
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hp : ∀ z, ∀ u : TangentSpace I z, u≠0 → 0<g z u u)
    (p : M) (z : H) (hz : z∈(chartAt H p).target) (v : E) (hv : v≠0) :
    0<metricChartCoefficient I g p v v z := by
  apply hp
  intro he
  exact hv (chartInverseDerivative_injective I p z hz (he.trans (map_zero _).symm))

#print axioms metricChartCoefficient_smooth
#print axioms metricChartCoefficient_positive
end KnotHolonomy.ContractRevision20261109.SourceMetricChartCoefficients
