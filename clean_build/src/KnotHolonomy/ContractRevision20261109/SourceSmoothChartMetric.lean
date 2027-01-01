import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Positive local chart metrics for a manifold with corners. The
extended chart is differentiated on its actual source, using the
within-range derivative of the inverse; no boundaryless cast occurs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceSmoothChartMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartRealInner : E →L[ℝ] E →L[ℝ] ℝ where
  toFun := innerSL ℝ
  map_add' := fun u v => (innerSL ℝ).map_add u v
  map_smul' := by
    intro c u
    ext v
    exact real_inner_smul_left u v c
  cont := (innerSL ℝ).continuous

def smoothChartDerivative (p z : M) : TangentSpace I z →L[ℝ] E :=
  mfderiv I 𝓘(ℝ,E) (extChartAt I p) z

def smoothChartTensor (p z : M) : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
  let D := smoothChartDerivative I p z
  (D.precomp ℝ).comp (chartRealInner.comp D)

theorem smoothChartTensor_apply (p z : M) (u v : TangentSpace I z) :
    smoothChartTensor I p z u v =
      ⟪smoothChartDerivative I p z u,smoothChartDerivative I p z v⟫_ℝ := rfl

theorem smoothChartTensor_symmetric (p z : M) (u v : TangentSpace I z) :
    smoothChartTensor I p z u v = smoothChartTensor I p z v u := by
  exact real_inner_comm _ _

theorem smoothChartTensor_nonneg (p z : M) (u : TangentSpace I z) :
    0 ≤ smoothChartTensor I p z u u := by
  rw [smoothChartTensor_apply,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem smoothChartDerivative_injective (p z : M) (hz : z ∈ (chartAt H p).source) :
    Function.Injective (mfderiv I 𝓘(ℝ,E) (extChartAt I p) z) := by
  have he := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
    (x := p) (y := z) (by simpa only [extChartAt_source] using hz)
  intro u v huv
  have hu := congrArg (fun L => L u) he
  have hv := congrArg (fun L => L v) he
  change mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) (extChartAt I p z)
    (mfderiv I 𝓘(ℝ,E) (extChartAt I p) z u) = u at hu
  change mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) (extChartAt I p z)
    (mfderiv I 𝓘(ℝ,E) (extChartAt I p) z v) = v at hv
  exact hu.symm.trans ((congrArg _ huv).trans hv)

theorem smoothChartTensor_positive (p z : M) (hz : z ∈ (chartAt H p).source)
    (u : TangentSpace I z) (hu : u ≠ 0) : 0 < smoothChartTensor I p z u u := by
  have hD : smoothChartDerivative I p z u ≠ 0 := by
    intro he
    exact hu (smoothChartDerivative_injective I p z hz (he.trans (map_zero _).symm))
  rw [smoothChartTensor_apply,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hD)

theorem smoothChartTensor_quadratic_smooth (p : M) :
    ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => smoothChartTensor I p z.proj z.2 z.2)
      {z | z.proj ∈ (chartAt H p).source} := by
  have hf : ContMDiffOn I 𝓘(ℝ,E) ∞ (extChartAt I p) (chartAt H p).source :=
    contMDiffOn_extChartAt
  have hv : ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
      (fun z : TangentBundle 𝓘(ℝ,E) E => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ,E)
  have hQ := (contDiff_inner (𝕜 := ℝ) (E := E)).comp_contMDiff
    (hv.prodMk_space hv)
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt H p).open_source.uniqueMDiffOn
  apply (hQ.comp_contMDiffOn ht).congr
  intro z hz
  change smoothChartTensor I p z.proj z.2 z.2 =
    @inner ℝ E _ (tangentMapWithin I 𝓘(ℝ,E) (extChartAt I p) (chartAt H p).source z).2
      (tangentMapWithin I 𝓘(ℝ,E) (extChartAt I p) (chartAt H p).source z).2
  rw [tangentMapWithin_eq_tangentMap
    ((chartAt H p).open_source.uniqueMDiffOn z.proj hz)
    (mdifferentiableAt_extChartAt hz)]
  rfl

#print axioms smoothChartDerivative_injective
#print axioms smoothChartTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceSmoothChartMetric
