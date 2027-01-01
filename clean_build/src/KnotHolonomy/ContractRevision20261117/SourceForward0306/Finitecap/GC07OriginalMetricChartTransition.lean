import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07CompactStarRadius
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07CollarInverseFrame
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
private theorem frame_algebra (A : V →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (D : V →L[ℝ] V) (i j : Fin m) :
    B (A (D (axisVector i))) (A (D (axisVector j))) =
      ∑ k, (∑ l, D (axisVector i) l * B (A (axisVector l)) (A (axisVector k))) * D (axisVector j) k := by
  conv_lhs => arg 1; arg 2; rw [←axis_decomp (D (axisVector i))]
  conv_lhs => arg 2; arg 2; rw [←axis_decomp (D (axisVector j))]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring
def nativeChartMatrix (G : FibreTensor (M := M) I) (e : OpenPartialHomeomorph M V) (z : V) : Mat m :=
  let L := mfderiv Iv I e.symm z
  fun i j => G (e.symm z) (L (axisVector i)) (L (axisVector j))
theorem original_chart_metric_transition (G : FibreTensor (M := M) I) (e f : OpenPartialHomeomorph M V)
    (he : ContMDiffOn Iv I ∞ e.symm e.target) (hf : ContMDiffOn I Iv ∞ f f.source)
    (hf' : ContMDiffOn Iv I ∞ f.symm f.target) (z : V) (hz : z ∈ (e.symm.trans f).source) :
    let T := e.symm.trans f
    nativeChartMatrix I G e z = (jac T z).transpose * nativeChartMatrix I G f (T z) * jac T z := by
  intro T
  have eq (y) (hy : y ∈ T.source) : f.symm (T y) = e.symm y := f.left_inv hy.2
  have germ : (⇑f.symm ∘ T) =ᶠ[𝓝 z] ⇑e.symm := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact eq y hy
  have hT : ContMDiffOn Iv Iv ∞ T T.source := hf.comp (he.mono inter_subset_left) inter_subset_right
  have h := mfderiv_comp z ((hf'.contMDiffAt (f.open_target.mem_nhds (f.map_source hz.2))).mdifferentiableAt (by simp))
    ((hT.contMDiffAt (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
  let L : V →L[ℝ] E := mfderiv Iv I e.symm z
  let N : V →L[ℝ] E := mfderiv Iv I f.symm (T z)
  have hc : (mfderiv Iv I (⇑f.symm ∘ T) z : V →L[ℝ] E) = L := germ.mfderiv_eq
  rw [h,mfderiv_eq_fderiv] at hc
  have hL : L = N.comp (fderiv ℝ T z) := hc.symm
  let A := mfderiv Iv I f.symm (T z)
  let B : E →L[ℝ] E →L[ℝ] ℝ := G (f.symm (T z))
  ext i j
  let B₀ : E →L[ℝ] E →L[ℝ] ℝ := G (e.symm z)
  have b0 : B₀ = B := by dsimp only [B₀,B]; rw [eq z hz]
  change B₀ (L _) (L _) = _
  rw [b0,hL]
  change B (A (fderiv ℝ T z (axisVector i))) (A (fderiv ℝ T z (axisVector j))) = _
  exact frame_algebra N B (fderiv ℝ T z) i j
#print axioms original_chart_metric_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
