import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalMetricChartTransition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ChartSmoothTensorPullback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MatrixFromTensor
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
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
theorem native_matrix_smooth (G : FibreTensor (M := M) I) (hg : ChartSmoothTensorOn I G univ)
    (e : OpenPartialHomeomorph M V) (he : ContMDiffOn Iv I ∞ e.symm e.target)
    (z : V) (hz : z ∈ e.target) (i j : Fin m) :
    ContDiffAt ℝ ∞ (fun x => nativeChartMatrix I G e x i j) z := by
  let Q := tangentTensorPullback Iv I e.symm G
  have sm := tangentTensorPullback_chartSmooth Iv I e.target e.open_target e.symm he G hg
  have mem : z ∈ (chartAt V z).source ∩ e.target := ⟨mem_chart_source _ _,hz⟩
  have H := contMDiffAt_iff_contDiffAt.mp ((sm z).contMDiffAt (((chartAt V z).open_source.inter e.open_target).mem_nhds mem))
  have d := (H.clm_apply (contDiffAt_const (c := axisVector i))).clm_apply (contDiffAt_const (c := axisVector j))
  apply d.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => by
    simp only [chartTensorRepr,TangentBundle.symmL_model_space]; rfl
theorem native_matrix_positive (G : FibreTensor (M := M) I)
    (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (e : OpenPartialHomeomorph M V) (he : ContMDiffOn Iv I ∞ e.symm e.target)
    (he' : ContMDiffOn I Iv ∞ e e.source) (z : V) (hz : z ∈ e.target) :
    (nativeChartMatrix I G e z).PosDef := by
  let L : V →L[ℝ] E := mfderiv Iv I e.symm z
  let Q : V →L[ℝ] V →L[ℝ] ℝ := (L.precomp ℝ).comp ((G (e.symm z)).comp L)
  change (tensorMatrix Q).PosDef
  apply tensorMatrix_posDef Q (fun u v => sym _ _ _)
  intro v hv
  apply pos
  intro zero
  have comp := mfderiv_comp z ((he'.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp))
    ((he.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  have eq : (e ∘ (e.symm : V → M)) =ᶠ[𝓝 z] id := e.symm.eventually_left_inverse hz
  rw [eq.mfderiv_eq,mfderiv_id] at comp
  have h := congrArg (fun P => P v) comp
  change v = (mfderiv I Iv e (e.symm z)) (L v) at h
  change L v = 0 at zero
  let P : E →L[ℝ] V := mfderiv I Iv e (e.symm z)
  exact hv (h.trans ((congrArg P zero).trans P.map_zero))
#print axioms native_matrix_smooth
#print axioms native_matrix_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
