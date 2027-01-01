import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02GlobalChosenTangentPhase
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
theorem initial_tangent_value (e : OrdinaryChart (M:=Y) I m) (a : ℝ → Coord m) (v : Coord m)
    (ha : HasDerivAt a v 0) (ht : a 0 ∈ e.chart.target) :
    mfderivWithin 𝓘(ℝ,ℝ) I (fun t => e.chart.symm (a t)) (Icc 0 1) 0 1 =
      mfderiv 𝓘(ℝ,Coord m) I e.chart.symm (a 0) v := by
  let Iv := 𝓘(ℝ,Coord m)
  have d := (e.inverse.contMDiffAt (e.chart.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have da : MDifferentiableAt 𝓘(ℝ,ℝ) Iv a 0 := ha.differentiableAt.mdifferentiableAt
  have ub : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) (Icc (0:ℝ) 1) 0 := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc zero_lt_one _ (by constructor <;> norm_num)
  change mfderivWithin 𝓘(ℝ,ℝ) I ((e.chart.symm : Coord m → Y) ∘ a) (Icc 0 1) 0 1 = _
  rw [mfderivWithin_eq_mfderiv ub (d.comp _ da),mfderiv_comp _ d da,mfderiv_eq_fderiv,ha.hasFDerivAt.fderiv]
  simp
  change (1:ℝ) • _ = _
  rw [one_smul]; rfl
#print axioms initial_tangent_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
