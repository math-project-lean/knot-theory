import SC221030ActualLocalOnlyShrunkStokes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Only the compact-integral limit in the externally preserved CP874
one-sigma Stokes paper. This is not cochain/relative/deck admission. -/
theorem actual_simplex_compact_integral_limit (m : ℕ)
 (F : ℝ → IF01.Coordinates m → ℂ)
 (hF : ContinuousOn (fun p : ℝ × IF01.Coordinates m => F p.1 p.2)
   (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m))
 (e : ℕ → ℝ) (he : ∀ j, e j ∈ Icc (0:ℝ) 1) (he0 : Tendsto e atTop (nhds 0)) :
 Tendsto (fun j => ∫ y in IF01.coordinateSimplex m, F (e j) y) atTop
   (nhds (∫ y in IF01.coordinateSimplex m, F 0 y)) := by
 have hcompact : IsCompact (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m) :=
   isCompact_Icc.prod (IF01.coordinateSimplex_isCompact m)
 obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hF
 have hslice (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousOn (F t) (IF01.coordinateSimplex m) :=
   hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
 have hbound : IntegrableOn (fun _ : IF01.Coordinates m => C) (IF01.coordinateSimplex m) volume :=
   continuousOn_const.integrableOn_compact (IF01.coordinateSimplex_isCompact m)
 apply tendsto_integral_of_dominated_convergence (fun _ => C)
 · intro j
   exact ((hslice (e j) (he j)).integrableOn_compact (IF01.coordinateSimplex_isCompact m)).aestronglyMeasurable
 · exact hbound
 · intro j
   filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact m).isClosed.measurableSet] with y hy
   exact hC (e j,y) ⟨he j,hy⟩
 · filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact m).isClosed.measurableSet] with y hy
   have hp : Tendsto (fun j => (e j,y)) atTop
     (nhdsWithin (0,y) (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m)) :=
     tendsto_nhdsWithin_iff.mpr ⟨by simpa only [nhds_prod_eq] using (he0.prodMk (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (nhds y))),Eventually.of_forall (fun j => ⟨he j,hy⟩)⟩
   exact Filter.Tendsto.comp (hF (0,y) ⟨by norm_num,hy⟩) hp
#print axioms actual_simplex_compact_integral_limit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
