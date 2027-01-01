import SC221030ActualChartTransitionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
variable {A E H M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
 (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
/-- The target transition is differentiated WITHIN its genuine overlap.
The physical image is not assumed to be in the manifold interior. -/
theorem actual_open_source_chart_independence
 (k : ℕ) (a : SC01.PointForms (M:=M) I k) (p q : M)
 (S : Set A) (hS : IsOpen S) (t : A → M) (f g : A → E)
 (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
 (hp : ∀ y ∈ S, t y ∈ (extChartAt I p).source)
 (hq : ∀ y ∈ S, t y ∈ (extChartAt I q).source)
 (hfp : ∀ y ∈ S, f y = extChartAt I p (t y))
 (hgq : ∀ y ∈ S, g y = extChartAt I q (t y))
 (z : A) (hz : z ∈ S) :
 (SC01.nativeCoordinate I k a p (f z)).compContinuousLinearMap (fderiv ℝ f z) =
 (SC01.nativeCoordinate I k a q (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
 let C := SC01.coordMap I I id p q
 let T := SC01.mapDomain I I id p q
 have hm : MapsTo f S T := by
   intro y hy
   change f y ∈ (extChartAt I p).target ∧ id ((extChartAt I p).symm (f y)) ∈ (extChartAt I q).source
   rw [hfp y hy]
   exact ⟨(extChartAt I p).map_source (hp y hy), by simpa only [id_eq, (extChartAt I p).left_inv (hp y hy)] using hq y hy⟩
 have he : ∀ y ∈ S, C (f y) = g y := by
   intro y hy
   change extChartAt I q (id ((extChartAt I p).symm (f y))) = g y
   rw [hfp y hy, (extChartAt I p).left_inv (hp y hy), hgq y hy]
   rfl
 have hc : ContDiffOn ℝ ∞ C T := SC01.coordMap_contDiffOn I I contMDiff_id p q
 have hdf := ((hf z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
 have hdg := ((hg z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
 have hcD := ((hc (f z) (hm hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt
 have hcomp := hcD.comp z hdf.hasFDerivAt.hasFDerivWithinAt hm
 have hgg := hcomp.congr (fun y hy => (he y hy).symm) (he z hz).symm
 have hd := hgg.fderivWithin (hS.uniqueDiffOn z hz)
 rw [fderivWithin_eq_fderiv (hS.uniqueDiffOn z hz) hdg] at hd
 rw [original_chart_transition I k a p q (hm hz)]
 change ((SC01.nativeCoordinate I k a q (C (f z))).compContinuousLinearMap
   (fderivWithin ℝ C T (f z))).compContinuousLinearMap (fderiv ℝ f z) = _
 rw [he z hz]
 rw [hd]
 rfl
#print axioms actual_open_source_chart_independence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
