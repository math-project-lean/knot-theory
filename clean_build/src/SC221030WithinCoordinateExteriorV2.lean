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
/-- Original native exterior derivative commutes with a local coordinate
pullback into the CLOSED target chart range, even at target boundary points. -/
theorem actual_coordinate_within_D
 (k : ℕ) (omega : SC01.NativeSmooth (M:=M) I k) (p : M)
 (S : Set A) (hS : IsOpen S) (f : A → E) (hf : ContDiffOn ℝ ∞ f S)
 (hm : MapsTo f S (extChartAt I p).target) (z : A) (hz : z ∈ S) :
 extDerivWithin (fun y => (SC01.nativeCoordinate I k omega.val p (f y)).compContinuousLinearMap
   (fderiv ℝ f y)) S z =
 (SC01.nativeCoordinate I (k+1) (SC01.nativeD I k omega).val p (f z)).compContinuousLinearMap
   (fderiv ℝ f z) := by
 have hfd (y : A) (hy : y ∈ S) : fderivWithin ℝ f S y = fderiv ℝ f y :=
   fderivWithin_eq_fderiv (hS.uniqueDiffOn y hy)
     (((hf y hy).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp))
 have he : EqOn
   (fun y => (SC01.nativeCoordinate I k omega.val p (f y)).compContinuousLinearMap (fderiv ℝ f y))
   (fun y => (SC01.nativeCoordinate I k omega.val p (f y)).compContinuousLinearMap (fderivWithin ℝ f S y)) S := by
   intro y hy
   dsimp only
   rw [hfd y hy]
 rw [extDerivWithin_congr' he hz]
 change _ = (SC01.nativeCoordinate I (k+1) (SC01.nativeRawD I k omega.val) p (f z)).compContinuousLinearMap _
 rw [SC01.nativeCoordinate_nativeRawD I k omega p (f z) (hm hz)]
 have hc : z ∈ closure (interior S) := by rw [hS.interior_eq]; exact subset_closure hz
 have h := extDerivWithin_pullback
   ((omega.property p (f z) (hm hz)).differentiableWithinAt (by simp))
   (hf z hz) (by simp) hS.uniqueDiffOn hc hz hm
 simpa only [hfd z hz] using h
#print axioms actual_coordinate_within_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
