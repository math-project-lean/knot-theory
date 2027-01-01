import SC221030OriginalGateV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Actual standard simplex represented in IF03 affine m-coordinates. -/
def affineSimplexPoint (m : ℕ) (x : IF01.Coordinates m)
 (hx : x ∈ IF01.coordinateSimplex m) : StdSimplex ℝ (Fin (m+1)) where
 weights := Finsupp.equivFunOnFinite.symm (IF03.toBarycentric m x)
 nonneg := by
  intro i
  exact ((IF03.toBarycentric_mem_iff m x).mpr hx).1 i
 total := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact ((IF03.toBarycentric_mem_iff m x).mpr hx).2
@[simp] theorem affineSimplexPoint_weights (m : ℕ) (x : IF01.Coordinates m)
 (hx : x ∈ IF01.coordinateSimplex m) :
 (fun i => (affineSimplexPoint m x hx).weights i) = IF03.toBarycentric m x := rfl

theorem affineBarycentric_smooth (m : ℕ) : ContDiff ℝ ∞ (IF03.toBarycentric m) := by
 apply contDiff_pi.mpr
 intro i
 cases i using Fin.cases with
 | zero =>
   simp only [IF03.toBarycentric, Fin.cons_zero]
   fun_prop
 | succ j =>
   simp only [IF03.toBarycentric, Fin.cons_succ]
   fun_prop

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
/-- Extract from the SAME actual SC20 local-only simplex, not a globally
smooth map assumption. The extension lives in the correct affine m-model. -/
theorem actual_local_affine_extension
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (hs : letI := capFilledChartedSpace x d n hn;
   SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
 (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m) :
 letI := capFilledChartedSpace x d n hn;
 ∃ p : SC01.Filled x d n, ∃ V : Set (IF01.Coordinates m), IsOpen V ∧ z ∈ V ∧
 ∃ f : IF01.Coordinates m → E4,
 (∀ y ∈ V, ContDiffAt ℝ ∞ f y) ∧
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
  (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy) ∈ (extChartAt (𝓡∂4) p).source) ∧
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
  f y = extChartAt (𝓡∂4) p
   ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy))) := by
 let := capFilledChartedSpace x d n hn
 obtain ⟨p,U,hU,hzU,hsrc,F,hF,hFs⟩ := hs (affineSimplexPoint m z hz)
 refine ⟨p,IF03.toBarycentric m ⁻¹' U,hU.preimage (affineBarycentric_smooth m).continuous,
   hzU,F ∘ IF03.toBarycentric m,?_,?_,?_⟩
 · intro y hy
   have hh := (hF (IF03.toBarycentric m y) hy).comp y
     (affineBarycentric_smooth m).contMDiff.contMDiffAt
   exact contMDiffAt_iff_contDiffAt.mp hh
 · intro y hy hV
   exact hsrc (affineSimplexPoint m y hy) hV
 · intro y hy hV
   exact hFs (affineSimplexPoint m y hy) hV
#print axioms affineSimplexPoint
#print axioms actual_local_affine_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
