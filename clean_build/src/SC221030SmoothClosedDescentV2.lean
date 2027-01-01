import SC221030ClosedContinuousGluing
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Compatible actual local pullback coefficients descend without a single
chart covering the simplex. Outside K the resulting function is only a default. -/
theorem smooth_closed_descent {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
 (m : ℕ) (U : (IF01.coordinateSimplex m) → Set (IF01.Coordinates m))
 (hU : ∀ i, IsOpen (U i)) (hi : ∀ i, i.val ∈ U i)
 (A : (IF01.coordinateSimplex m) → IF01.Coordinates m → B)
 (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (IF01.coordinateSimplex m ∩ U i))
 (hcompat : ∀ i j y, y ∈ IF01.coordinateSimplex m → y ∈ U i → y ∈ U j → A i y = A j y) :
 ∃ alpha : IF01.Coordinates m → B,
   ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m) ∧
   ∀ i y, y ∈ IF01.coordinateSimplex m → y ∈ U i → alpha y = A i y := by
 classical
 let alpha : IF01.Coordinates m → B := fun y =>
   if h : y ∈ IF01.coordinateSimplex m then A ⟨y,h⟩ y else 0
 have he : ∀ i y, y ∈ IF01.coordinateSimplex m → y ∈ U i → alpha y = A i y := by
   intro i y hy hui
   simp only [alpha, dite_eq_left hy]
   exact hcompat ⟨y,hy⟩ i y hy (hi ⟨y,hy⟩) hui
 refine ⟨alpha, ?_, he⟩
 intro z hz
 let i : IF01.coordinateSimplex m := ⟨z,hz⟩
 have hs := hA i z ⟨hz, hi i⟩
 have hEq : EqOn alpha (A i) (IF01.coordinateSimplex m ∩ U i) :=
   fun y hy => he i y hy.1 hy.2
 have ht : ContDiffWithinAt ℝ ∞ alpha (IF01.coordinateSimplex m ∩ U i) z :=
   hs.congr hEq (he i z hz (hi i))
 apply ht.mono_of_mem_nhdsWithin
 exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds (hi i)))
#print axioms smooth_closed_descent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
