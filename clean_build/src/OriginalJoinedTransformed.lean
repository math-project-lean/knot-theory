import OriginalLegFamily
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
theorem transportedOriginalLegs (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (U P : Set M)
    (f : M→M) (k : (ℝ→M)→ℝ) {a b L} (order : orderedOriginalLegs I U a b L)
    (leg : ∀ c∈L, ambientPathLength I G P (f (c 0)) (f (c 1)) (k c)) :
    ambientPathLength I G P (f a) (f b) (L.map k).sum := by
  induction order with
  | single c _ _ => simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using leg c List.mem_cons_self
  | cons c _ _ _ ih => exact (leg c List.mem_cons_self).join (ih (fun d hd=>leg _ (List.mem_cons_of_mem _ hd)))
theorem originalListSumFin {A:Type*} (L:List A) (k:A→ℝ) :
    (L.map k).sum=∑ i : Fin L.length,k (L.get i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change _ = ∑ i : Fin (L.length+1),k ((a::L).get i)
    rw [Fin.sum_univ_succ]
    simpa only [List.map_cons,List.sum_cons,List.get_cons_zero,List.get_eq_getElem,Fin.val_succ,Fin.val_zero,List.getElem_cons_zero,List.getElem_cons_succ] using congrArg (k a + ·) ih
#print axioms transportedOriginalLegs
#print axioms originalListSumFin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
