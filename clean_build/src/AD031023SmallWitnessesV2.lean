import AD031023EventuallySmallV4
import AD031023SmallHomotopy
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
variable (P : SubdivisionPacket K hK) (U : ι → Set Y)
variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)

include P hU hcov

theorem common_chain_boundary (n : ℕ) (c : (chains K).X (n+1)) :
    ∃ N, ∀ m ≥ N,
      sdIter K hK (n+1) m c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom ∧
      sdIter K hK n m (((chains K).d (n+1) n).hom c) ∈
        LinearMap.range ((smallChainForget K U).f n).hom := by
  obtain ⟨A,hA⟩ := eventually_small_all K hK P U hU hcov (n+1) c
  obtain ⟨B,hB⟩ := eventually_small_all K hK P U hU hcov n (((chains K).d (n+1) n).hom c)
  exact ⟨max A B,fun m hm => ⟨hA m (le_trans (le_max_left A B) hm),
    hB m (le_trans (le_max_right A B) hm)⟩⟩

theorem small_cycle_witness (n : ℕ) (c : (chains K).X (n+1))
    (hc : ((chains K).d (n+1) n).hom c = 0) :
    ∃ N, sdIter K hK (n+1) N c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom ∧
      ((chains K).d (n+1) n).hom (sdIter K hK (n+1) N c) = 0 ∧
      c - sdIter K hK (n+1) N c =
        ((chains K).d (n+2) (n+1)).hom (prismIter K hK (n+1) N c) := by
  obtain ⟨N,hN⟩ := eventually_small_all K hK P U hU hcov (n+1) c
  exact ⟨N,hN N le_rfl,iterated_cycle_witness K hK P n N c hc⟩

theorem small_filling (n : ℕ) (c : (chains K).X (n+1))
    (hc : ((chains K).d (n+1) n).hom c = 0)
    (hs : c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom)
    (b : (chains K).X (n+2)) (hb : ((chains K).d (n+2) (n+1)).hom b = c) :
    ∃ a : (chains K).X (n+2), a ∈ LinearMap.range ((smallChainForget K U).f (n+2)).hom ∧
      ((chains K).d (n+2) (n+1)).hom a = c := by
  obtain ⟨N,hN⟩ := eventually_small_all K hK P U hU hcov (n+2) b
  refine ⟨sdIter K hK (n+2) N b + prismIter K hK (n+1) N c,
    Submodule.add_mem _ (hN N le_rfl) (prismIter_small K hK U (n+1) N hs),?_⟩
  rw [map_add,sdIter_boundary,hb,← (iterated_cycle_witness K hK P n N c hc).2]
  abel

theorem small_zero_cycle (c : (chains K).X 0) :
    ∃ N, sdIter K hK 0 N c ∈ LinearMap.range ((smallChainForget K U).f 0).hom ∧
      c - sdIter K hK 0 N c = ((chains K).d 1 0).hom (prismIter K hK 0 N c) := by
  obtain ⟨N,hN⟩ := eventually_small_all K hK P U hU hcov 0 c
  exact ⟨N,hN N le_rfl,(prismIter_zero_boundary K hK P N c).symm⟩

theorem small_zero_filling (c : (chains K).X 0)
    (hs : c ∈ LinearMap.range ((smallChainForget K U).f 0).hom)
    (b : (chains K).X 1) (hb : ((chains K).d 1 0).hom b = c) :
    ∃ a : (chains K).X 1, a ∈ LinearMap.range ((smallChainForget K U).f 1).hom ∧
      ((chains K).d 1 0).hom a = c := by
  obtain ⟨N,hN⟩ := eventually_small_all K hK P U hU hcov 1 b
  refine ⟨sdIter K hK 1 N b + prismIter K hK 0 N c,
    Submodule.add_mem _ (hN N le_rfl) (prismIter_small K hK U 0 N hs),?_⟩
  rw [map_add,sdIter_boundary,hb,prismIter_zero_boundary K hK P]
  abel
#print axioms common_chain_boundary
#print axioms small_cycle_witness
#print axioms small_filling
#print axioms small_zero_cycle
#print axioms small_zero_filling
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
