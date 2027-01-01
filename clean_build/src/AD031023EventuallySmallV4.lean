import AD031023SmallGeneratorsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015 SC20Actual
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem sdIter_add (n N : ℕ) (a b : (chains K).X n) :
    sdIter K hK n N (a+b) = sdIter K hK n N a + sdIter K hK n N b := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sdIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_add]

theorem sdIter_smul (n N : ℕ) (a : ℚ) (c : (chains K).X n) :
    sdIter K hK n N (a • c) = a • sdIter K hK n N c := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sdIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_smul]

/-- Each element has its own threshold; there is no global subdivision depth. -/
def eventualSmall (U : ι → Set Y) (n : ℕ) : Submodule ℚ ((chains K).X n) where
  carrier := {c | ∃ N, ∀ m ≥ N, sdIter K hK n m c ∈ LinearMap.range ((smallChainForget K U).f n).hom}
  zero_mem' := ⟨0,fun m _ => by rw [sdIter_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨max A B,fun m hm => ?_⟩
    rw [sdIter_add]
    exact Submodule.add_mem _ (hA m (le_trans (le_max_left A B) hm))
      (hB m (le_trans (le_max_right A B) hm))
  smul_mem' := by
    rintro a c ⟨N,hN⟩
    refine ⟨N,fun m hm => ?_⟩
    rw [sdIter_smul]
    exact Submodule.smul_mem _ a (hN m hm)

theorem eventually_small_all (P : SubdivisionPacket K hK) (U : ι → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (n : ℕ) (c : (chains K).X n) :
    ∃ N, ∀ m ≥ N, sdIter K hK n m c ∈ LinearMap.range ((smallChainForget K U).f n).hom := by
  let Q := eventualSmall K hK U n
  have hz : ModuleCat.ofHom Q.mkQ = 0 := by
    apply K.toSSet.chainComplex_hom_ext
    intro s
    ext r
    change Q.mkQ ((K.toSSet.ιChainComplex (R := rationalCoeff) s).hom r) = 0
    change (K.toSSet.ιChainComplex (R := rationalCoeff) s).hom r ∈ LinearMap.ker Q.mkQ
    rw [Submodule.ker_mkQ]
    obtain ⟨N,hN⟩ := generator_eventually_small K hK P U hU hcov n s
    exact ⟨N,fun m hm => hN m hm r⟩
  have hc := ConcreteCategory.congr_hom hz c
  change Q.mkQ c = 0 at hc
  have hm : c ∈ LinearMap.ker Q.mkQ := hc
  rw [Submodule.ker_mkQ] at hm
  exact hm
#print axioms eventually_small_all
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
