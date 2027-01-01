import AD031023SmallSpeciesV3
import AD031023IteratedCycles
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) (U : ι → Set Y)

theorem smallForget_inclusion (n : ℕ) :
    (smallChainForget K U).f n ≫ (inclusion K).f n = (inclusion (smallSpecies K U)).f n := by
  apply (smallSpecies K U).toSSet.chainComplex_hom_ext
  intro s
  simp only [smallChainForget,AD02Reentry1015.inclusion,← Category.assoc,SSet.ι_chainComplexMap_f]
  rfl

theorem small_prism_comm (n : ℕ) :
    prismX (smallSpecies K U) (smallSpecies_affine_closed K U hK) n ≫ (smallChainForget K U).f (n+1) =
      (smallChainForget K U).f n ≫ prismX K hK n := by
  apply (cancel_mono ((inclusion K).f (n+1))).1
  rw [Category.assoc,smallForget_inclusion,prism_inclusion,
    Category.assoc,prism_inclusion,← Category.assoc,smallForget_inclusion]

theorem small_sd_comm (n : ℕ) :
    subdivisionX (smallSpecies K U) (smallSpecies_affine_closed K U hK) n ≫ (smallChainForget K U).f n =
      (smallChainForget K U).f n ≫ subdivisionX K hK n := by
  apply (cancel_mono ((inclusion K).f n)).1
  rw [Category.assoc,smallForget_inclusion,subdivision_inclusion,
    Category.assoc,subdivision_inclusion,← Category.assoc,smallForget_inclusion]

theorem sd_small (n : ℕ) {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((smallChainForget K U).f n).hom) :
    (subdivisionX K hK n).hom c ∈ LinearMap.range ((smallChainForget K U).f n).hom := by
  obtain ⟨a,rfl⟩ := hc
  exact ⟨_,ConcreteCategory.congr_hom (small_sd_comm K hK U n) a⟩

theorem prism_small (n : ℕ) {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((smallChainForget K U).f n).hom) :
    (prismX K hK n).hom c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom := by
  obtain ⟨a,rfl⟩ := hc
  exact ⟨_,ConcreteCategory.congr_hom (small_prism_comm K hK U n) a⟩

theorem sdIter_small (n N : ℕ) {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((smallChainForget K U).f n).hom) :
    sdIter K hK n N c ∈ LinearMap.range ((smallChainForget K U).f n).hom := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    change ((subdivisionX K hK n).hom : _ → _)^[N+1] c ∈ _
    rw [Function.iterate_succ_apply']
    exact sd_small K hK U n ih

theorem prismIter_small (n N : ℕ) {c : (chains K).X n}
    (hc : c ∈ LinearMap.range ((smallChainForget K U).f n).hom) :
    prismIter K hK n N c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom := by
  apply Submodule.sum_mem
  intro i _
  exact prism_small K hK U n (sdIter_small K hK U n i hc)
#print axioms small_prism_comm
#print axioms prismIter_small
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
