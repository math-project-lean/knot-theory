import AD031023SmallWitnessesV2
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

theorem smallForget_injective (n : ℕ) : Function.Injective ((smallChainForget K U).f n).hom := by
  have hl : (smallChainForget K U).f n ≫ (inclusion K).f n ≫
      degreeRetraction (smallSpecies K U) n = 𝟙 _ := by
    rw [← Category.assoc,smallForget_inclusion,inclusion_retraction]
  have hi : Function.LeftInverse
      (fun c => (degreeRetraction (smallSpecies K U) n).hom (((inclusion K).f n).hom c))
      ((smallChainForget K U).f n).hom := fun c => ConcreteCategory.congr_hom hl c
  exact hi.injective

include P hU hcov

theorem literal_small_cycle (n : ℕ) (c : (chains K).X (n+1))
    (hc : ((chains K).d (n+1) n).hom c = 0) :
    ∃ (N : ℕ) (a : (chains (smallSpecies K U)).X (n+1)),
      ((smallChainForget K U).f (n+1)).hom a = sdIter K hK (n+1) N c ∧
      ((chains (smallSpecies K U)).d (n+1) n).hom a = 0 ∧
      c - ((smallChainForget K U).f (n+1)).hom a =
        ((chains K).d (n+2) (n+1)).hom (prismIter K hK (n+1) N c) := by
  obtain ⟨N,⟨a,ha⟩,hz,hb⟩ := small_cycle_witness K hK P U hU hcov n c hc
  refine ⟨N,a,ha,?_,by simpa only [ha] using hb⟩
  apply smallForget_injective K U n
  rw [map_zero]
  calc
    _ = ((chains K).d (n+1) n).hom (((smallChainForget K U).f (n+1)).hom a) :=
      (ConcreteCategory.congr_hom ((smallChainForget K U).comm (n+1) n) a).symm
    _ = 0 := by rw [ha,hz]

theorem literal_small_filling (n : ℕ) (a : (chains (smallSpecies K U)).X (n+1))
    (ha : ((chains (smallSpecies K U)).d (n+1) n).hom a = 0)
    (b : (chains K).X (n+2))
    (hb : ((chains K).d (n+2) (n+1)).hom b = ((smallChainForget K U).f (n+1)).hom a) :
    ∃ b' : (chains (smallSpecies K U)).X (n+2),
      ((chains (smallSpecies K U)).d (n+2) (n+1)).hom b' = a := by
  have hc : ((chains K).d (n+1) n).hom (((smallChainForget K U).f (n+1)).hom a) = 0 := by
    have h := ConcreteCategory.congr_hom ((smallChainForget K U).comm (n+1) n) a
    change ((chains K).d (n+1) n).hom (((smallChainForget K U).f (n+1)).hom a) =
      ((smallChainForget K U).f n).hom (((chains (smallSpecies K U)).d (n+1) n).hom a) at h
    rw [h,ha,map_zero]
  obtain ⟨v,⟨b',hb'⟩,hv⟩ := small_filling K hK P U hU hcov n _ hc ⟨a,rfl⟩ b hb
  refine ⟨b',?_⟩
  apply smallForget_injective K U (n+1)
  calc
    _ = ((chains K).d (n+2) (n+1)).hom (((smallChainForget K U).f (n+2)).hom b') :=
      (ConcreteCategory.congr_hom ((smallChainForget K U).comm (n+2) (n+1)) b').symm
    _ = _ := by rw [hb',hv]
theorem literal_small_zero_cycle (c : (chains K).X 0) :
    ∃ (N : ℕ) (a : (chains (smallSpecies K U)).X 0),
      ((smallChainForget K U).f 0).hom a = sdIter K hK 0 N c ∧
      c - ((smallChainForget K U).f 0).hom a =
        ((chains K).d 1 0).hom (prismIter K hK 0 N c) := by
  obtain ⟨N,⟨a,ha⟩,hb⟩ := small_zero_cycle K hK P U hU hcov c
  exact ⟨N,a,ha,by simpa only [ha] using hb⟩

theorem literal_small_zero_filling (a : (chains (smallSpecies K U)).X 0)
    (b : (chains K).X 1)
    (hb : ((chains K).d 1 0).hom b = ((smallChainForget K U).f 0).hom a) :
    ∃ b' : (chains (smallSpecies K U)).X 1, ((chains (smallSpecies K U)).d 1 0).hom b' = a := by
  obtain ⟨v,⟨b',hb'⟩,hv⟩ := small_zero_filling K hK P U hU hcov _ ⟨a,rfl⟩ b hb
  refine ⟨b',?_⟩
  apply smallForget_injective K U 0
  calc
    _ = ((chains K).d 1 0).hom (((smallChainForget K U).f 1).hom b') :=
      (ConcreteCategory.congr_hom ((smallChainForget K U).comm 1 0) b').symm
    _ = _ := by rw [hb',hv]
#print axioms literal_small_zero_cycle
#print axioms literal_small_zero_filling
#print axioms smallForget_injective
#print axioms literal_small_cycle
#print axioms literal_small_filling
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
