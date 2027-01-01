import SC25SupportSupExcision

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05T1059
open P009Applications P009Relative

variable {Y : Type} [TopologicalSpace Y]

def twoCover (U O : Set Y) (i : Fin 2) : Set Y := if i = 0 then U else O

theorem twoCover_open (U O : Set Y) (hU : IsOpen U) (hO : IsOpen O) :
    ∀ i, IsOpen (twoCover U O i) := by
  intro i
  unfold twoCover
  split <;> assumption

theorem twoCover_covers (U O : Set Y) (h : U ∪ O = univ) :
    ⋃ i, twoCover U O i = univ := by
  apply Set.eq_univ_of_forall
  intro y
  have hy : y ∈ U ∪ O := by rw [h]; trivial
  rcases hy with hy | hy
  · exact mem_iUnion.mpr ⟨0,by simpa [twoCover] using hy⟩
  · exact mem_iUnion.mpr ⟨1,by simpa [twoCover] using hy⟩

theorem smallSpecies_twoCover (K : (Singular (Y:=Y)).Subcomplex) (U O : Set Y) :
    smallSpecies K (twoCover U O) = supported K U ⊔ supported K O := by
  ext q s
  constructor
  · rintro ⟨hs,i,hi⟩
    fin_cases i
    · exact Or.inl ⟨hs,fun z => by simpa [twoCover] using hi ⟨z,rfl⟩⟩
    · exact Or.inr ⟨hs,fun z => by simpa [twoCover] using hi ⟨z,rfl⟩⟩
  · intro hs
    rcases hs with hs | hs
    · refine ⟨hs.1,0,?_⟩
      rintro _ ⟨z,rfl⟩
      simpa [twoCover] using hs.2 z
    · refine ⟨hs.1,1,?_⟩
      rintro _ ⟨z,rfl⟩
      simpa [twoCover] using hs.2 z

theorem smallChainForget_quasiIso (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) {m : ℕ} (U : Fin m → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (smallChainForget K U) := by
  let P := subdivisionPacket K hK
  have h := species_full_quasiIso K hK P (smallApproximationPacket K hK P) U hU hcov
  exact (quasiIso_iff_comp_left (actualTotalToSmall K U) (smallChainForget K U)).mp h

theorem twoSupport_quasiIso (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (U O : Set Y) (hU : IsOpen U) (hO : IsOpen O)
    (hcov : U ∪ O = univ) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (show supported K U ⊔ supported K O ≤ K from sup_le inf_le_left inf_le_left))
        rationalCoeff) := by
  apply P022SelectedOrdered.quasiIso_homOfLE_congr _
    (show smallSpecies K (twoCover U O) ≤ K from inf_le_left)
  · exact (smallSpecies_twoCover K U O).symm
  · rfl
  · exact smallChainForget_quasiIso K hK (twoCover U O)
      (twoCover_open U O hU hO) (twoCover_covers U O hcov)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
