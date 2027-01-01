import AD031023LiteralSmall
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
structure SmallApproximationPacket (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) (P : SubdivisionPacket K hK) : Prop where
  original_homotopy : P.homotopy = subdivisionHomotopy K hK
  eventually_small : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (n : ℕ) (c : (chains K).X n),
    ∃ N, ∀ m ≥ N, sdIter K hK n m c ∈ LinearMap.range ((smallChainForget K U).f n).hom
  common_boundary : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (n : ℕ) (c : (chains K).X (n+1)),
    ∃ N, ∀ m ≥ N,
      sdIter K hK (n+1) m c ∈ LinearMap.range ((smallChainForget K U).f (n+1)).hom ∧
      sdIter K hK n m (((chains K).d (n+1) n).hom c) ∈
        LinearMap.range ((smallChainForget K U).f n).hom
  cycle : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (n : ℕ) (c : (chains K).X (n+1))
    (_hc : ((chains K).d (n+1) n).hom c = 0),
    ∃ (N : ℕ) (a : (chains (smallSpecies K U)).X (n+1)),
      ((smallChainForget K U).f (n+1)).hom a = sdIter K hK (n+1) N c ∧
      ((chains (smallSpecies K U)).d (n+1) n).hom a = 0 ∧
      c - ((smallChainForget K U).f (n+1)).hom a =
        ((chains K).d (n+2) (n+1)).hom (prismIter K hK (n+1) N c)
  filling : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (n : ℕ) (a : (chains (smallSpecies K U)).X (n+1))
    (_ha : ((chains (smallSpecies K U)).d (n+1) n).hom a = 0)
    (b : (chains K).X (n+2))
    (_hb : ((chains K).d (n+2) (n+1)).hom b = ((smallChainForget K U).f (n+1)).hom a),
    ∃ b' : (chains (smallSpecies K U)).X (n+2),
      ((chains (smallSpecies K U)).d (n+2) (n+1)).hom b' = a
  zero_cycle : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (c : (chains K).X 0),
    ∃ (N : ℕ) (a : (chains (smallSpecies K U)).X 0),
      ((smallChainForget K U).f 0).hom a = sdIter K hK 0 N c ∧
      c - ((smallChainForget K U).f 0).hom a =
        ((chains K).d 1 0).hom (prismIter K hK 0 N c)
  zero_filling : ∀ {ι : Type} (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∀ (a : (chains (smallSpecies K U)).X 0)
    (b : (chains K).X 1)
    (_hb : ((chains K).d 1 0).hom b = ((smallChainForget K U).f 0).hom a),
    ∃ b' : (chains (smallSpecies K U)).X 1, ((chains (smallSpecies K U)).d 1 0).hom b' = a

variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
theorem smallApproximationPacket (P : SubdivisionPacket K hK) : SmallApproximationPacket K hK P where
  original_homotopy := P.homotopy_exact
  eventually_small := fun U hU hcov => eventually_small_all K hK P U hU hcov
  common_boundary := fun U hU hcov => common_chain_boundary K hK P U hU hcov
  cycle := fun U hU hcov => literal_small_cycle K hK P U hU hcov
  filling := fun U hU hcov => literal_small_filling K hK P U hU hcov
  zero_cycle := fun U hU hcov => literal_small_zero_cycle K hK P U hU hcov
  zero_filling := fun U hU hcov => literal_small_zero_filling K hK P U hU hcov
#print axioms smallApproximationPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
