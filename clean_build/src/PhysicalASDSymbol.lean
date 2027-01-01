import PhysicalBlocks
import P046SymbolEuclidean

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace Knot036.Chart

private theorem inject_basis (j : Fin 4) (b : Fin 3) :
    injectCol j (EuclideanSpace.single b (1 : ℝ)) = EuclideanSpace.single (pack (j, b)) 1 := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  obtain ⟨⟨i, a⟩, rfl⟩ := pack.surjective k
  change stack (Pi.single j (EuclideanSpace.single b (1 : ℝ))) (pack (i, a)) =
    (EuclideanSpace.single (pack (j, b)) (1 : ℝ)) (pack (i, a))
  rw [stack_read, Pi.single_apply]
  have hIndex : pack (i, a) = pack (j, b) ↔ i = j ∧ a = b := by
    rw [pack.injective.eq_iff, Prod.mk.injEq]
  simp only [EuclideanSpace.single_apply (pack (j, b)) (1 : ℝ) (pack (i, a)), hIndex]
  by_cases hij : i = j <;> simp [hij, EuclideanSpace.single_apply]

theorem fibreMatrix_block (L : FlatOp) (i j : Fin 4) (a b : Fin 3) :
    fibreMatrix L (i, a) (j, b) = colourMatrix (block L i j) a b := by
  change L (EuclideanSpace.single (pack (j, b)) (1 : ℝ)) (pack (i, a)) =
    readCol i (L (injectCol j (EuclideanSpace.single b (1 : ℝ)))) a
  rw [inject_basis, readCol_read]

theorem fibreMatrix_spread (L : ColOp) : fibreMatrix (spread L) = (1 : Spin) ⊗ₖ colourMatrix L := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [fibreMatrix_block, Matrix.kronecker_apply]
  change readCol i (spread L (injectCol j (EuclideanSpace.single b (1 : ℝ)))) a =
    (1 : Spin) i j * L (EuclideanSpace.single b (1 : ℝ)) a
  rw [readCol_spread, readCol_inject, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

private theorem asdModule_single (ξ : Fin 4 → ℝ) (i j : Fin 4) (v : RGB) :
    P046.SymbolMatrix.asdModule ξ (Pi.single j v) i = P046.SymbolMatrix.asd ξ i j • v := by
  fin_cases i <;> fin_cases j <;>
    norm_num [P046.SymbolMatrix.asdModule, P046.SymbolMatrix.asd, Pi.single_apply, neg_smul]

theorem fibreMatrix_asd (ξ : Fin 4 → ℝ) :
    fibreMatrix (P046.SymbolMatrix.asdEuclidean ξ) = P046.SymbolMatrix.asd ξ ⊗ₖ (1 : Hue) := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [fibreMatrix_block, Matrix.kronecker_apply]
  let v := EuclideanSpace.single b (1 : ℝ)
  change readCol i (stack (P046.SymbolMatrix.asdModule ξ
    (stack.symm (stack (Pi.single j v))))) a = P046.SymbolMatrix.asd ξ i j * (1 : Hue) a b
  rw [ContinuousLinearEquiv.symm_apply_apply, readCol_stack, asdModule_single, PiLp.smul_apply,
    smul_eq_mul, Matrix.one_apply] <;> simp only [v, EuclideanSpace.single_apply]

theorem IsSpin.asd (ξ : Fin 4 → ℝ) : IsSpin (P046.SymbolMatrix.asdEuclidean ξ) :=
  ⟨P046.SymbolMatrix.asd ξ, fibreMatrix_asd ξ⟩

#print axioms fibreMatrix_block
#print axioms fibreMatrix_spread
#print axioms fibreMatrix_asd
#print axioms IsSpin.asd

end Knot036.Chart

end
