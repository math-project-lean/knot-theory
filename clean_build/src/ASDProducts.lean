import BlockJet
import SkewSum
import ReflectedDensity

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

theorem mixed_reflection (F : Fin 6 → Hue) :
    mixedCurvature asdFin (fun j => -(asdFin j)ᵀ) F =
      reflectAction (targetSymbolCurvature (firstBlock F) (lastBlock F)) := by
  have hF : diracPairCurvature (firstBlock F) (lastBlock F) = F := by
    funext p
    fin_cases p <;> rfl
  rw [mixed_target, targetSymbolCurvature, hF, reflectAction_kron_sum]

theorem source_symbolProduct : symbolProduct (fun j => -(asdFin j)ᵀ) asdFin := by
  intro i j
  simp only [neg_mul, ← neg_add, asd_source_clifford]
  by_cases hij : i = j <;> simp [hij]

theorem target_symbolProduct : symbolProduct asdFin (fun j => -(asdFin j)ᵀ) := by
  intro i j
  simp only [mul_neg, ← neg_add, asd_target_clifford]
  by_cases hij : i = j <;> simp [hij]

theorem freeze_symbols (A : FirstMatrix) (R : Frame4) (y : Plane)
    (h : ∀ (j : Fin 4) (v : Fibre),
      changeA A R y j 0 v = P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) v) :
    atSymbol (changeA (oppA A) R y) (fun j => -(asdFin j)ᵀ) ∧
      atSymbol (changeA A R y) asdFin := by
  have hTarget : atSymbol (changeA A R y) asdFin := by
    intro j
    have hOp : changeA A R y j 0 = P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) :=
      ContinuousLinearMap.ext (h j)
    rw [hOp]
    exact fibreMatrix_asd (Pi.single j (1 : ℝ))
  refine ⟨?_, hTarget⟩
  intro j
  rw [change_oppA, oppA, fibreMatrix_neg, fibreMatrix_adjoint, hTarget j]
  apply Matrix.ext
  rintro ⟨s, i⟩ ⟨t, k⟩
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply,
    neg_mul]
  by_cases hik : i = k
  · subst k
    rfl
  · simp only [hik, Ne.symm hik, if_false]

#print axioms mixed_reflection
#print axioms source_symbolProduct
#print axioms target_symbolProduct
#print axioms freeze_symbols

end Knot036.Chart
end
