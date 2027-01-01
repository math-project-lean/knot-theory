import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC05
theorem tangentFirst_det {m : ℕ} (b : Module.Basis (Fin m) ℝ (Coord m)) :
    (b.prod b).det (Sum.elim (fun i=>(b i,b i)) (fun i=>(0,b i))) = 1 := by
  have H : (b.prod b).toMatrix (Sum.elim (fun i=>(b i,b i)) (fun i=>(0,b i))) =
      Matrix.fromBlocks 1 0 1 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [Module.Basis.toMatrix_apply,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,
        Matrix.fromBlocks,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [Module.Basis.det_apply,H,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
def normalDifference (m : ℕ) : Phase m →ₗ[ℝ] Coord m :=
  LinearMap.snd ℝ _ _ - LinearMap.fst ℝ _ _
theorem diagonalKer (m : ℕ) : (normalDifference m).ker =
    (LinearMap.id.prod (LinearMap.id : Coord m →ₗ[ℝ] Coord m)).range := by
  ext z
  change z.2-z.1=0 ↔ ∃ v, (v,v)=z
  constructor
  · intro h
    exact ⟨z.1,Prod.ext rfl (sub_eq_zero.mp h).symm⟩
  · rintro ⟨v,rfl⟩; simp
theorem normalDifference_expDerivative (m : ℕ) (z : Phase m) :
    normalDifference m (diagonalLinear m z) = z.2 := by
  change z.1+z.2-z.1=z.2
  abel
#print axioms tangentFirst_det
#print axioms diagonalKer
#print axioms normalDifference_expDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
