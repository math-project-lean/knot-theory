import KnotHolonomy.ContractRevision20261020.NativeCartanTensoriality
import KnotHolonomy.ContractRevision20261020.NativeChartLieBracket

/-! The antisymmetrization of the ORIGINAL native first jet equals the
genuine Cartan covariant exterior expression of that SAME one-form and
connection. The LC correction and Lie bracket are verified on the original
native extensions before tensoriality transfers to actual smooth test fields. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Literal expansion of the ORIGINAL rank-one first jet, retaining its
original point values and LC correction. -/
theorem jetAt_one_oneForm (a : Tensor (n := n) (V := V) 1)
    (q : M) (v w : TangentSpace (𝓡 n) q) :
    jetAt F g A a 1 q ![v,w] =
      A (fun x => oneFormLinear a x (FiberBundle.extend (Model n) w x)) q v -
        oneFormLinear a q
          (leviCivitaFormula g (FiberBundle.extend (Model n) w)
            (FiberBundle.extend (Model n) v) q) := by
  simp only [jetAt, iteratedCovariantJet, tensorRank, covariantStep,
    Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Matrix.cons_fin_one,
    Function.update_eq_const_of_subsingleton, Function.const_apply,
    FiberBundle.extend_apply_self, oneFormLinear_apply] <;> rfl

/-- The literal antisymmetrized jet equals the literal Cartan expression on
the same native extensions, after the exact two correction cancellations. -/
theorem jetAt_one_antisymm_eq_cartan_native_extensions
    (a : Tensor (n := n) (V := V) 1) (q : M)
    (v w : TangentSpace (𝓡 n) q) :
    jetAt F g A a 1 q ![v,w] - jetAt F g A a 1 q ![w,v] =
      cartanDerivativeAction F A a (FiberBundle.extend (Model n) v)
        (FiberBundle.extend (Model n) w) q := by
  rw [jetAt_one_oneForm F g A a q v w, jetAt_one_oneForm F g A a q w v,
    leviCivitaFormula_native_extensions_swap g q w v]
  simp only [cartanDerivativeAction, FiberBundle.extend_apply_self,
    mlieBracket_native_extensions_zero, map_zero, sub_zero]
  abel

/-- Genuine exterior derivative identity for the SAME original tensor and
native first jet, on arbitrary actual differentiable test fields. -/
theorem jetAt_one_antisymm_eq_cartan_of_smoothTensor
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X Y : VectorField (n := n) (M := M)) (q : M)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    jetAt F g A a 1 q ![X q,Y q] - jetAt F g A a 1 q ![Y q,X q] =
      cartanDerivativeAction F A a X Y q := by
  rw [jetAt_one_antisymm_eq_cartan_native_extensions F g A a q (X q) (Y q)]
  exact (cartanDerivativeAction_eq_native_extensions F A a ha X Y q hX hY).symm

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
