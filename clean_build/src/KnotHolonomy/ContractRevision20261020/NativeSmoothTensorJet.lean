import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetRegularity

/-! One recursively determined family of actual smooth native tensors.
Each successor is the literal native covariant tensor of the same previous
tensor. Agreement with the original iteratedCovariantJet is proved on one
genuine common open set before transporting the differentiated contraction
through the original connection. The SAME family then supplies every native
weak derivative and the exact original jetAt values at every order. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

/-- Recursion retains a single actual tensor at every order, together with
its derived original SmoothTensor proof. No jet values are supplied as data. -/
def nativeSmoothTensorJet {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) :
    (j : ℕ) → {T : Tensor (n := n) (V := V) (tensorRank p j) // SmoothTensor F T}
  | 0 => ⟨a, ha⟩
  | j + 1 =>
      let previous := nativeSmoothTensorJet a ha j
      ⟨nativeCovariantTensor F g A previous.val previous.property,
        nativeCovariantTensor_smooth F b g A hA previous.val previous.property⟩

theorem nativeSmoothTensorJet_zero {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) :
    (nativeSmoothTensorJet F b g A hA a ha 0).val = a := rfl

theorem nativeSmoothTensorJet_succ {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (j : ℕ) :
    (nativeSmoothTensorJet F b g A hA a ha (j + 1)).val =
      nativeCovariantTensor F g A (nativeSmoothTensorJet F b g A hA a ha j).val
        (nativeSmoothTensorJet F b g A hA a ha j).property := rfl

/-- At every step the exact original weak derivative holds for the two
adjacent members of the SAME recursively determined tensor family. -/
theorem nativeSmoothTensorJet_weakDerivative {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) :
    WeakCovariantDerivative F g A b
      (nativeSmoothTensorJet F b g A hA a ha j).val
      (nativeSmoothTensorJet F b g A hA a ha (j + 1)).val :=
  nativeCovariantTensor_weakDerivative F b g A hA
    (nativeSmoothTensorJet F b g A hA a ha j).val
    (nativeSmoothTensorJet F b g A hA a ha j).property

/-- All-order agreement on a genuine common open set. The induction is
applied to the same tail and each actual LC-corrected family on that set. -/
theorem nativeSmoothTensorJet_on_fields_of_open {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) :
    ∀ (U : Set M) (hU : IsOpen U)
      (X : Fin (tensorRank p j) → VectorField (n := n) (M := M)),
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) →
      ∀ q ∈ U,
        (nativeSmoothTensorJet F b g A hA a ha j).val q (fun i => X i q) =
          iteratedCovariantJet F g A a j X q := by
  induction j with
  | zero =>
      intro U hU X hX q hq
      rfl
  | succ j ih =>
      intro U hU X hX q hq
      dsimp only [tensorRank] at X hX
      let T := nativeSmoothTensorJet F b g A hA a ha j
      let tail : Fin (tensorRank p j) → VectorField (n := n) (M := M) :=
        fun i => X i.succ
      have hXat (i : Fin (tensorRank p j + 1)) :
          MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
            (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q :=
        ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
      have hleft := smoothTensor_contraction_mdifferentiableAt F T.val T.property q
        tail (fun i => hXat i.succ)
      have hright := (iteratedCovariantJet_contMDiffAt_of_open F g A hA a ha j U hU
        tail (fun i => hX i.succ) q hq).mdifferentiableAt (by simp)
      have hsection : ∀ᶠ x in 𝓝 q,
          T.val x (fun i => tail i x) = iteratedCovariantJet F g A a j tail x := by
        filter_upwards [hU.mem_nhds hq] with x hx
        exact ih U hU tail (fun i => hX i.succ) x hx
      have hconnection := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hleft hright (by simp) hsection
      have hcorr (i : Fin (tensorRank p j)) :
          T.val q (fun l => Function.update tail i
            (leviCivitaFormula g (tail i) (X 0)) l q) =
          iteratedCovariantJet F g A a j
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q := by
        refine ih U hU _ ?_ q hq
        intro l
        classical
        by_cases hli : l = i
        · subst l
          simp only [Function.update_self]
          exact nativeLeviCivita_contMDiffOn g (X 0) (tail i) U hU (hX 0) (hX i.succ)
        · simpa only [Function.update_of_ne hli] using hX l.succ
      change nativeCovariantTensor F g A T.val T.property q (fun i => X i q) = _
      rw [nativeCovariantTensor_on_differentiable_fields F g A T.val T.property X q hXat]
      change A (fun x => T.val x (fun i => tail i x)) q (X 0 q) -
          ∑ i : Fin (tensorRank p j), T.val q (fun l => Function.update tail i
            (leviCivitaFormula g (tail i) (X 0)) l q) =
        A (iteratedCovariantJet F g A a j tail) q (X 0 q) -
          ∑ i : Fin (tensorRank p j), iteratedCovariantJet F g A a j
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q
      rw [hconnection]
      simp only [hcorr]

/-- The SAME tensor at every order equals the literal original jetAt on
the identical actual tangent vectors and identical native local extensions. -/
theorem nativeSmoothTensorJet_eq_jetAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ)
    (q : M) (v : Fin (tensorRank p j) → TangentSpace (𝓡 n) q) :
    (nativeSmoothTensorJet F b g A hA a ha j).val q v = jetAt F g A a j q v := by
  have h := nativeSmoothTensorJet_on_fields_of_open F b g A hA a ha j
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).open_baseSet
    (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => nativeExtension_contMDiffOn_baseSet q (v i)) q
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)
  simpa only [FiberBundle.extend_apply_self, jetAt] using h

include b hA in
/-- Exact original NativeTensorialityGoal, with witnesses obtained from the
native covariant formula and proved smooth, in every order. -/
theorem nativeTensorialityGoal (p : ℕ) : NativeTensorialityGoal F g A p := by
  intro a ha j
  exact ⟨(nativeSmoothTensorJet F b g A hA a ha j).val,
    nativeSmoothTensorJet_eq_jetAt F b g A hA a ha j⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
