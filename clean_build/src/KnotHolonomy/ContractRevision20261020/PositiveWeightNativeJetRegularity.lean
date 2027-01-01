import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaRegularity
import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightCoreAlgebra

/-!
All-order regularity of the literal original iterated covariant formula on
actual locally smooth fields. The original smooth reference connection and
the proven original Levi-Civita regularity supply every differentiability
premise needed in the induction. Native extensions share one actual chart.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Each original native tangent extension is smooth throughout the same
actual chart base; this domain is independent of the vector being extended. -/
theorem nativeExtension_contMDiffOn_baseSet (q : M) (v : TangentSpace (𝓡 n) q) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, FiberBundle.extend (Model n) v x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n))))
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hc : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞
      (fun _ : M => (e ⟨q, v⟩).2) e.baseSet := contMDiffOn_const
  intro x hx
  rw [e.contMDiffWithinAt_section _ hx]
  apply (hc x hx).congr
  · intro y hy
    change (e ⟨y, e.symm y (e ⟨q, v⟩).2⟩).2 = (e ⟨q, v⟩).2
    have he := congrArg (fun pair : M × Model n => pair.2)
      (e.apply_mk_symm hy (e ⟨q, v⟩).2)
    exact he
  · change (e ⟨x, e.symm x (e ⟨q, v⟩).2⟩).2 = (e ⟨q, v⟩).2
    have he := congrArg (fun pair : M × Model n => pair.2)
      (e.apply_mk_symm hx (e ⟨q, v⟩).2)
    exact he

variable [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- All orders of the ORIGINAL iterated formula give actual smooth local
sections on actual smooth local vector fields. This theorem does not assume
the existence, smoothness, or linearity of a covariant-jet tensor. -/
theorem iteratedCovariantJet_contMDiffOn
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (k : ℕ) :
    ∀ (U : Set M) (hU : IsOpen U)
      (X : Fin (tensorRank p k) → VectorField (n := n) (M := M)),
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, iteratedCovariantJet F g A a k X x⟩ : TotalSpace F V)) U := by
  induction k with
  | zero =>
      intro U hU X hX q hq
      exact (smoothTensor_contraction_contMDiffAt F a ha q X
        (fun i => (hX i q hq).contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt
  | succ k ih =>
      intro U hU X hX
      dsimp only [tensorRank] at X hX
      let tail : Fin (tensorRank p k) → VectorField (n := n) (M := M) := fun i => X i.succ
      have htail := ih U hU tail (fun i => hX i.succ)
      have hmain : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
          (fun x => (⟨x, A (iteratedCovariantJet F g A a k tail) x (X 0 x)⟩ :
            TotalSpace F V)) U := by
        intro q hq
        exact ((nativeSmoothConnection_contMDiffAt_of_local F A hA
          (iteratedCovariantJet F g A a k tail) U hU htail q hq).clm_bundle_apply
            ((hX 0 q hq).contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt
      have hcorr (i : Fin (tensorRank p k)) : ContMDiffOn (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, F)) ∞
          (fun x => (⟨x, iteratedCovariantJet F g A a k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) x⟩ :
              TotalSpace F V)) U := by
        apply ih U hU
        intro j
        classical
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self]
          exact nativeLeviCivita_contMDiffOn g (X 0) (tail i) U hU (hX 0) (hX i.succ)
        · simpa only [Function.update_of_ne hj] using hX j.succ
      have hsum := ContMDiffOn.sum_section (s := Finset.univ) (fun i _ => hcorr i)
      simpa only [iteratedCovariantJet, covariantStep, Pi.sub_apply, tail] using hmain.sub_section hsum

theorem iteratedCovariantJet_contMDiffAt_of_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (k : ℕ)
    (U : Set M) (hU : IsOpen U)
    (X : Fin (tensorRank p k) → VectorField (n := n) (M := M))
    (hX : ∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U)
    (q : M) (hq : q ∈ U) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, iteratedCovariantJet F g A a k X x⟩ : TotalSpace F V)) q :=
  ((iteratedCovariantJet_contMDiffOn F g A hA a ha k U hU X hX) q hq).contMDiffAt
    (hU.mem_nhds hq)

/-- In particular, the exact sections differentiated by the original jetAt
are genuinely smooth at their common center, in every derivative order. -/
theorem iteratedCovariantJet_nativeExtension_contMDiffAt
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (k : ℕ)
    (q : M) (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, iteratedCovariantJet F g A a k
        (fun i => FiberBundle.extend (Model n) (v i)) x⟩ : TotalSpace F V)) q :=
  iteratedCovariantJet_contMDiffAt_of_open F g A hA a ha k
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).open_baseSet
    (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => nativeExtension_contMDiffOn_baseSet q (v i)) q
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
