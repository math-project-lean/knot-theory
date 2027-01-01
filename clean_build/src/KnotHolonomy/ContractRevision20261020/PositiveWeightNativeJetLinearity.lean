import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-!
All-order additivity and real homogeneity of the ORIGINAL native jets on
the ORIGINAL smooth tensor carrier. Connection additivity is used only after
proving the actual section arguments smooth. Local induction equalities are
transported through the same connection by its genuine locality theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeFields_LC_update_contMDiffOn {r : ℕ} (U : Set M) (hU : IsOpen U)
    (X : Fin (r + 1) → VectorField (n := n) (M := M))
    (hX : ∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U)
    (i : Fin r) :
    ∀ j, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Function.update (fun l : Fin r => X l.succ) i
        (leviCivitaFormula g (X i.succ) (X 0)) j x⟩ :
          TotalSpace (Model n) (TangentSpace (𝓡 n)))) U := by
  intro j
  classical
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact nativeLeviCivita_contMDiffOn g (X 0) (X i.succ) U hU (hX 0) (hX i.succ)
  · simpa only [Function.update_of_ne hj] using hX j.succ

theorem iteratedCovariantJet_add_of_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b) (k : ℕ) :
    ∀ (U : Set M) (hU : IsOpen U)
      (X : Fin (tensorRank p k) → VectorField (n := n) (M := M)),
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) →
      ∀ q ∈ U, iteratedCovariantJet F g A (fun x => a x + b x) k X q =
        iteratedCovariantJet F g A a k X q + iteratedCovariantJet F g A b k X q := by
  induction k with
  | zero =>
      intro U hU X hX q hq
      simp only [iteratedCovariantJet, ContinuousMultilinearMap.add_apply]
  | succ k ih =>
      intro U hU X hX q hq
      dsimp only [tensorRank] at X hX
      let tail : Fin (tensorRank p k) → VectorField (n := n) (M := M) := fun i => X i.succ
      let Ta := iteratedCovariantJet F g A a k tail
      let Tb := iteratedCovariantJet F g A b k tail
      let Tab := iteratedCovariantJet F g A (fun x => a x + b x) k tail
      have hsa := iteratedCovariantJet_contMDiffAt_of_open F g A hA a ha k U hU
        tail (fun i => hX i.succ) q hq
      have hsb := iteratedCovariantJet_contMDiffAt_of_open F g A hA b hb k U hU
        tail (fun i => hX i.succ) q hq
      have hsab := iteratedCovariantJet_contMDiffAt_of_open F g A hA
        (fun x => a x + b x) (smoothTensor_add F a b ha hb) k U hU
        tail (fun i => hX i.succ) q hq
      have heq : ∀ᶠ x in 𝓝 q, Tab x = Ta x + Tb x := by
        filter_upwards [hU.mem_nhds hq] with x hx
        exact ih U hU tail (fun i => hX i.succ) x hx
      have hd := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hsab.mdifferentiableAt (by simp))
        ((hsa.add_section hsb).mdifferentiableAt (by simp)) (by simp) heq
      have hadd := A.isCovariantDerivativeOnUniv.add
        (hsa.mdifferentiableAt (by simp)) (hsb.mdifferentiableAt (by simp))
      have hmain : A Tab q (X 0 q) = A Ta q (X 0 q) + A Tb q (X 0 q) := by
        rw [hd]
        exact congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L (X 0 q)) hadd
      have hcorr (i : Fin (tensorRank p k)) :
          iteratedCovariantJet F g A (fun x => a x + b x) k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
          iteratedCovariantJet F g A a k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q +
          iteratedCovariantJet F g A b k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q :=
        ih U hU _ (nativeFields_LC_update_contMDiffOn g U hU X hX i) q hq
      change A Tab q (X 0 q) -
          ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A (fun x => a x + b x) k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
        (A Ta q (X 0 q) - ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A a k
          (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q) +
        (A Tb q (X 0 q) - ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A b k
          (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q)
      rw [hmain]
      simp only [hcorr, Finset.sum_add_distrib]
      module

theorem iteratedCovariantJet_const_smul_of_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (c : ℝ) (k : ℕ) :
    ∀ (U : Set M) (hU : IsOpen U)
      (X : Fin (tensorRank p k) → VectorField (n := n) (M := M)),
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) →
      ∀ q ∈ U, iteratedCovariantJet F g A (fun x => c • a x) k X q =
        c • iteratedCovariantJet F g A a k X q := by
  induction k with
  | zero =>
      intro U hU X hX q hq
      simp only [iteratedCovariantJet, ContinuousMultilinearMap.smul_apply]
  | succ k ih =>
      intro U hU X hX q hq
      dsimp only [tensorRank] at X hX
      let tail : Fin (tensorRank p k) → VectorField (n := n) (M := M) := fun i => X i.succ
      let Ta := iteratedCovariantJet F g A a k tail
      let Tc := iteratedCovariantJet F g A (fun x => c • a x) k tail
      have hsa := iteratedCovariantJet_contMDiffAt_of_open F g A hA a ha k U hU
        tail (fun i => hX i.succ) q hq
      have hsc := iteratedCovariantJet_contMDiffAt_of_open F g A hA
        (fun x => c • a x) (smoothTensor_smul F a ha (fun _ => c) contMDiff_const) k U hU
        tail (fun i => hX i.succ) q hq
      have heq : ∀ᶠ x in 𝓝 q, Tc x = c • Ta x := by
        filter_upwards [hU.mem_nhds hq] with x hx
        exact ih U hU tail (fun i => hX i.succ) x hx
      have hd := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hsc.mdifferentiableAt (by simp))
        ((hsa.const_smul_section (a := c)).mdifferentiableAt (by simp)) (by simp) heq
      have hsmul := A.isCovariantDerivativeOnUniv.smul_const c
        (hsa.mdifferentiableAt (by simp))
      have hmain : A Tc q (X 0 q) = c • A Ta q (X 0 q) := by
        rw [hd]
        exact congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L (X 0 q)) hsmul
      have hcorr (i : Fin (tensorRank p k)) :
          iteratedCovariantJet F g A (fun x => c • a x) k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
          c • iteratedCovariantJet F g A a k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q :=
        ih U hU _ (nativeFields_LC_update_contMDiffOn g U hU X hX i) q hq
      change A Tc q (X 0 q) -
          ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A (fun x => c • a x) k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
        c • (A Ta q (X 0 q) - ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A a k
          (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q)
      rw [hmain]
      simp only [hcorr, Finset.smul_sum, smul_sub]

/-- Additivity of every literal original jetAt on original smooth tensors. -/
theorem jetAt_add_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b)
    (k : ℕ) (q : M) (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A (fun x => a x + b x) k q v = jetAt F g A a k q v + jetAt F g A b k q v :=
  iteratedCovariantJet_add_of_open F g A hA a b ha hb k
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).open_baseSet
    (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => nativeExtension_contMDiffOn_baseSet q (v i)) q
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)

theorem jetAt_const_smul_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (c : ℝ) (k : ℕ) (q : M) (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A (fun x => c • a x) k q v = c • jetAt F g A a k q v :=
  iteratedCovariantJet_const_smul_of_open F g A hA a ha c k
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).open_baseSet
    (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => nativeExtension_contMDiffOn_baseSet q (v i)) q
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)

variable {r : ℕ} (basis : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)

theorem weightedJet_add_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b) (k : ℕ) :
    weightedJet F g A basis weight (fun x => a x + b x) k =
      weightedJet F g A basis weight a k + weightedJet F g A basis weight b k := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F basis q
      (jetAt F g A (fun x => a x + b x) k q (fun j => metricFrame g q (index.1 j))) index.2 =
    weight q * metricFiberCoefficient F basis q
      (jetAt F g A a k q (fun j => metricFrame g q (index.1 j))) index.2 +
    weight q * metricFiberCoefficient F basis q
      (jetAt F g A b k q (fun j => metricFrame g q (index.1 j))) index.2
  rw [jetAt_add_of_smoothTensor F g A hA a b ha hb, actualMetricFiberCoefficient_add, mul_add]

theorem weightedJet_const_smul_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (c : ℝ) (k : ℕ) :
    weightedJet F g A basis weight (fun x => c • a x) k =
      c • weightedJet F g A basis weight a k := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient F basis q
      (jetAt F g A (fun x => c • a x) k q (fun j => metricFrame g q (index.1 j))) index.2 =
    c * (weight q * metricFiberCoefficient F basis q
      (jetAt F g A a k q (fun j => metricFrame g q (index.1 j))) index.2)
  rw [jetAt_const_smul_of_smoothTensor F g A hA a ha, actualMetricFiberCoefficient_smul]
  ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
