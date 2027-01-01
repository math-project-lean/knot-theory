import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorJet

/-! Locality for every literal original covariant jet. Equality on one
genuine open set propagates through the actual native connection and all
Levi-Civita corrections. In particular, a perturbation which vanishes on
an open ball has zero original jets there at every order, irrespective of
the preferred tangent and bundle frames used for its coefficients. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Equality on a genuine open neighborhood propagates through the
ORIGINAL iterated formula on all locally smooth vector fields. -/
theorem iteratedCovariantJet_congr_on_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b)
    (U : Set M) (hU : IsOpen U) (hab : ∀ q ∈ U, a q = b q) (k : ℕ) :
    ∀ (X : Fin (tensorRank p k) → VectorField (n := n) (M := M)),
      (∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) →
      ∀ q ∈ U, iteratedCovariantJet F g A a k X q =
        iteratedCovariantJet F g A b k X q := by
  induction k with
  | zero =>
      intro X hX q hq
      change a q (fun i => X i q) = b q (fun i => X i q)
      rw [hab q hq]
  | succ k ih =>
      intro X hX q hq
      dsimp only [tensorRank] at X hX
      let tail : Fin (tensorRank p k) → VectorField (n := n) (M := M) :=
        fun i => X i.succ
      have hleft := (iteratedCovariantJet_contMDiffAt_of_open F g A hA a ha k
        U hU tail (fun i => hX i.succ) q hq).mdifferentiableAt (by simp)
      have hright := (iteratedCovariantJet_contMDiffAt_of_open F g A hA b hb k
        U hU tail (fun i => hX i.succ) q hq).mdifferentiableAt (by simp)
      have hsection : ∀ᶠ x in 𝓝 q,
          iteratedCovariantJet F g A a k tail x =
            iteratedCovariantJet F g A b k tail x := by
        filter_upwards [hU.mem_nhds hq] with x hx
        exact ih tail (fun i => hX i.succ) x hx
      have hconnection := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hleft hright (by simp) hsection
      have hcorr (i : Fin (tensorRank p k)) :
          iteratedCovariantJet F g A a k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
          iteratedCovariantJet F g A b k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q := by
        refine ih _ ?_ q hq
        intro j
        classical
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self]
          exact nativeLeviCivita_contMDiffOn g (X 0) (tail i) U hU (hX 0) (hX i.succ)
        · simpa only [Function.update_of_ne hji] using hX j.succ
      change A (iteratedCovariantJet F g A a k tail) q (X 0 q) -
          ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A a k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q =
        A (iteratedCovariantJet F g A b k tail) q (X 0 q) -
          ∑ i : Fin (tensorRank p k), iteratedCovariantJet F g A b k
            (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q
      rw [hconnection]
      simp only [hcorr]

/-- Locality for the literal jetAt, with exactly the native preferred
extensions in its definition. No replacement jet is used. -/
theorem jetAt_congr_on_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b)
    (U : Set M) (hU : IsOpen U) (hab : ∀ q ∈ U, a q = b q)
    (k : ℕ) (q : M) (hq : q ∈ U)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A a k q v = jetAt F g A b k q v := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hV : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  exact iteratedCovariantJet_congr_on_open F g A hA a b ha hb
    (U ∩ e.baseSet) hV (fun x hx => hab x hx.1) k
    (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => (nativeExtension_contMDiffOn_baseSet q (v i)).mono inter_subset_right)
    q ⟨hq,mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q⟩

/-- All actual native jet values vanish on the same open set where the
original smooth tensor vanishes, at every derivative order. -/
theorem jetAt_zero_on_open
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (U : Set M) (hU : IsOpen U) (haU : ∀ q ∈ U, a q = 0)
    (k : ℕ) (q : M) (hq : q ∈ U)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A a k q v = 0 := by
  rw [jetAt_congr_on_open F g A hA a (0 : Tensor (n := n) (V := V) p)
    ha (smoothTensor_zero F p) U hU haU k q hq v]
  exact jetAt_zero F g A p k q v

/-- The recursively constructed smooth native tensor is itself zero on
that same open set. This is equality in the actual tensor fiber. -/
theorem nativeSmoothTensorJet_zero_on_open
    {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (U : Set M) (hU : IsOpen U) (haU : ∀ q ∈ U, a q = 0)
    (k : ℕ) (q : M) (hq : q ∈ U) :
    (nativeSmoothTensorJet F basis g A hA a ha k).val q = 0 := by
  ext v
  rw [nativeSmoothTensorJet_eq_jetAt F basis g A hA a ha k q v]
  exact jetAt_zero_on_open F g A hA a ha U hU haU k q hq v

/-- Every original selected coefficient is zero there, for any scalar
weight. This does not infer general coefficient measurability from smoothness. -/
theorem weightedJet_zero_on_open
    {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (U : Set M) (hU : IsOpen U) (haU : ∀ q ∈ U, a q = 0)
    (weight : M → ℝ) (k : ℕ) (q : M) (hq : q ∈ U) :
    weightedJet F g A basis weight a k q = 0 := by
  apply PiLp.ext
  intro index
  simp [weightedJet,jetAt_zero_on_open F g A hA a ha U hU haU k q hq,
    metricFiberCoefficient]

#print axioms jetAt_congr_on_open
#print axioms jetAt_zero_on_open
#print axioms weightedJet_zero_on_open

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
