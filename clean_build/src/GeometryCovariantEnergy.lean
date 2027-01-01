import GeometryCovariantInverse
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 P038.CovariantExpansion P038.CovariantInverse
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
namespace P038.CovariantEnergy
universe u v w

private theorem bound_list {ι : Type w} (ts : List ι) (f : ι → NativeE 3) (r : ι → ℝ)
    (h : ∀ t ∈ ts, ‖f t‖ ≤ r t) : ‖(ts.map f).sum‖ ≤ (ts.map r).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (List.mem_cons_self ..))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))))
private theorem sum_list_mul {ι : Type w} (ts : List ι) (f : ι → ℝ) (a : ℝ) :
    (ts.map fun t => f t*a).sum = (ts.map f).sum*a := by
  induction ts with
  | nil => simp
  | cons h ts ih => simp only [List.map_cons,List.sum_cons,ih, add_mul]
private theorem sum_list_nonneg {ι : Type w} (ts : List ι) (f : ι → ℝ)
    (h : ∀ t ∈ ts, 0 ≤ f t) : 0 ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A)

abbrev OrdinaryIndex (D q m : ℕ) := Σ n : Fin (m+1), (Fin q → Fin D) × (Fin n.val → Fin D)

/-- Literal finite sum of all ordinary derivatives of the same native fixed-colour
zeroth tensor coefficients. Ordered slots and their multiplicities are retained. -/
def ordinaryEnergy (i : A.Chart) (q m : ℕ)
    (Rq : NativeOrderedTensorData A V Adj q)
    (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
    (x : A.Model) : ℝ :=
  ∑ p : OrdinaryIndex A.dimension q m,
    ‖iteratedFDeriv ℝ p.1.val (nativeBasis Adj C i q Rq s 0 p.2.1) x
      (reverseBasisTuple A.dimension p.1.val p.2.2)‖^2

theorem ordinaryEnergy_nonneg (i : A.Chart) (q m : ℕ)
    (Rq : NativeOrderedTensorData A V Adj q)
    (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
    (x : A.Model) : 0 ≤ ordinaryEnergy Adj C i q m Rq s x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem ordinarySlot_bound (i : A.Chart) (q m : ℕ)
    (Rq : NativeOrderedTensorData A V Adj q)
    (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
    (a : Fin q → Fin A.dimension) (n : ℕ) (hn : n ≤ m) (j : Fin n → Fin A.dimension)
    (x : A.Model) :
    ‖iteratedFDeriv ℝ n (nativeBasis Adj C i q Rq s 0 a) x (reverseBasisTuple A.dimension n j)‖
      ≤ Real.sqrt (ordinaryEnergy Adj C i q m Rq s x) := by
  classical
  apply (Real.le_sqrt (norm_nonneg _) (ordinaryEnergy_nonneg Adj C i q m Rq s x)).mpr
  exact Finset.single_le_sum (fun p _ => sq_nonneg
    ‖iteratedFDeriv ℝ p.1.val (nativeBasis Adj C i q Rq s 0 p.2.1) x
      (reverseBasisTuple A.dimension p.1.val p.2.2)‖)
    (Finset.mem_univ (⟨⟨n,Nat.lt_succ_of_le hn⟩,(a,j)⟩ : OrdinaryIndex A.dimension q m))

include hC hΓ in
theorem inverse_compact_pointwise (i : A.Chart) (q m : ℕ)
    (Rq : NativeOrderedTensorData A V Adj q)
    (Q : Set A.Model) (hQ : IsCompact Q) (hQU : Q ⊆ A.domain i) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
        (n : ℕ) (hn : n ≤ m) (a : Fin (q+n) → Fin A.dimension)
        (x : A.Model), x ∈ Q →
        ‖nativeBasis Adj C i q Rq s n a x‖ ≤ B * Real.sqrt (ordinaryEnergy Adj C i q m Rq s x) := by
  classical
  let Src := NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport
  let E (s : Src) (x : A.Model) := Real.sqrt (ordinaryEnergy Adj C i q m Rq s x)
  let I := Σ n : Fin (m+1), Fin (q+n.val) → Fin A.dimension
  have one (p : I) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : Src) (x : A.Model), x ∈ Q →
      ‖nativeBasis Adj C i q Rq s p.1.val p.2 x‖ ≤ D * E s x := by
    obtain ⟨ts,hts,hrep⟩ := inverseExpansion Adj C hC hΓ i q Rq p.1.val p.2
    have hTerm (t : InverseTerm A.dimension q) : ∃ M : ℝ, 0 ≤ M ∧
        (t ∈ ts → ∀ x ∈ Q, ‖t.coefficient x‖ ≤ M) := by
      by_cases ht : t ∈ ts
      · obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn ((hts t ht).2.continuousOn.mono hQU)
        exact ⟨max 0 M,le_max_left _ _,fun _ x hx => (hM x hx).trans (le_max_right _ _)⟩
      · exact ⟨0,le_rfl,fun h => (ht h).elim⟩
    choose M hM0 hM using hTerm
    refine ⟨(ts.map M).sum,sum_list_nonneg ts M (fun t _ => hM0 t),?_⟩
    intro s x hx
    rw [hrep s x (hQU hx)]
    have hbound (t : InverseTerm A.dimension q) (ht : t ∈ ts) :
        ‖t.coefficient x (iteratedFDeriv ℝ t.order (nativeBasis Adj C i q Rq s 0 t.slots) x
            (reverseBasisTuple A.dimension t.order t.derivativeSlots))‖ ≤ M t * E s x := by
      exact ((t.coefficient x).le_opNorm _).trans
        (mul_le_mul (hM t ht x hx)
          (ordinarySlot_bound Adj C i q m Rq s t.slots t.order
            ((hts t ht).1.trans (Nat.le_of_lt_succ p.1.isLt)) t.derivativeSlots x)
          (norm_nonneg _) (hM0 t))
    exact (bound_list ts _ _ hbound).trans_eq (sum_list_mul ts M (E s x))
  choose B hB0 hB using one
  let Btotal := 1 + ∑ p : I, B p
  have hsum : 0 ≤ ∑ p : I, B p := Finset.sum_nonneg (fun p _ => hB0 p)
  refine ⟨Btotal,by dsimp [Btotal]; linarith,?_⟩
  intro s n hn a x hx
  let p : I := ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩
  have hp : B p ≤ Btotal :=
    (Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left (by norm_num))
  exact (hB p s x hx).trans (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _))

/-- Sum of the absolute values of the actual inverse-Gram contraction
coefficients, over exactly the original ranks q,...,q+m. -/
def metricBudget (i : A.Chart) (q m : ℕ) (x : A.Model) : ℝ :=
  ∑ n ∈ Finset.range (m+1), ∑ b : Fin (q+n) → Fin A.dimension,
    ∑ c : Fin (q+n) → Fin A.dimension,
      |∏ j, (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x))⁻¹ (b j) (c j)|

theorem metricBudget_nonneg (i : A.Chart) (q m : ℕ) (x : A.Model) :
    0 ≤ metricBudget g i q m x := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

theorem metricBudget_continuous (i : A.Chart) (q m : ℕ) :
    ContinuousOn (metricBudget g i q m) (A.domain i) := by
  unfold metricBudget
  apply continuousOn_finset_sum
  intro n hn
  apply continuousOn_finset_sum
  intro b hb
  apply continuousOn_finset_sum
  intro c hc
  apply ContinuousOn.abs
  have hprod : ContDiffOn ℝ ∞ (fun x =>
      ∏ j, (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x))⁻¹ (b j) (c j)) (A.domain i) := by
    apply contDiffOn_prod
    intro j hj
    exact Geometry.GG37.nativeInverseGramEntry_smooth A g i (b j) (c j)
  exact hprod.continuousOn

include hC hΓ in
/-- Actual all-finite-order, two-sided compact comparison. The physical side
is the original inverse-Gram contraction of the original covariant jets. -/
theorem compact_two_sided (i : A.Chart) (q m : ℕ)
    (Rq : NativeOrderedTensorData A V Adj q)
    (Q : Set A.Model) (hQ : IsCompact Q) (hQU : Q ⊆ A.domain i) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
      ∀ (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
        (x : A.Model), x ∈ Q →
        ordinaryEnergy Adj C i q m Rq s x ≤ F * nativeJetPairing C g s s m i x ∧
        nativeJetPairing C g s s m i x ≤ G * ordinaryEnergy Adj C i q m Rq s x := by
  classical
  obtain ⟨B,hB,hfor⟩ := P038.CovariantCompact.compact_pointwise Adj C hC hΓ g i q m Rq Q hQ hQU
  obtain ⟨D,hD,hinv⟩ := inverse_compact_pointwise Adj C hC hΓ i q m Rq Q hQ hQU
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn ((metricBudget_continuous g i q m).mono hQU)
  let F : ℝ := 1 + Fintype.card (OrdinaryIndex A.dimension q m) * B^2
  let G : ℝ := (max 1 M) * D^2
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨F,G,hF,hG,?_⟩
  intro s x hx
  let E := ordinaryEnergy Adj C i q m Rq s x
  let P := nativeJetPairing C g s s m i x
  have hE : 0 ≤ E := ordinaryEnergy_nonneg Adj C i q m Rq s x
  have hP : 0 ≤ P := by
    change 0 ≤ ∑ n ∈ Finset.range (m+1), _
    apply Finset.sum_nonneg
    intro n hn
    exact (orderedCoefficientEnergy_nonneg (Geometry.GG37.nativeMetricFrame A g i x)
      (orderedCovariantTensorJet C s n i x)).trans_eq
        (nativeOrderedEnergy_eq_intrinsic g i x (hQU hx) _)
  constructor
  · have hterm (p : OrdinaryIndex A.dimension q m) :
        ‖iteratedFDeriv ℝ p.1.val (nativeBasis Adj C i q Rq s 0 p.2.1) x
          (reverseBasisTuple A.dimension p.1.val p.2.2)‖^2 ≤ B^2 * P := by
      have h := hfor s p.2.1 p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.2 x hx
      calc
        _ ≤ (B * Real.sqrt P)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = _ := by rw [mul_pow,Real.sq_sqrt hP]
    calc
      _ ≤ ∑ _ : OrdinaryIndex A.dimension q m, B^2 * P := Finset.sum_le_sum (fun p _ => hterm p)
      _ = (Fintype.card (OrdinaryIndex A.dimension q m) * B^2) * P := by simp [mul_assoc]
      _ ≤ F * P := by apply mul_le_mul_of_nonneg_right _ hP; dsimp [F]; linarith
  · have hslot (n : ℕ) (hn : n ≤ m) (a : Fin (q+n) → Fin A.dimension) :
        ‖orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))‖
          ≤ D * Real.sqrt E := by
      have h := hinv s n hn a x hx
      change ‖Geometry.GG37.nativeColour A V Adj i
        (orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)))‖ ≤ _ at h
      simpa only [LinearIsometryEquiv.norm_map] using h
    have hinner (n : ℕ) (hn : n ≤ m) (a b : Fin (q+n) → Fin A.dimension) :
        |inner ℝ (orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)))
          (orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (b j)))|
          ≤ D^2 * E := by
      calc
        _ ≤ ‖orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))‖ *
            ‖orderedCovariantTensorJet C s n i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (b j))‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (D * Real.sqrt E) * (D * Real.sqrt E) :=
          mul_le_mul (hslot n hn a) (hslot n hn b) (norm_nonneg _) (by positivity)
        _ = D^2 * E := by nlinarith only [Real.sq_sqrt hE]
    have hpair : P ≤ metricBudget g i q m x * (D^2 * E) := by
      change (∑ n ∈ Finset.range (m+1), nativeOrderedPairing g i x
        (orderedCovariantTensorJet C s n i x) (orderedCovariantTensorJet C s n i x)) ≤ _
      unfold metricBudget
      simp only [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro n hn
      unfold nativeOrderedPairing
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hinner n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) a b)
          (abs_nonneg _))
    have habudget : |metricBudget g i q m x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM x hx
    have hbudget : metricBudget g i q m x ≤ max 1 M :=
      (le_abs_self _).trans (habudget.trans (le_max_right _ _))
    calc
      _ ≤ metricBudget g i q m x * (D^2 * E) := hpair
      _ ≤ (max 1 M) * (D^2 * E) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = G * E := (mul_assoc _ _ _).symm

end P038.CovariantEnergy
