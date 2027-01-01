import GeometryCovariantExpansion
import GeometryCovariantControl
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 P038.CovariantExpansion
namespace P038.CovariantCompact
universe u v w
variable {D : ℕ}
private abbrev Y := NativeE 3
private abbrev EndY := Y →L[ℝ] Y
private theorem bound_list {ι : Type v} (ts : List ι) (f : ι → Y) (r : ι → ℝ)
    (h : ∀ t ∈ ts, ‖f t‖ ≤ r t) :
    ‖(ts.map f).sum‖ ≤ (ts.map r).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (List.mem_cons_self ..))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))))

private theorem sum_list_mul {ι : Type v} (ts : List ι) (f : ι → ℝ) (a : ℝ) :
    (ts.map fun t => f t*a).sum = (ts.map f).sum*a := by
  induction ts with
  | nil => simp
  | cons h ts ih => simp only [List.map_cons,List.sum_cons,ih, add_mul]

private theorem sum_list_nonneg {ι : Type v} (ts : List ι) (f : ι → ℝ)
    (h : ∀ t ∈ ts, 0 ≤ f t) : 0 ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem outerDerivative_eq_iteratedReverseBasis
    (f : NativeE D → NativeE 3) (U : Set (NativeE D)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) (a : Fin n → Fin D) (x : NativeE D) (hx : x ∈ U) :
    outerDerivative (List.ofFn a).reverse f x =
      iteratedFDeriv ℝ n f x (reverseBasisTuple D n a) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply] <;> simp [List.ofFn_zero, outerDerivative]
  | succ n ih =>
    let a₀ : Fin n → Fin D := Fin.init a
    let j : Fin D := a (Fin.last n)
    have hs : Fin.snoc a₀ j = a := Fin.snoc_init_self a
    have hlist : List.ofFn a = List.ofFn a₀ ++ [j] := List.ofFn_succ_last
    rw [hlist,List.reverse_append]
    change fderiv ℝ (outerDerivative (List.ofFn a₀).reverse f) x
      (EuclideanSpace.basisFun (Fin D) ℝ j) = _
    have heq : outerDerivative (List.ofFn a₀).reverse f =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y (reverseBasisTuple D n a₀)) :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => ih a₀ y hy)
    have hwithin : DifferentiableAt ℝ (iteratedFDerivWithin ℝ n f U) x :=
      ((hf.differentiableOn_iteratedFDerivWithin (m := n)
        (by exact_mod_cast (ENat.coe_lt_top n)) hU.uniqueDiffOn) x hx).differentiableAt
          (hU.mem_nhds hx)
    have hgerm : iteratedFDerivWithin ℝ n f U =ᶠ[𝓝 x] iteratedFDeriv ℝ n f :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => iteratedFDerivWithin_of_isOpen n hU hy)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      hwithin.congr_of_eventuallyEq hgerm.symm
    rw [heq.fderiv_eq, fderiv_orderedEvaluation _ x _ hd,
      ← hs, reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left] <;> rfl

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A)

include hC hΓ in
theorem compact_pointwise
    (i : (A).Chart)
    (q m : ℕ)
    (Rq : NativeOrderedTensorData (A) (V)
      (Adj) q)
    (Q : Set (A.Model)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : NativeCompactCore.Core (A)
          (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
        (a : Fin q → Fin A.dimension) (n : ℕ) (hn : n ≤ m) (j : Fin n → Fin A.dimension)
        (x : A.Model) (hx : x ∈ Q),
        ‖iteratedFDeriv ℝ n
            (nativeBasis Adj C i q Rq s 0 a) x
            (reverseBasisTuple A.dimension n j)‖ ≤ B * Real.sqrt (nativeJetPairing C g s s m i x) := by
  classical
  let U := (A).domain i
  let Src := NativeCompactCore.Core (A)
    (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport
  let G (s : Src) (r : ℕ) (a : Fin (q+r) → Fin A.dimension) : A.Model → Y :=
    nativeBasis Adj C i q Rq s r a
  let E (s : Src) (x : A.Model) := Real.sqrt (nativeJetPairing C g s s m i x)
  let I := Σ n : Fin (m+1), (Fin q → Fin A.dimension) × (Fin n.val → Fin A.dimension)
  letI : Fintype I := inferInstanceAs (Fintype (Σ n : Fin (m+1), (Fin q → Fin A.dimension) × (Fin n.val → Fin A.dimension)))
  have hU : IsOpen U := (A).domain_open i
  have h0smooth (s : Src) (a : Fin q → Fin A.dimension) : ContDiffOn ℝ ∞ (G s 0 a) U := by
    let Fibre := V i
    let Cₗ := (Geometry.GG37.nativeColour (A) (V)
      (Adj) i).toContinuousLinearEquiv.toContinuousLinearMap
    let T : A.Model → NativeOrdered A.dimension q Fibre := orderedCovariantTensorJet C s 0 i
    have hT : ContDiffOn ℝ ∞ T U :=
      orderedCovariantTensorJet_smooth C s (hC)
        (hΓ) 0 i
    exact (Cₗ.contDiff (n := ∞)).comp_contDiffOn (orderedEvaluation_smooth T U hT
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)))
  obtain ⟨D,hD,hCov⟩ := P038.CovariantControl.compact_control Adj C g i q m Rq Q hQ hQU
  have one_bound (p : I) : ∃ Dₚ : ℝ, 0 ≤ Dₚ ∧
      ∀ (s : Src) (x : A.Model), x ∈ Q →
        ‖iteratedFDeriv ℝ p.1.val (G s 0 p.2.1) x (reverseBasisTuple A.dimension p.1.val p.2.2)‖ ≤ Dₚ * E s x := by
    let n := p.1.val
    let a := p.2.1
    let j := p.2.2
    let js := (List.ofFn j).reverse
    have hn : n ≤ m := Nat.le_of_lt_succ p.1.isLt
    have hlen : js.length = n := by simp [js, n]
    obtain ⟨ts,hts,hRep⟩ :=
      ordinaryExpansion Adj C hC hΓ i q Rq 0 a js
    have hTerm (t : OrdinaryTerm A.dimension q) : ∃ M : ℝ, 0 ≤ M ∧
        (t ∈ ts → ∀ x ∈ Q, ‖t.coefficient x‖ ≤ M) := by
      by_cases ht : t ∈ ts
      · obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (((hts t ht).2.continuousOn).mono hQU)
        exact ⟨max 0 M,le_max_left _ _,fun _ x hx => (hM x hx).trans (le_max_right _ _)⟩
      · exact ⟨0,le_rfl,fun h => (ht h).elim⟩
    choose M hM₀ hM using hTerm
    let Kₚ := (ts.map fun t => M t * D).sum
    refine ⟨Kₚ,sum_list_nonneg ts _ (fun t _ => mul_nonneg (hM₀ t) hD.le),?_⟩
    intro s x hx
    have hRep' : iteratedFDeriv ℝ n (G s 0 a) x (reverseBasisTuple A.dimension n j) =
        (ts.map fun t => t.coefficient x (G s t.order t.slots x)).sum :=
      (outerDerivative_eq_iteratedReverseBasis (G s 0 a) U hU (h0smooth s a)
        n j x (hQU hx)).symm.trans (hRep s x (hQU hx))
    have hEval (t : OrdinaryTerm A.dimension q) (ht : t ∈ ts) :
        ‖t.coefficient x (G s t.order t.slots x)‖ ≤ (M t * D) * E s x := by
      have hn' : t.order ≤ n := by
        simpa only [zero_add,hlen] using (hts t ht).1
      calc
        _ ≤ ‖t.coefficient x‖ * ‖G s t.order t.slots x‖ := (t.coefficient x).le_opNorm _
        _ ≤ M t * (D * E s x) :=
          mul_le_mul (hM t ht x hx) (hCov s t.order (hn'.trans hn) t.slots x hx)
            (norm_nonneg _) (hM₀ t)
        _ = _ := (mul_assoc _ _ _).symm
    change ‖iteratedFDeriv ℝ n (G s 0 a) x (reverseBasisTuple A.dimension n j)‖ ≤ _
    rw [hRep']
    exact (bound_list ts _ _ hEval).trans_eq (sum_list_mul ts (fun t => M t * D) (E s x))
  choose M hM hBounds using one_bound
  let B : ℝ := 1 + ∑ p : I, M p
  have hSum : 0 ≤ (∑ p : I, M p) := Finset.sum_nonneg (fun p _ => hM p)
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨B,hB,?_⟩
  intro s a n hn j x hx
  let p : I := ⟨⟨n,Nat.lt_succ_of_le hn⟩,(a,j)⟩
  have hMp : M p ≤ ∑ k : I, M k :=
    Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ p)
  have hMpB : M p ≤ B := hMp.trans (le_add_of_nonneg_left (by norm_num))
  have h := (hBounds p s x hx).trans (mul_le_mul_of_nonneg_right hMpB (Real.sqrt_nonneg _))
  exact h


end P038.CovariantCompact
