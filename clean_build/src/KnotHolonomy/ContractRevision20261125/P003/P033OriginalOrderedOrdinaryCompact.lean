import KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence

open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact
universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4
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

theorem originalOuterBasisWordDerivative_eq_iteratedReverseBasis
    (f : NativeE 4 → NativeE 3) (U : Set (NativeE 4)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) (a : Fin n → Fin 4) (x : NativeE 4) (hx : x ∈ U) :
    originalOuterBasisWordDerivative (List.ofFn a).reverse f x =
      iteratedFDeriv ℝ n f x (reverseBasisTuple 4 n a) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply] <;> simp [List.ofFn_zero, originalOuterBasisWordDerivative]
  | succ n ih =>
    let a₀ : Fin n → Fin 4 := Fin.init a
    let j : Fin 4 := a (Fin.last n)
    have hs : Fin.snoc a₀ j = a := Fin.snoc_init_self a
    have hlist : List.ofFn a = List.ofFn a₀ ++ [j] := List.ofFn_succ_last
    rw [hlist,List.reverse_append]
    change fderiv ℝ (originalOuterBasisWordDerivative (List.ofFn a₀).reverse f) x
      (EuclideanSpace.basisFun (Fin 4) ℝ j) = _
    have heq : originalOuterBasisWordDerivative (List.ofFn a₀).reverse f =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y (reverseBasisTuple 4 n a₀)) :=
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

theorem originalOrderedOrdinaryBasisCoefficient_compact_pointwise
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) :
    let C := originalNativeConnection S hS
    let g := originalNativeMetric S hS
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : NativeCompactCore.Core (originalNativeAtlas S)
          (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport)
        (a : Fin q → Fin 4) (n : ℕ) (hn : n ≤ m) (j : Fin n → Fin 4)
        (x : NativeE 4) (hx : x ∈ Q),
        ‖iteratedFDeriv ℝ n
            (originalOrderedCovariantBasisCoefficient S hS i q Rq s 0 a) x
            (reverseBasisTuple 4 n j)‖ ≤ B * Real.sqrt (nativeJetPairing C g s s m i x) := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  intro C g
  let U := (originalNativeAtlas S).domain i
  let Src := NativeCompactCore.Core (originalNativeAtlas S)
    (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport
  let G (s : Src) (r : ℕ) (a : Fin (q+r) → Fin 4) : X → Y :=
    originalOrderedCovariantBasisCoefficient S hS i q Rq s r a
  let E (s : Src) (x : X) := Real.sqrt (nativeJetPairing C g s s m i x)
  let I := Σ n : Fin (m+1), (Fin q → Fin 4) × (Fin n.val → Fin 4)
  letI : Fintype I := inferInstanceAs (Fintype (Σ n : Fin (m+1), (Fin q → Fin 4) × (Fin n.val → Fin 4)))
  have hU : IsOpen U := (originalNativeAtlas S).domain_open i
  have h0smooth (s : Src) (a : Fin q → Fin 4) : ContDiffOn ℝ ∞ (G s 0 a) U := by
    let V := OriginalNativeColour S i
    let Cₗ := (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i).toContinuousLinearEquiv.toContinuousLinearMap
    let T : X → NativeOrdered 4 q V := orderedCovariantTensorJet C s 0 i
    have hT : ContDiffOn ℝ ∞ T U :=
      orderedCovariantTensorJet_smooth C s (originalNativeConnection_colour_smooth S hS)
        (originalNativeConnection_tangent_smooth S hS) 0 i
    exact (Cₗ.contDiff (n := ∞)).comp_contDiffOn (orderedEvaluation_smooth T U hT
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))
  obtain ⟨D,hD,hCov⟩ := originalOrderedCovariantBasisCoefficient_compact_control
    S hS i q m Rq Q hQ hQU
  have one_bound (p : I) : ∃ Dₚ : ℝ, 0 ≤ Dₚ ∧
      ∀ (s : Src) (x : X), x ∈ Q →
        ‖iteratedFDeriv ℝ p.1.val (G s 0 p.2.1) x (reverseBasisTuple 4 p.1.val p.2.2)‖ ≤ Dₚ * E s x := by
    let n := p.1.val
    let a := p.2.1
    let j := p.2.2
    let js := (List.ofFn j).reverse
    have hn : n ≤ m := Nat.le_of_lt_succ p.1.isLt
    have hlen : js.length = n := by simp [js, n]
    obtain ⟨ts,hts,hRep⟩ :=
      originalOrderedCovariantBasisCoefficient_ordinaryExpansion S hS i q Rq 0 a js
    have hTerm (t : OriginalOrderedOrdinaryExpansionTerm q) : ∃ M : ℝ, 0 ≤ M ∧
        (t ∈ ts → ∀ x ∈ Q, ‖t.coefficient x‖ ≤ M) := by
      by_cases ht : t ∈ ts
      · obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (((hts t ht).2.continuousOn).mono hQU)
        exact ⟨max 0 M,le_max_left _ _,fun _ x hx => (hM x hx).trans (le_max_right _ _)⟩
      · exact ⟨0,le_rfl,fun h => (ht h).elim⟩
    choose M hM₀ hM using hTerm
    let Kₚ := (ts.map fun t => M t * D).sum
    refine ⟨Kₚ,sum_list_nonneg ts _ (fun t _ => mul_nonneg (hM₀ t) hD.le),?_⟩
    intro s x hx
    have hRep' : iteratedFDeriv ℝ n (G s 0 a) x (reverseBasisTuple 4 n j) =
        (ts.map fun t => t.coefficient x (G s t.order t.slots x)).sum :=
      (originalOuterBasisWordDerivative_eq_iteratedReverseBasis (G s 0 a) U hU (h0smooth s a)
        n j x (hQU hx)).symm.trans (hRep s x (hQU hx))
    have hEval (t : OriginalOrderedOrdinaryExpansionTerm q) (ht : t ∈ ts) :
        ‖t.coefficient x (G s t.order t.slots x)‖ ≤ (M t * D) * E s x := by
      have hn' : t.order ≤ n := by
        simpa only [zero_add,hlen] using (hts t ht).1
      calc
        _ ≤ ‖t.coefficient x‖ * ‖G s t.order t.slots x‖ := (t.coefficient x).le_opNorm _
        _ ≤ M t * (D * E s x) :=
          mul_le_mul (hM t ht x hx) (hCov s t.order (hn'.trans hn) t.slots x hx)
            (norm_nonneg _) (hM₀ t)
        _ = _ := (mul_assoc _ _ _).symm
    change ‖iteratedFDeriv ℝ n (G s 0 a) x (reverseBasisTuple 4 n j)‖ ≤ _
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


end KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact.originalOrderedOrdinaryBasisCoefficient_compact_pointwise
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact.originalOrderedOrdinaryBasisCoefficient_compact_pointwise
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact.originalOuterBasisWordDerivative_eq_iteratedReverseBasis
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact.originalOuterBasisWordDerivative_eq_iteratedReverseBasis
