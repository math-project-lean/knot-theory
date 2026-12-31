import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
set_option maxHeartbeats 132000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows

/-- The two tests in the weak identity need only be square integrable on the
given patch. In particular no bound on the volume of the patch is used. -/
private theorem pairing_add_on_patch
    (μ : Measure V)
    (a b : Lp C 2 μ)
    (ψ : V → C)
    (hψ : MemLp ψ 2 μ) :
    (∫ x, inner ℝ ((a + b) x) (ψ x) ∂μ) =
      (∫ x, inner ℝ (a x) (ψ x) ∂μ) +
      (∫ x, inner ℝ (b x) (ψ x) ∂μ) := by
  have hpair (f : Lp C 2 μ) :
      Integrable (fun x => inner ℝ (f x) (ψ x)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) f (hψ.toLp ψ)).congr ?_
    filter_upwards [hψ.coeFn_toLp] with x hx
    exact congrArg (fun y : C => inner ℝ (f x) y) hx
  calc
    _ = ∫ x, (inner ℝ (a x) (ψ x) + inner ℝ (b x) (ψ x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a b] with x hx
      rw [hx, Pi.add_apply, inner_add_left]
    _ = _ := integral_add (hpair a) (hpair b)

/-- Add two actual rows at each word. The tests and their differentiated
versions are compactly supported on the ambient space before restriction. -/
private theorem add_ordered_rows
    (D : Set V) (d : ℕ)
    (a b : Slots D)
    (ha : OrderedWeakJets D d a)
    (hb : OrderedWeakJets D d b) :
    OrderedWeakJets D d (fun w => a w + b w) := by
  intro w i hw φ hφ hc hs
  let μ := (volume : Measure V).restrict D
  let e := EuclideanSpace.single i (1 : ℝ)
  let ψ : V → C := fun x => fderiv ℝ φ x e
  have hψcont : Continuous ψ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport ψ := hc.fderiv_apply ℝ e
  have hφ₂ : MemLp φ 2 μ :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict D
  have hψ₂ : MemLp ψ 2 μ :=
    (hψcont.memLp_of_hasCompactSupport (μ := volume) hψc).restrict D
  have ha' :
      (∫ x, inner ℝ (a (i :: w) x) (φ x) ∂μ) =
        -(∫ x, inner ℝ (a w x) (ψ x) ∂μ) :=
    ha w i hw φ hφ hc hs
  have hb' :
      (∫ x, inner ℝ (b (i :: w) x) (φ x) ∂μ) =
        -(∫ x, inner ℝ (b w x) (ψ x) ∂μ) :=
    hb w i hw φ hφ hc hs
  change (∫ x, inner ℝ ((a (i :: w) + b (i :: w)) x) (φ x) ∂μ) =
    -(∫ x, inner ℝ ((a w + b w) x) (ψ x) ∂μ)
  rw [pairing_add_on_patch μ _ _ φ hφ₂,
      pairing_add_on_patch μ _ _ ψ hψ₂,
      ha', hb', neg_add]

/-- The rightmost index chooses the first derivative. Reversing the tail
back is essential because subsequent derivatives act by prefixing. -/
private theorem assemble_by_last_index
    (D : Set V)
    (p : ℕ → Lp C 2 ((volume : Measure V).restrict D))
    (z : Fin 4 → Fin 3 → ℕ → Slots D) :
    ∃ v : ℕ → Slots D,
      (∀ n, v n [] = p n) ∧
      ∀ n (w : List (Fin 4)) (j : Fin 4),
        v n (w ++ [j]) = z j 0 n w + z j 1 n w + z j 2 n w := by
  let readRev : ℕ → Slots D := fun n r =>
    match r with
    | [] => p n
    | j :: t =>
      z j 0 n t.reverse + z j 1 n t.reverse + z j 2 n t.reverse
  let v : ℕ → Slots D := fun n w => readRev n w.reverse
  refine ⟨v, ?_, ?_⟩
  · intro n
    rfl
  · intro n w j
    have hindex : (w ++ [j]).reverse = j :: w.reverse := by
      simp
    change readRev n (w ++ [j]).reverse = _
    rw [hindex]
    change z j 0 n w.reverse.reverse + z j 1 n w.reverse.reverse +
        z j 2 n w.reverse.reverse = _
    rw [List.reverse_reverse]

/-- At the empty word use the supplied integration by parts, whose left
side is written with the three representatives. At a nonempty word both
sides of the identity are read from the same row. -/
private theorem ordered_from_actual_rows
    (D : Set V) (d : ℕ)
    (p : Lp C 2 ((volume : Measure V).restrict D))
    (z : Fin 4 → Fin 3 → Slots D)
    (v : Slots D)
    (hv : v [] = p)
    (hsnoc : ∀ (w : List (Fin 4)) j,
      v (w ++ [j]) = z j 0 w + z j 1 w + z j 2 w)
    (hz : ∀ i q, OrderedWeakJets D d (z i q))
    (hibp : ∀ (i : Fin 4) (φ : V → C),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, inner ℝ (z i 0 [] x + z i 1 [] x + z i 2 [] x) (φ x)
          ∂((volume : Measure V).restrict D)) =
        -(∫ x, inner ℝ (p x) (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)))
          ∂((volume : Measure V).restrict D))) :
    OrderedWeakJets D (d + 1) v := by
  let μ := (volume : Measure V).restrict D
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro i _ φ hφ hc hs
    have hfirst : v [i] = z i 0 [] + z i 1 [] + z i 2 [] :=
      hsnoc [] i
    change (∫ x, inner ℝ (v [i] x) (φ x) ∂μ) =
      -(∫ x, inner ℝ (v [] x)
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) ∂μ)
    rw [hv, hfirst]
    refine Eq.trans ?_ (hibp i φ hφ hc hs)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (z i 0 [] + z i 1 []) (z i 2 []),
      Lp.coeFn_add (z i 0 []) (z i 1 [])] with x hx hy
    simp only [hx, Pi.add_apply, hy]
  | append_singleton w j _ =>
    intro i hl φ hφ hc hs
    have hw : w.length < d := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      exact Nat.lt_of_succ_lt_succ hl
    have h01 : OrderedWeakJets D d (fun u => z j 0 u + z j 1 u) :=
      add_ordered_rows D d (z j 0) (z j 1) (hz j 0) (hz j 1)
    have h012 : OrderedWeakJets D d
        (fun u => z j 0 u + z j 1 u + z j 2 u) :=
      add_ordered_rows D d (fun u => z j 0 u + z j 1 u) (z j 2)
        h01 (hz j 2)
    have hnext : v (i :: (w ++ [j])) =
        z j 0 (i :: w) + z j 1 (i :: w) + z j 2 (i :: w) :=
      hsnoc (i :: w) j
    rw [hnext, hsnoc w j]
    exact h012 w i hw φ hφ hc hs

/-- The last letter consumes exactly one unit of order. Each Cauchy
estimate is taken at the same prefix and along the original sequence. -/
private theorem cauchy_from_actual_rows
    (D : Set V) (d : ℕ)
    (p : ℕ → Lp C 2 ((volume : Measure V).restrict D))
    (z : Fin 4 → Fin 3 → ℕ → Slots D)
    (v : ℕ → Slots D)
    (hv : ∀ n, v n [] = p n)
    (hsnoc : ∀ n (w : List (Fin 4)) j,
      v n (w ++ [j]) = z j 0 n w + z j 1 n w + z j 2 n w)
    (hp : CauchySeq p)
    (hz : ∀ i q (w : List (Fin 4)), w.length ≤ d →
      CauchySeq (fun n => z i q n w)) :
    ∀ l : List (Fin 4), l.length ≤ d + 1 → CauchySeq (fun n => v n l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    have he : (fun n => v n []) = p := funext hv
    rw [he]
    exact hp
  | append_singleton w j _ =>
    intro hl
    have hw : w.length ≤ d := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      exact Nat.le_of_succ_le_succ hl
    have he : (fun n => v n (w ++ [j])) =
        (fun n => z j 0 n w + z j 1 n w + z j 2 n w) :=
      funext (fun n => hsnoc n w j)
    rw [he]
    have h0 := hz j 0 w hw
    have h1 := hz j 1 w hw
    have h2 := hz j 2 w hw
    exact (h0.add h1).add h2

theorem all_actual_three_term_first_derivatives_assemble_one_more_strong_ordered_weak_color_jet :
  ∀ (D : Set V) (d : ℕ),
    let muD := (volume : Measure V).restrict D
    ∀ (p : ℕ → Lp C 2 muD) (z : Fin 4 → Fin 3 → ℕ → Slots D),
    CauchySeq p →
    (∀ i q n, OrderedWeakJets D d (z i q n)) →
    (∀ i q (l : List (Fin 4)), l.length ≤ d → CauchySeq (fun n => z i q n l)) →
    (∀ (i : Fin 4) (n : ℕ) (φ : V → C),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, inner ℝ (z i 0 n [] x + z i 1 n [] x + z i 2 n [] x) (φ x) ∂muD) =
        -(∫ x, inner ℝ (p n x) (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) ∂muD)) →
    ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D (d+1) (v n) ∧ v n [] = p n) ∧
      ∀ l : List (Fin 4), l.length ≤ d+1 → CauchySeq (fun n => v n l) := by
  intro D d μ p z hp hz hc hibp
  obtain ⟨v, hv, hsnoc⟩ := assemble_by_last_index D p z
  refine ⟨v, ?_, ?_⟩
  · intro n
    refine ⟨?_, hv n⟩
    let rows : Fin 4 → Fin 3 → Slots D := fun i q => z i q n
    have hrows : ∀ i q, OrderedWeakJets D d (rows i q) :=
      fun i q => hz i q n
    have hfirst :
        ∀ (i : Fin 4) (φ : V → C),
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
          (∫ x, inner ℝ (rows i 0 [] x + rows i 1 [] x + rows i 2 [] x)
              (φ x) ∂μ) =
            -(∫ x, inner ℝ (p n x)
              (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) ∂μ) :=
      fun i => hibp i n
    exact ordered_from_actual_rows D d (p n) rows (v n)
      (hv n) (hsnoc n) hrows hfirst
  · exact cauchy_from_actual_rows D d p z v hv hsnoc hp hc

end KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows
