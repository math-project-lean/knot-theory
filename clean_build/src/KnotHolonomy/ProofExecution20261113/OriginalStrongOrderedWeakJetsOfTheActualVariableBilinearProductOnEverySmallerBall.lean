import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows
import KnotHolonomy.ProofExecution20261113.OriginalAllAvailableOrderedColorDerivativesObeyTheLocalVariableBilinearWeakIdentity
import KnotHolonomy.ProofExecution20261113.OriginalStrongWeakColorWordsKeepEveryAdmissibleVariableBilinearProductInTheInterior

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
open OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows OriginalAllAvailableOrderedColorDerivativesObeyTheLocalVariableBilinearWeakIdentity OriginalStrongWeakColorWordsKeepEveryAdmissibleVariableBilinearProductInTheInterior
set_option maxHeartbeats 265000000
set_option maxRecDepth 65500

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall

/-- Restrict a product read from a compact set to the smaller open ball.
The map is fixed in n, so no choices of representatives or subsequences
are needed to preserve the strong Cauchy property. -/
private theorem restrict_product_read
    (K D : Set V) (hDK : D ⊆ K)
    (f : ℕ → V → C)
    (h : ∃ u : ℕ → Lp C 2 ((volume : Measure V).restrict K),
      CauchySeq u ∧ ∀ n, (fun x => u n x) =ᵐ[(volume : Measure V).restrict K] f n) :
    ∃ p : ℕ → Lp C 2 ((volume : Measure V).restrict D),
      CauchySeq p ∧ ∀ n, (fun x => p n x) =ᵐ[(volume : Measure V).restrict D] f n := by
  obtain ⟨u, hu, hread⟩ := h
  let A := physicalRestriction K D hDK
  refine ⟨fun n => A (u n), ?_, ?_⟩
  · exact A.uniformContinuous.comp_cauchySeq hu
  · intro n
    have hsmall : (fun x => u n x) =ᵐ[(volume : Measure V).restrict D] f n :=
      ae_mono (Measure.restrict_mono hDK le_rfl) (hread n)
    exact (same_physical_restriction_has_the_literal_read K D hDK (u n)).trans hsmall

/-- Move a compactly tested pairing from the large ball to the small one.
The replacement of the first argument is made only on the small ball.
There is no global integrability hypothesis on the pointwise product. -/
private theorem pairing_with_local_read
    (O D : Set V) (hDO : D ⊆ O)
    (g f ψ : V → C)
    (hg : g =ᵐ[(volume : Measure V).restrict D] f)
    (hs : tsupport ψ ⊆ D) :
    (∫ x in D, inner ℝ (g x) (ψ x)) =
      ∫ x in O, inner ℝ (f x) (ψ x) := by
  have hfull (P : Set V) (hDP : D ⊆ P) :
      (∫ x in P, inner ℝ (f x) (ψ x)) =
        ∫ x, inner ℝ (f x) (ψ x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hDP (hs h)))
    rw [hzero, inner_zero_right]
  calc
    _ = ∫ x in D, inner ℝ (f x) (ψ x) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      exact congrArg (fun y : C => inner ℝ y (ψ x)) hx
    _ = _ := (hfull D (Subset.refl D)).trans (hfull O hDO).symm

/-- Use the actual distributional product rule on the large ball. The
smooth extension to U supplies continuity of both coefficients up to its
boundary. Each test in D is also a test in O. -/
private theorem actual_three_row_identity
    (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hchart : Metric.closedBall x₀ R ⊆
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (D : Set V) (hDO : D ⊆ Metric.ball x₀ R)
    (U : Set V) (hU : IsOpen U) (hOU : closure (Metric.ball x₀ R) ⊆ U)
    (k : ℕ) (a b : Slots (Metric.ball x₀ R))
    (ha : OrderedWeakJets (Metric.ball x₀ R) k a)
    (hb : OrderedWeakJets (Metric.ball x₀ R) k b)
    (l s : List (Fin 4)) (hl : l.length < k) (hs : s.length < k)
    (i : Fin 4)
    (T : V → C →L[ℝ] C →L[ℝ] C) (hT : ContDiffOn ℝ ∞ T U)
    (p z₀ z₁ z₂ : V → C)
    (hp : p =ᵐ[(volume : Measure V).restrict D]
      fun x => T x (a l x) (b s x))
    (h₀ : z₀ =ᵐ[(volume : Measure V).restrict D]
      fun x => fderiv ℝ T x (EuclideanSpace.single i (1 : ℝ)) (a l x) (b s x))
    (h₁ : z₁ =ᵐ[(volume : Measure V).restrict D]
      fun x => T x (a (i :: l) x) (b s x))
    (h₂ : z₂ =ᵐ[(volume : Measure V).restrict D]
      fun x => T x (a l x) (b (i :: s) x))
    (φ : V → C) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ D) :
    (∫ x in D, inner ℝ (z₀ x + z₁ x + z₂ x) (φ x)) =
      -(∫ x in D, inner ℝ (p x)
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)))) := by
  let O := Metric.ball x₀ R
  let e := EuclideanSpace.single i (1 : ℝ)
  let dT := fun x => fderiv ℝ T x e
  let ψ := fun x => fderiv ℝ φ x e
  have hdT : ContDiffOn ℝ ∞ dT U :=
    (hT.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hTO : ContDiffOn ℝ ∞ T O :=
    hT.mono (subset_closure.trans hOU)
  have hTc : ContinuousOn T (closure O) := hT.continuousOn.mono hOU
  have hdTc : ContinuousOn dT (closure O) := hdT.continuousOn.mono hOU
  let F : V → C := fun x => T x (a l x) (b s x)
  let G : V → C := fun x =>
    dT x (a l x) (b s x) +
      T x (a (i :: l) x) (b s x) +
      T x (a l x) (b (i :: s) x)
  have hbig :
      (∫ x in O, inner ℝ (G x) (φ x)) =
        -(∫ x in O, inner ℝ (F x) (ψ x)) :=
    the_actual_bilinear_product_of_any_two_available_weak_color_words_has_the_ordered_distributional_derivative
      x₀ R hR hchart i T hTO hTc hdTc k k a b ha hb l s hl hs
      φ hφ hc (hsupp.trans hDO)
  have hG : (fun x => z₀ x + z₁ x + z₂ x) =ᵐ[(volume : Measure V).restrict D] G := by
    filter_upwards [h₀, h₁, h₂] with x hx₀ hx₁ hx₂
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hx₀ hx₁) hx₂
  have hψ : tsupport ψ ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ e).trans hsupp
  calc
    _ = ∫ x in O, inner ℝ (G x) (φ x) :=
      pairing_with_local_read O D hDO _ G φ hG hsupp
    _ = -(∫ x in O, inner ℝ (F x) (ψ x)) := hbig
    _ = _ := congrArg Neg.neg (pairing_with_local_read O D hDO p F ψ hp hψ).symm

/-- Induct simultaneously over the unused order of the two words.
The compact product estimate at order zero is supplied for all pairs,
including those whose entire budget is already used. No radius is lost
when passing from one derivative to the next. -/
private theorem all_remaining_orders
    (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hchart : Metric.closedBall x₀ R ⊆
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (D : Set V) (hDO : D ⊆ Metric.ball x₀ R)
    (U : Set V) (hU : IsOpen U) (hOU : closure (Metric.ball x₀ R) ⊆ U)
    (k : ℕ) (a b : ℕ → Slots (Metric.ball x₀ R))
    (hw : ∀ n, OrderedWeakJets (Metric.ball x₀ R) k (a n) ∧
      OrderedWeakJets (Metric.ball x₀ R) k (b n))
    (hbase : ∀ (l s : List (Fin 4)), l.length + s.length ≤ k →
      ∀ (T : V → C →L[ℝ] C →L[ℝ] C), ContDiffOn ℝ ∞ T U →
      ∃ p : ℕ → Lp C 2 ((volume : Measure V).restrict D),
        CauchySeq p ∧ ∀ n,
          (fun x => p n x) =ᵐ[(volume : Measure V).restrict D]
            fun x => T x (a n l x) (b n s x)) :
    ∀ (d : ℕ) (l s : List (Fin 4)), l.length + s.length + d ≤ k →
      ∀ (T : V → C →L[ℝ] C →L[ℝ] C), ContDiffOn ℝ ∞ T U →
      ∃ v : ℕ → Slots D,
        (∀ n, OrderedWeakJets D d (v n) ∧
          (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict D]
            fun x => T x (a n l x) (b n s x)) ∧
        ∀ w : List (Fin 4), w.length ≤ d → CauchySeq (fun n => v n w) := by
  classical
  let μ := (volume : Measure V).restrict D
  intro d
  induction d with
  | zero =>
    intro l s hlen T hT
    obtain ⟨p, hp, hread⟩ := hbase l s (by omega) T hT
    let v : ℕ → Slots D := fun n _ => p n
    refine ⟨v, ?_, ?_⟩
    · intro n
      refine ⟨?_, hread n⟩
      intro w i hw0
      exact (Nat.not_lt_zero _ hw0).elim
    · intro w _
      exact hp
  | succ d ih =>
    intro l s hlen T hT
    have hls : l.length + s.length ≤ k := by omega
    have hl : l.length < k := by omega
    have hs : s.length < k := by omega
    obtain ⟨p, hp, hread⟩ := hbase l s hls T hT
    let dT := fun (i : Fin 4) (x : V) =>
      fderiv ℝ T x (EuclideanSpace.single i (1 : ℝ))
    have hdT (i : Fin 4) : ContDiffOn ℝ ∞ (dT i) U :=
      (hT.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

    -- Fix i before picking the three sequences. All tests below read
    -- these same sequences, independently of the test and of the word.
    have rows (i : Fin 4) :
        ∃ z : Fin 3 → ℕ → Slots D,
          (∀ q n, OrderedWeakJets D d (z q n)) ∧
          (∀ q (w : List (Fin 4)), w.length ≤ d → CauchySeq (fun n => z q n w)) ∧
          ∀ n,
            ((fun x => z 0 n [] x) =ᵐ[μ]
              fun x => dT i x (a n l x) (b n s x)) ∧
            ((fun x => z 1 n [] x) =ᵐ[μ]
              fun x => T x (a n (i :: l) x) (b n s x)) ∧
            ((fun x => z 2 n [] x) =ᵐ[μ]
              fun x => T x (a n l x) (b n (i :: s) x)) := by
      have hcoef : l.length + s.length + d ≤ k := by omega
      have hleft : (i :: l).length + s.length + d ≤ k := by
        rw [List.length_cons]
        omega
      have hright : l.length + (i :: s).length + d ≤ k := by
        rw [List.length_cons]
        omega
      obtain ⟨v₀, hv₀, hc₀⟩ := ih l s hcoef (dT i) (hdT i)
      obtain ⟨v₁, hv₁, hc₁⟩ := ih (i :: l) s hleft T hT
      obtain ⟨v₂, hv₂, hc₂⟩ := ih l (i :: s) hright T hT
      let z : Fin 3 → ℕ → Slots D := fun q =>
        if q = 0 then v₀ else if q = 1 then v₁ else v₂
      have he₀ : z 0 = v₀ := by simp [z]
      have he₁ : z 1 = v₁ := by simp [z]
      have he₂ : z 2 = v₂ := by simp [z]
      have hcases (q : Fin 3) : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      refine ⟨z, ?_, ?_, ?_⟩
      · intro q n
        rcases hcases q with rfl | rfl | rfl
        · rw [he₀]
          exact (hv₀ n).1
        · rw [he₁]
          exact (hv₁ n).1
        · rw [he₂]
          exact (hv₂ n).1
      · intro q w hw'
        rcases hcases q with rfl | rfl | rfl
        · rw [he₀]
          exact hc₀ w hw'
        · rw [he₁]
          exact hc₁ w hw'
        · rw [he₂]
          exact hc₂ w hw'
      · intro n
        rw [he₀, he₁, he₂]
        exact ⟨(hv₀ n).2, (hv₁ n).2, (hv₂ n).2⟩

    choose z hz hc hrows using rows
    have hibp (i : Fin 4) (n : ℕ) (φ : V → C)
        (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
        (hsupp : tsupport φ ⊆ D) :
        (∫ x, inner ℝ (z i 0 n [] x + z i 1 n [] x + z i 2 n [] x)
          (φ x) ∂μ) =
          -(∫ x, inner ℝ (p n x)
            (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) ∂μ) := by
      obtain ⟨h₀, h₁, h₂⟩ := hrows i n
      exact actual_three_row_identity x₀ R hR hchart D hDO U hU hOU
        k (a n) (b n) (hw n).1 (hw n).2 l s hl hs i T hT
        (fun x => p n x) (fun x => z i 0 n [] x)
        (fun x => z i 1 n [] x) (fun x => z i 2 n [] x)
        (hread n) h₀ h₁ h₂ φ hφ hcomp hsupp
    obtain ⟨v, hv, hstrong⟩ :=
      all_actual_three_term_first_derivatives_assemble_one_more_strong_ordered_weak_color_jet
        D d p z hp hz hc hibp
    refine ⟨v, ?_, hstrong⟩
    intro n
    refine ⟨(hv n).1, ?_⟩
    rw [(hv n).2]
    exact hread n

theorem smooth_variable_bilinear_products_preserve_the_full_actual_order_of_bounded_strong_color_jets_in_the_interior :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (k : ℕ) (a b : ℕ → Slots O),
    (∀ n, OrderedWeakJets O k (a n) ∧ OrderedWeakJets O k (b n)) →
    (∀ l : List (Fin 4), l.length ≤ k →
      CauchySeq (fun n => a n l) ∧ CauchySeq (fun n => b n l)) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂muO,
       (∀ n, ‖a n [] x‖ ≤ D ∧ ‖b n [] x‖ ≤ D) ∧
       CauchySeq (fun n => a n [] x) ∧ CauchySeq (fun n => b n [] x)) →
    ∀ (U : Set V), IsOpen U → closure O ⊆ U →
    ∀ (T : V → C →L[ℝ] C →L[ℝ] C), ContDiffOn ℝ ∞ T U →
    ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D k (v n) ∧
      ((fun x => v n [] x) =ᵐ[muD] fun x => T x (a n [] x) (b n [] x))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l) := by
  intro x₀ R hR hchart hunit O μO r _hr hrR D μD k a b hw hc hbounded U hU hOU T hT
  let K := Metric.closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall x₀ r
  have hDK : D ⊆ K := Metric.ball_subset_closedBall
  have hKO : K ⊆ O := Metric.closedBall_subset_ball hrR
  have hDO : D ⊆ O := hDK.trans hKO
  have hKU : K ⊆ U := hKO.trans (subset_closure.trans hOU)

  -- The estimate is needed for derivatives of the coefficient as well
  -- as for T. Its two input sequences and the compact set stay fixed.
  have hbase (l s : List (Fin 4)) (hlen : l.length + s.length ≤ k)
      (B : V → C →L[ℝ] C →L[ℝ] C) (hB : ContDiffOn ℝ ∞ B U) :
      ∃ p : ℕ → Lp C 2 μD,
        CauchySeq p ∧ ∀ n, (fun x => p n x) =ᵐ[μD]
          fun x => B x (a n l x) (b n s x) := by
    have hBK : ContinuousOn B K := hB.continuousOn.mono hKU
    have hcompact :
        ∃ u : ℕ → Lp C 2 ((volume : Measure V).restrict K),
          CauchySeq u ∧ ∀ n,
            (fun x => u n x) =ᵐ[(volume : Measure V).restrict K]
              fun x => B x (a n l x) (b n s x) :=
      all_bilinear_color_products_of_available_total_order_keep_their_actual_strong_interior_limits
        x₀ R hR hchart hunit K hK hKO k a b hw hc hbounded B hBK l s hlen
    exact restrict_product_read K D hDK
      (fun n x => B x (a n l x) (b n s x)) hcompact

  have hbudget : ([] : List (Fin 4)).length + ([] : List (Fin 4)).length + k ≤ k := by
    simp
  exact all_remaining_orders x₀ R hR hchart D hDO U hU hOU k a b hw
    hbase k [] [] hbudget T hT

end KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall
