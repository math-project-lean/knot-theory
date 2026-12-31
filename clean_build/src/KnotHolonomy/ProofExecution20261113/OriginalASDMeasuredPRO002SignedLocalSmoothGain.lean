import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryActualBootstrap

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain

open private BodyE BodyF BodyM BodyH BodyT FirstGraph FirstSpace firstRead firstDeriv
  wordGraph wordRead wordGraph_mem wordRead_value WordSpace Words emptyWord wordFrequency
  bodyFc_apply bodyLattice bodyDifferential bodyFormalAdjoint wordFirst wordFirst_read
  prependWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private periodized_primal_row local_row_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
open private periodicDifferential_value periodicDifferential_integration_by_parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private bounded_mul_on_window from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
open private Slots Weak flat Supported jetSize weak_support from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
open private CompactGain weak_eq_of_zero_eq sqrt_norm_graph sqrt_norm_periodize
  nested_primal_gain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
open private body_transports periodic_to_body_step haarBox boxRead toTorus coefficient multiplier
  indexWord word_of_index word_length index_of_word word_injective wordProduct word_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Restrict every slot of the same completed Fourier graph. This direction
uses the actual Fourier identities and the actual Haar coordinate read,
and needs no support condition on the graph element. -/
private theorem restrict_original_graph
    (O : Set BodyE) (hO : IsOpen O)
    (hBox : O ⊆ {z : BodyE | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (R : BodyH →L[ℝ] Lp BodyF 2 (flat O))
    (hR : ∀ f : BodyH, (fun z => R f z) =ᵐ[flat O] fun z => f (toTorus z))
    (hQ : Measure.QuasiMeasurePreserving toTorus (flat O) (volume : Measure BodyT)) :
    ∀ (r : ℕ) (u : wordGraph r),
      ∃ jets : Slots O,
        Weak O r jets ∧ jets [] = R (wordRead r u) ∧
        ∀ (w : List (Fin 4)) (hw : w.length ≤ r),
          jets w = R ((u : WordSpace r).ofLp (indexWord r w hw)) := by
  classical
  have hOB : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hBox hx j)
  have hReader := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  intro r u
  let slots (word : List (Fin 4)) : BodyH :=
    if hw : word.length ≤ r then (u : WordSpace r).ofLp (indexWord r word hw) else 0
  let jets (word : List (Fin 4)) : Lp BodyF 2 (flat O) := R (slots word)
  have hMult (word : List (Fin 4)) (hw : word.length ≤ r)
      (s : Fin 3 × Fin 4) (k : Fin 4 → ℤ) :
      coefficient (slots word) s k = wordProduct word k *
        coefficient ((u : WordSpace r).ofLp (emptyWord r)) s k := by
    let a := indexWord r word hw
    have h := (wordGraph_mem r (u : WordSpace r)).mp u.property a s k
    simp only [bodyFc_apply] at h
    change coefficient ((u : WordSpace r).ofLp a) s k =
      (∏ j : Fin a.1.val, multiplier (a.2 j) k) *
        coefficient ((u : WordSpace r).ofLp (emptyWord r)) s k at h
    rw [←word_product a k,show List.ofFn a.2 = word from word_of_index word hw] at h
    simpa only [slots,dite_eq_left hw] using h
  have hStep (word : List (Fin 4)) (i : Fin 4) (hw : word.length < r)
      (s : Fin 3 × Fin 4) (k : Fin 4 → ℤ) :
      coefficient (slots (i::word)) s k = multiplier i k * coefficient (slots word) s k := by
    rw [hMult (i::word) (Nat.succ_le_of_lt hw),hMult word hw.le]
    simp only [wordProduct,List.map_cons,List.prod_cons,mul_assoc]
  have hZero : slots [] = wordRead r u := by
    have hIndex : indexWord r [] (Nat.zero_le r) = emptyWord r :=
      word_injective r (by simp only [word_of_index,emptyWord,List.ofFn_zero])
    simp only [slots,dite_eq_left (Nat.zero_le r),hIndex]
    rfl
  refine ⟨jets,?_,congrArg R hZero,?_⟩
  · intro word i hw v hv hc hs
    exact periodic_to_body_step hO.measurableSet hOB hReader hR hQ
      i (hStep word i hw) v hv hc hs
  · intro word hw
    change R (slots word) = _
    exact congrArg R (dif_pos hw)

/-- The actual signed periodic coefficients give every finite local weak
gain on the original nested cutoffs. The periodic graph, the physical
coefficient values, and the zero word all stay unchanged. -/
theorem same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+bodyLattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖
      ≤ (1/16:ℝ))
    (O : Set BodyE) (hO : IsOpen O) (hCO : IsCompact (closure O))
    (hBox : O ⊆ {z : BodyE | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (K L : Set BodyE) (hK : IsCompact K) (hKO : K ⊆ O)
    (hL : IsCompact L) (hLK : L ⊆ interior K) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ (u forcing : Slots O),
      OrderedWeakJets O 1 u → OrderedWeakJets O r forcing →
      ((fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x)) =ᵐ[flat O]
        fun x => forcing [] x) →
      ∃ out : Slots O, OrderedWeakJets O (r+1) out ∧
        ((fun x => out [] x) =ᵐ[(flat O).restrict L] fun x => u [] x) ∧
        ∀ word : List (Fin 4), word.length ≤ r+1 →
          ‖out word‖ ≤ C * ((∑ a : Words 1, ‖u (List.ofFn a.2)‖) +
            ∑ a : Words r, ‖forcing (List.ofFn a.2)‖) := by
  classical
  let P := bodyDifferential A (fun j => (hA j).continuous) B hB.continuous
  let Pstar := bodyFormalAdjoint A hA B hB.continuous
  have hGain := same_actual_signed_primal_and_adjoint_gain_every_finite_periodic_order
    epsilon hSign A hA hAp B hB hBp hSmall
  have hPair := periodicDifferential_integration_by_parts A hA hAp B hB.continuous
  have hRead := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  have hReader := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  have hOB : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hBox hx j)
  have hGraph : ∀ r z, z ∈ wordGraph r ↔
      ∀ (a : Words r) (i : Fin 3 × Fin 4) (k : Fin 4 → ℤ),
        coefficient (z.ofLp a) i k =
          (∏ j : Fin a.1.val, multiplier (a.2 j) k) *
            coefficient (z.ofLp (emptyWord r)) i k := by
    intro r z
    simpa only [bodyFc_apply,wordFrequency] using wordGraph_mem r z
  obtain ⟨periodize,back,hPeriodize,hBack,hLeft,hNorm,hRight,hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReader wordGraph hGraph O hO hBox
  obtain ⟨_p0,R0,_hp0,hR0,_hL0,_hN0,_hRt0,_hPair0,hQ⟩ :=
    body_transports hO.measurableSet hOB hRead hReader
  have hRestrict := restrict_original_graph O hO hBox back hBack hQ
  choose Amap hAmap using fun j : Fin 4 =>
    bounded_mul_on_window (volume : Measure BodyE) hO hCO (subset_univ (closure O))
      (hA j).continuous.continuousOn
  obtain ⟨Bmap,hBmap⟩ :=
    bounded_mul_on_window (volume : Measure BodyE) hO hCO (subset_univ (closure O))
      hB.continuous.continuousOn
  let Q : Slots O → Lp BodyF 2 (flat O) := fun u =>
    (∑ j : Fin 4, Amap j (u [j])) + Bmap (u [])
  have hQRow (u : Slots O) : (fun x => Q u x) =ᵐ[flat O]
      fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x) :=
    local_row_ae Amap Bmap A B hAmap hBmap (fun j => u [j]) (u [])
  let scale : ℝ := (((2:ℝ)*Real.pi)^4)⁻¹
  have hScale : 0 < scale := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  have hCompactGain : CompactGain K Q (fun _ _ _ => True) := by
    intro n
    obtain ⟨c,hc,hG⟩ := hGain n
    let cost := (1+‖back‖) * (c * Real.sqrt scale)
    have hCost : 0 < cost := mul_pos (by positivity)
      (mul_pos hc (Real.sqrt_pos.2 hScale))
    refine ⟨cost,hCost,?_⟩
    intro u forcing hu huSupport hf hfSupport heq
    have huAll := weak_support hO hCO hK.isClosed hu huSupport
    obtain ⟨x,hxSlots,_⟩ := (hTransport 1 K hK hKO).1 u hu huAll
    obtain ⟨f,hfSlots,hfNorm⟩ := (hTransport n K hK hKO).1 forcing hf hfSupport
    let ux : FirstGraph := wordFirst 0 x
    have hxZero : firstRead ux = periodize (u []) := by
      rw [wordFirst_read,wordRead_value]
      simpa only [emptyWord,List.ofFn_zero] using hxSlots (emptyWord 1)
    have hxFirst (j : Fin 4) : firstDeriv j ux = periodize (u [j]) := by
      change (x : WordSpace 1).ofLp (prependWord 0 j (emptyWord 0)) = _
      simpa only [prependWord,emptyWord,List.ofFn_succ,List.ofFn_zero,Fin.cases_zero] using
        hxSlots (prependWord 0 j (emptyWord 0))
    have hPValue : (fun z => P ux z) =ᵐ[(volume : Measure BodyT)] fun z =>
        (∑ j : Fin 4, A j (boxRead z) (periodize (u [j]) z)) +
          B (boxRead z) (periodize (u []) z) := by
      have h := periodicDifferential_value A (fun j => (hA j).continuous) B hB.continuous ux
      change (fun z => P ux z) =ᵐ[(volume : Measure BodyT)] fun z =>
        (∑ j : Fin 4, A j (boxRead z) (firstDeriv j ux z)) +
          B (boxRead z) (firstRead ux z) at h
      simpa only [hxFirst,hxZero] using h
    have hP : P ux = periodize (Q u) :=
      periodized_primal_row hO.measurableSet hOB hRead periodize hPeriodize A A B B
        (fun _ _ => ⟨fun _ => rfl,rfl⟩) (fun j => u [j]) (u []) (Q u)
        (P ux) (hQRow u) hPValue
    have hfZero : wordRead n f = periodize (forcing []) := by
      rw [wordRead_value]
      simpa only [emptyWord,List.ofFn_zero] using hfSlots (emptyWord n)
    obtain ⟨z,hz,hzNorm⟩ := (hG (periodize (u [])) f).1 (by
      intro v
      rw [←hxZero,hfZero,←heq,←hP]
      exact (hPair ux v).symm)
    obtain ⟨out,hOut,hOutZero,hOutSlots⟩ := hRestrict (n+1) z
    have hZero : out [] = u [] := by
      rw [hOutZero,hz]
      exact DFunLike.congr_fun hLeft (u [])
    have hOld : Weak O 1 out := fun w i hw => hOut w i (by omega)
    have hFirst : ∀ j : Fin 4, out [j] = u [j] := fun j =>
      weak_eq_of_zero_eq hO hCO hOld hu hZero [j] (by simp)
    have hRow : Q out = forcing [] := by
      change (∑ j : Fin 4, Amap j (out [j])) + Bmap (out []) = _
      simpa only [hZero,hFirst] using heq
    refine ⟨out,hOut,hZero,hRow,
      weak_support hO hCO hK.isClosed hOut (hZero.symm ▸ huSupport),trivial,?_⟩
    have hfBound : ‖f‖ ≤ Real.sqrt scale * jetSize n forcing :=
      sqrt_norm_graph hScale.le hfNorm
    have huBound : ‖periodize (u [])‖ = Real.sqrt scale * ‖u []‖ :=
      sqrt_norm_periodize hScale.le periodize hNorm (u [])
    have hBudget : 0 ≤ ‖u []‖ + jetSize n forcing := by
      apply add_nonneg (norm_nonneg _)
      exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hzBound : ‖z‖ ≤ c * Real.sqrt scale * (‖u []‖+jetSize n forcing) := by
      calc
        _ ≤ c * (‖f‖+‖periodize (u [])‖) := hzNorm
        _ ≤ c * (Real.sqrt scale * jetSize n forcing + Real.sqrt scale * ‖u []‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hfBound huBound.le) hc.le
        _ = _ := by ring
    intro word hw
    calc
      ‖out word‖ = ‖back ((z : WordSpace (n+1)).ofLp (indexWord (n+1) word hw))‖ :=
        congrArg norm (hOutSlots word hw)
      _ ≤ ‖back‖ * ‖(z : WordSpace (n+1)).ofLp (indexWord (n+1) word hw)‖ := back.le_opNorm _
      _ ≤ ‖back‖ * ‖z‖ := mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le (p := 2) (z : WordSpace (n+1)) _) (norm_nonneg _)
      _ ≤ ‖back‖ * (c * Real.sqrt scale * (‖u []‖+jetSize n forcing)) :=
        mul_le_mul_of_nonneg_left hzBound (norm_nonneg _)
      _ ≤ cost * (‖u []‖+jetSize n forcing) := by
        dsimp only [cost]
        nlinarith [mul_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg scale)) hBudget]
  obtain ⟨C,hC,β,cut,comm,hβ,hβc,hβs,hβL,hcut,hcomm,hLocal⟩ :=
    nested_primal_gain hO hCO hK hKO A A B hA (fun _ _ _ => rfl)
      Amap Bmap hAmap hBmap (fun _ _ _ => True) hCompactGain L hL hLK r
  refine ⟨C,hC,?_⟩
  intro u forcing hu hf hRow
  have heq : Q u = forcing [] := Lp.ext ((hQRow u).trans hRow)
  obtain ⟨out,rhs,hOut,hRhs,hZero,hRhsZero,hEq,hOn,hSupport,hRhsSupport,hSame,hBound⟩ :=
    hLocal u forcing hu hf heq
  exact ⟨out,hOut,hOn,hBound⟩

open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra hiding Slots
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryConnectionWeakProduct hiding Slots
open OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
open private lp_sum_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame

/-- The literal rough connection products are subtracted at the current
order before the same signed smooth-reference gain is applied. The sign,
forcing and current original weak words are retained. -/
theorem same_actual_signed_rough_row_raises_the_current_weak_order
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+bodyLattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖
      ≤ (1/16:ℝ))
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (U : Set BodyE) (hU : IsOpen U) (t : BodyE → ℝ) (ht : ContDiffOn ℝ ∞ t U)
    (x0 : BodyE) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hRU : Metric.closedBall x0 R ⊆ U)
    (hBox : Metric.closedBall x0 R ⊆
      {z : BodyE | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (s k : ℕ) (hs : 4 ≤ s) (hk : 1 ≤ k) (hks : k < s)
    (a u forcing : Slots (Metric.ball x0 R))
    (ha : OrderedWeakJets (Metric.ball x0 R) s a)
    (hu : OrderedWeakJets (Metric.ball x0 R) k u)
    (hf : OrderedWeakJets (Metric.ball x0 R) k forcing)
    (hRow : (fun x => forcing [] x) =ᵐ[flat (Metric.ball x0 R)] fun x =>
      (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x) +
        ∑ j : Fin 4, t x • A j x (connectionAction κ j (a [] x) (u [] x)))
    (K L : Set BodyE) (hK : IsCompact K) (hKO : K ⊆ Metric.ball x0 r)
    (hL : IsCompact L) (hLK : L ⊆ interior K) :
    ∃ out : Slots (Metric.ball x0 r),
      OrderedWeakJets (Metric.ball x0 r) (k+1) out ∧
        ((fun x => out [] x) =ᵐ[(flat (Metric.ball x0 r)).restrict L]
          fun x => u [] x) := by
  classical
  let O := Metric.ball x0 r
  let Olarge := Metric.ball x0 R
  have hSub : O ⊆ Olarge := Metric.ball_subset_ball hrR.le
  have hCO : IsCompact (closure O) := by
    change IsCompact (closure (Metric.ball x0 r))
    rw [closure_ball x0 hr.ne']
    exact isCompact_closedBall x0 r
  let us : Slots O := fun word => physicalRestriction Olarge O hSub (u word)
  let fs : Slots O := fun word => physicalRestriction Olarge O hSub (forcing word)
  have hus : OrderedWeakJets O k us :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch Olarge O hSub k u hu
  have hfs : OrderedWeakJets O k fs :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch Olarge O hSub k forcing hf
  have huZero : (fun x => us [] x) =ᵐ[flat O] fun x => u [] x :=
    same_physical_restriction_has_the_literal_read Olarge O hSub (u [])
  have hfZero : (fun x => fs [] x) =ᵐ[flat O] fun x => forcing [] x :=
    same_physical_restriction_has_the_literal_read Olarge O hSub (forcing [])
  have huFirst : ∀ᵐ x ∂flat O, ∀ j : Fin 4, us [j] x = u [j] x :=
    eventually_all.2 fun j => same_physical_restriction_has_the_literal_read Olarge O hSub (u [j])
  have hEach (j : Fin 4) : ∃ product : Slots O,
      OrderedWeakJets O k product ∧
        ((fun x => product [] x) =ᵐ[flat O] fun x =>
          t x • A j x (connectionAction κ j (a [] x) (u [] x))) := by
    exact same_original_twelve_coordinate_connection_product_retains_the_current_weak_order
      κ j x0 R r hr hrR hBox U hU hRU (fun x => t x • A j x)
        (ht.smul (hA j).contDiffOn) s k hs hks a u ha hu
  choose product hProduct hProductZero using hEach
  let products : Slots O := fun word => ∑ j : Fin 4, product j word
  have hProducts : OrderedWeakJets O k products :=
    same_finite_sum_of_original_twelve_coordinate_weak_jets O hCO k product hProduct
  let rhs : Slots O := fun word => fs word-products word
  have hRhs : OrderedWeakJets O k rhs :=
    same_original_physical_weak_jets_subtract_at_the_current_order O hCO k fs products hfs hProducts
  have hAll : ∀ᵐ x ∂flat O, ∀ j : Fin 4,
      product j [] x = t x • A j x (connectionAction κ j (a [] x) (u [] x)) :=
    eventually_all.2 hProductZero
  have hMeasure : flat O ≤ flat Olarge := Measure.restrict_mono hSub le_rfl
  have hReference : (fun x => (∑ j : Fin 4, A j x (us [j] x)) + B x (us [] x))
      =ᵐ[flat O] fun x => rhs [] x := by
    filter_upwards [ae_mono hMeasure hRow,huZero,hfZero,huFirst,hAll,
      lp_sum_ae Finset.univ (fun j : Fin 4 => product j []),
      Lp.coeFn_sub (fs []) (products [])] with x hrow hu0 hf0 hu1 hp hsum hsub
    change (fs []-products []) x = fs [] x-products [] x at hsub
    change _ = (fs []-products []) x
    rw [hsub,hf0,hu0]
    have hpSum : products [] x =
        ∑ j : Fin 4, t x • A j x (connectionAction κ j (a [] x) (u [] x)) := by
      change (∑ j : Fin 4, product j []) x = _
      rw [hsum]
      simp only [hp]
    simp only [hu1]
    rw [hrow,hpSum,add_sub_cancel_right]
  have hOBox : O ⊆ {z : BodyE | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} :=
    hSub.trans (Metric.ball_subset_closedBall.trans hBox)
  obtain ⟨C,hC,hLocal⟩ :=
    same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order
      epsilon hSign A hA hAp B hB hBp hSmall O Metric.isOpen_ball hCO hOBox
        K L hK hKO hL hLK k
  obtain ⟨out,hOut,hZero,hBound⟩ := hLocal us rhs
    (same_original_ordered_weak_jets_restrict_in_order O 1 k hk us hus) hRhs hReference
  exact ⟨out,hOut,hZero.trans (ae_mono Measure.restrict_le_self huZero)⟩

/-- The actual signed rough equation raises the order on an entire smaller
ball and preserves every currently available word of the original vector.
This is the one-step local input for iteration in the original native order. -/
theorem same_actual_signed_rough_row_raises_order_on_the_entire_smaller_ball
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+bodyLattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖
      ≤ (1/16:ℝ))
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (U : Set BodyE) (hU : IsOpen U) (t : BodyE → ℝ) (ht : ContDiffOn ℝ ∞ t U)
    (x0 : BodyE) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hRU : Metric.closedBall x0 R ⊆ U)
    (hBox : Metric.closedBall x0 R ⊆
      {z : BodyE | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (s k : ℕ) (hs : 4 ≤ s) (hk : 1 ≤ k) (hks : k < s)
    (a u forcing : Slots (Metric.ball x0 R))
    (ha : OrderedWeakJets (Metric.ball x0 R) s a)
    (hu : OrderedWeakJets (Metric.ball x0 R) k u)
    (hf : OrderedWeakJets (Metric.ball x0 R) k forcing)
    (hRow : (fun x => forcing [] x) =ᵐ[flat (Metric.ball x0 R)] fun x =>
      (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x) +
        ∑ j : Fin 4, t x • A j x (connectionAction κ j (a [] x) (u [] x))) :
    ∃ out : Slots (Metric.ball x0 r),
      OrderedWeakJets (Metric.ball x0 r) (k+1) out ∧
        ∀ word : List (Fin 4), word.length ≤ k →
          (fun x => out word x) =ᵐ[flat (Metric.ball x0 r)] fun x => u word x := by
  classical
  let r1 := (r+R)/2
  let r2 := (r+r1)/2
  have hr1 : r < r1 := by dsimp [r1]; linarith
  have hr1R : r1 < R := by dsimp [r1]; linarith
  have hr2 : r < r2 := by dsimp [r2]; linarith
  have hr21 : r2 < r1 := by dsimp [r2]; linarith
  have hr1pos : 0 < r1 := hr.trans hr1
  have hr2pos : 0 < r2 := hr.trans hr2
  have hK : Metric.closedBall x0 r2 ⊆ Metric.ball x0 r1 :=
    Metric.closedBall_subset_ball hr21
  have hL : Metric.closedBall x0 r ⊆ interior (Metric.closedBall x0 r2) := by
    rw [interior_closedBall x0 hr2pos.ne']
    exact Metric.closedBall_subset_ball hr2
  obtain ⟨out1,hOut1,hZero1⟩ :=
    same_actual_signed_rough_row_raises_the_current_weak_order
      epsilon hSign A hA hAp B hB hBp hSmall κ U hU t ht
        x0 R r1 hr1pos hr1R hRU hBox s k hs hk hks a u forcing ha hu hf hRow
          (Metric.closedBall x0 r2) (Metric.closedBall x0 r)
          (isCompact_closedBall x0 r2) hK (isCompact_closedBall x0 r) hL
  have hSub : Metric.ball x0 r ⊆ Metric.ball x0 r1 := Metric.ball_subset_ball hr1.le
  have hOriginal : Metric.ball x0 r ⊆ Metric.ball x0 R := Metric.ball_subset_ball hrR.le
  let out : Slots (Metric.ball x0 r) := fun word =>
    physicalRestriction (Metric.ball x0 r1) (Metric.ball x0 r) hSub (out1 word)
  let old : Slots (Metric.ball x0 r) := fun word =>
    physicalRestriction (Metric.ball x0 R) (Metric.ball x0 r) hOriginal (u word)
  have hOut : OrderedWeakJets (Metric.ball x0 r) (k+1) out :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      (Metric.ball x0 r1) (Metric.ball x0 r) hSub (k+1) out1 hOut1
  have hOld : OrderedWeakJets (Metric.ball x0 r) k old :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      (Metric.ball x0 R) (Metric.ball x0 r) hOriginal k u hu
  have hMeasure : flat (Metric.ball x0 r) ≤
      (flat (Metric.ball x0 r1)).restrict (Metric.closedBall x0 r) := by
    dsimp only [flat]
    rw [Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet]
    have hSet : Metric.ball x0 r ⊆ Metric.closedBall x0 r ∩ Metric.ball x0 r1 :=
      fun x hx => ⟨Metric.ball_subset_closedBall hx,hSub hx⟩
    exact Measure.restrict_mono hSet le_rfl
  have hZero : out [] = old [] := by
    apply Lp.ext
    filter_upwards [same_physical_restriction_has_the_literal_read
      (Metric.ball x0 r1) (Metric.ball x0 r) hSub (out1 []),ae_mono hMeasure hZero1,
      same_physical_restriction_has_the_literal_read
        (Metric.ball x0 R) (Metric.ball x0 r) hOriginal (u [])] with x hnew hsame hold
    exact hnew.trans (hsame.trans hold.symm)
  have hCompact : IsCompact (closure (Metric.ball x0 r)) := by
    rw [closure_ball x0 hr.ne']
    exact isCompact_closedBall x0 r
  have hWords := same_original_zero_read_determines_every_available_physical_weak_word
    (Metric.ball x0 r) Metric.isOpen_ball hCompact k out old
      (same_original_ordered_weak_jets_restrict_in_order
        (Metric.ball x0 r) k (k+1) (Nat.le_succ k) out hOut) hOld hZero
  refine ⟨out,hOut,?_⟩
  intro word hw
  rw [hWords word hw]
  exact same_physical_restriction_has_the_literal_read
    (Metric.ball x0 R) (Metric.ball x0 r) hOriginal (u word)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain
