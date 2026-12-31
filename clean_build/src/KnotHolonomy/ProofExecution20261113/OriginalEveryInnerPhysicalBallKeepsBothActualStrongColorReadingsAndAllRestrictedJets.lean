import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots C physicalRestriction
  same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
  same_physical_restriction_has_the_literal_read same_physical_restriction_is_norm_nonincreasing
  same_original_physical_weak_jets_subtract_at_the_current_order)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt
  local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 180000000
open OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryInnerPhysicalBallKeepsBothActualStrongColorReadingsAndAllRestrictedJets

private theorem read_on_ball
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (K : Set E4) (hK : K ⊆ Metric.ball (0 : E4) 1)
    (x : E4) (R : ℝ) (hR : 0 < R) (hsub : Metric.closedBall x R ⊆ K)
    (k : ℕ)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j)))
    (v : ℕ → Slots (Metric.ball x R))
    (hv : ∀ n, OrderedWeakJets (Metric.ball x R) k (v n))
    (he : ∀ n, (fun z => v n [] z) =ᵐ[Flat (Metric.ball x R)] fun z =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        colorRead b p.1 (if hz : z ∈ K then W n p.2 ⟨z,hz⟩ else 0)) : C))
    (hc : ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l)) :
    let Z := fun j n (z : E4) => if hz : z ∈ K then W n j ⟨z,hz⟩ else 0
    (∀ j, StrongReadAt k x (Z j)) ∧
    (∀ j, StrongReadAt k x (fun n z => matrixRead (Z j n z))) ∧
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : V →L[ℝ] G),
      ∀ j, StrongReadAt k x (fun n z => L (Z j n z)) := by
  intro Z
  have hrep : ∀ n j, ∀ᵐ z ∂Flat K, ∀ hz : z ∈ K, W n j ⟨z,hz⟩ = Z j n z := by
    intro n j
    exact Eventually.of_forall fun z hz => by
      change W n j ⟨z,hz⟩ = (if h : z ∈ K then W n j ⟨z,h⟩ else 0)
      rw [dite_eq_left hz]
  have hread :=
    the_actual_bounded_continuous_coulomb_fields_and_every_continuous_read_keep_all_original_words
      b k x K (fun n j => Z j n) W w hrep hw R hR hsub hK v
      (fun n => ⟨hv n, he n⟩) hc
  refine ⟨hread.1, ?_, hread.2⟩
  obtain ⟨A, _, hA, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  intro j
  have ha := hread.2 A j
  simp only [hA] at ha
  exact ha

private theorem restricted_bounds
    {T O : Set E4} (h : O ⊆ T)
    (v : ℕ → Lp C 2 (Flat T)) (q : Lp C 2 (Flat T))
    (H : ℝ) (hH : 0 ≤ H)
    (ht : Tendsto v atTop (𝓝 q))
    (hq : ‖q‖ ≤ H) (hv : ∀ n, ‖v n‖ ≤ H) :
    let D := physicalRestriction T O h
    ‖D q‖ ≤ H ∧ (∀ n, ‖D (v n)‖ ≤ H) ∧
    ∀ γ : ℕ → ℕ, StrictMono γ →
      CauchySeq (fun n => D (v (γ n))) ∧
      Tendsto (fun n => D (v (γ n))) atTop (𝓝 (D q)) := by
  intro D
  have hd : ‖D‖ ≤ 1 := same_physical_restriction_is_norm_nonincreasing T O h
  have hb (u : Lp C 2 (Flat T)) (hu : ‖u‖ ≤ H) : ‖D u‖ ≤ H :=
    (D.le_opNorm_of_le (x := u) hu).trans ((mul_le_mul_of_nonneg_right hd hH).trans_eq (one_mul H))
  refine ⟨hb q hq, fun n => hb (v n) (hv n), ?_⟩
  intro γ hγ
  have hlim : Tendsto (fun n => D (v (γ n))) atTop (𝓝 (D q)) :=
    (D.continuous.tendsto q).comp (ht.comp hγ.tendsto_atTop)
  exact ⟨hlim.cauchySeq, hlim⟩

private theorem extended_values
    {K T : Set E4} (hT : IsOpen T) (hTK : T ⊆ K)
    (a : Fin 4 → E4 → V) (W : Fin 4 → (↥K →ᵇ V))
    (hW : ∀ j, ∀ᵐ z ∂Flat K, ∀ hz : z ∈ K, W j ⟨z,hz⟩ = a j z) :
    ∀ᵐ z ∂Flat T, ∀ j, (if hz : z ∈ K then W j ⟨z,hz⟩ else 0) = a j z := by
  have h : ∀ᵐ z ∂Flat T, ∀ j, ∀ hz : z ∈ K, W j ⟨z,hz⟩ = a j z :=
    ae_mono (Measure.restrict_mono hTK le_rfl) (ae_all_iff.mpr hW)
  filter_upwards [h, ae_restrict_mem hT.measurableSet] with z hz hzt
  intro j
  rw [dite_eq_left (hTK hzt)]
  exact hz j (hTK hzt)

private theorem restricted_errors
    (O : Set E4) (hO : IsCompact (closure O)) (k : ℕ)
    (u : ℕ → Slots O) (q : Slots O)
    (a : ℕ → E4 → C) (b : E4 → C)
    (hu : ∀ n, OrderedWeakJets O k (u n))
    (hq : OrderedWeakJets O k q)
    (ha : ∀ n, (fun z => u n [] z) =ᵐ[Flat O] a n)
    (hb : (fun z => q [] z) =ᵐ[Flat O] b)
    (ht : ∀ l : List (Fin 4), l.length ≤ k →
      ∀ γ : ℕ → ℕ, StrictMono γ → Tendsto (fun n => u (γ n) l) atTop (𝓝 (q l))) :
    ∀ γ : ℕ → ℕ, StrictMono γ →
      let d := fun n l => u (γ n) l - q l
      (∀ n, OrderedWeakJets O k (d n) ∧
        ((fun z => d n [] z) =ᵐ[Flat O] fun z => a (γ n) z - b z)) ∧
      (∀ l : List (Fin 4), l.length ≤ k →
        Tendsto (fun n => d n l) atTop (𝓝 0)) ∧
      ∀ δ : ℕ → ℕ, StrictMono δ →
        let e := fun n l => u (γ n) l - u (δ n) l
        (∀ n, OrderedWeakJets O k (e n) ∧
          ((fun z => e n [] z) =ᵐ[Flat O] fun z => a (γ n) z - a (δ n) z)) ∧
        ∀ l : List (Fin 4), l.length ≤ k →
          Tendsto (fun n => e n l) atTop (𝓝 0) := by
  intro γ hγ d
  have sub (p r : Slots O) (f g : E4 → C)
      (hp : OrderedWeakJets O k p) (hr : OrderedWeakJets O k r)
      (hf : (fun z => p [] z) =ᵐ[Flat O] f)
      (hg : (fun z => r [] z) =ᵐ[Flat O] g) :
      OrderedWeakJets O k (fun l => p l - r l) ∧
      ((fun z => (p [] - r []) z) =ᵐ[Flat O] fun z => f z - g z) := by
    refine ⟨same_original_physical_weak_jets_subtract_at_the_current_order O hO k p r hp hr, ?_⟩
    exact (Lp.coeFn_sub (p []) (r [])).trans (hf.sub hg)
  refine ⟨fun n => sub (u (γ n)) q (a (γ n)) b (hu (γ n)) hq (ha (γ n)) hb, ?_, ?_⟩
  · intro l hl
    have hconst : Tendsto (fun _ : ℕ => q l) atTop (𝓝 (q l)) := tendsto_const_nhds
    simpa only [sub_self] using (ht l hl γ hγ).sub hconst
  · intro δ hδ e
    refine ⟨fun n => sub (u (γ n)) (u (δ n)) (a (γ n)) (a (δ n))
      (hu (γ n)) (hu (δ n)) (ha (γ n)) (ha (δ n)), ?_⟩
    intro l hl
    simpa only [sub_self] using (ht l hl γ hγ).sub (ht l hl δ hδ)

private theorem all_directions
    (k : ℕ) (x : E4) (hx : x ∈ Metric.ball (0 : E4) 1)
    (f : Fin 4 → ℕ → E4 → Matrix2)
    (hf : ∀ j, StrongReadAt k x (f j)) :
    (∀ d : Fin 4 → ℝ, StrongReadAt k x (fun n z => ∑ j, d j • f j n z)) ∧
    ∀ (U : Set E4) (D : Fin 4 → E4 → Matrix2 →L[ℝ] Matrix2),
      IsOpen U → x ∈ U → (∀ j, ContDiffOn ℝ ∞ (D j) U) →
      StrongReadAt k x (fun n z => ∑ j, D j z (f j n z)) := by
  obtain ⟨_, hc, hl, hs, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  constructor
  · intro d
    let A := fun j => d j • ContinuousLinearMap.id ℝ Matrix2
    exact hs (fun j n z => A j (f j n z)) (fun j => hl (A j) _ (hf j))
  · intro U D ho hu hd
    let B := fun j z => (ContinuousLinearMap.smulRightL ℝ ℝ Matrix2
      (ContinuousLinearMap.id ℝ ℝ)).comp (D j z)
    refine hs (fun j n z => D j z (f j n z)) ?_
    intro j
    have hb : ContDiffOn ℝ ∞ (B j) U :=
      contDiffOn_const.clm_comp (hd j)
    have he := hp (f j) (fun _ _ => (1 : ℝ)) U (B j) (hf j) (hc (1 : ℝ)) ho hu hb
    have eq : (fun n z => B j z (f j n z) 1) = (fun n z => D j z (f j n z)) := by
      funext n z
      change (1 : ℝ) • D j z (f j n z) = _
      exact one_smul ℝ _
    rw [eq] at he
    exact he

theorem all_inner_balls_retain_the_given_strong_slots_and_every_physical_read :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V),
    let K := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    let enc := fun Y : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
    ∀ (T : Set E4), IsOpen T → T ⊆ K →
    ∀ (a : ℕ → Fin 4 → E4 → V) (da : ℕ → Fin 4 → E4 → C)
      (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V)),
      (∀ n j, ∀ᵐ z ∂Flat K, ∀ hz : z ∈ K, W n j ⟨z,hz⟩ = a n j z) →
      (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) →
    ∀ (k : ℕ) (v : ℕ → Slots T) (q : Slots T) (H : ℝ), 0 ≤ H →
      (∀ n, OrderedWeakJets T (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[Flat T] fun z => enc (fun j => a n j z)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[Flat T] da n j)) →
      OrderedWeakJets T (k+1) q →
      (∀ᵐ z ∂Flat T, ∀ hz : z ∈ K, q [] z = enc (fun j => w j ⟨z,hz⟩)) →
      (∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) ∧
        ‖q l‖ ≤ H ∧ ∀ n, ‖v n l‖ ≤ H) →
    let extend := fun (p : ↥K →ᵇ V) (z : E4) => if hz : z ∈ K then p ⟨z,hz⟩ else 0
    let Z := fun j n => extend (W n j)
    let z₀ := fun j => extend (w j)
    ∀ x ∈ T,
      (∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ T) ∧
      (∀ R : ℝ, 0 < R → Metric.closedBall x R ⊆ T →
        let O := Metric.ball x R
        ∀ h : O ⊆ T,
        let v' := fun n l => physicalRestriction T O h (v n l)
        let q' := fun l => physicalRestriction T O h (q l)
        (∀ n, OrderedWeakJets O (k+1) (v' n) ∧
          ((fun z => v' n [] z) =ᵐ[Flat O] fun z => enc (fun j => Z j n z)) ∧
          (∀ j, (fun z => v' n [j] z) =ᵐ[Flat O] da n j)) ∧
        OrderedWeakJets O (k+1) q' ∧
        ((fun z => q' [] z) =ᵐ[Flat O] fun z => enc (fun j => z₀ j z)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q' l‖ ≤ H ∧ (∀ n, ‖v' n l‖ ≤ H) ∧
          ∀ γ : ℕ → ℕ, StrictMono γ →
            CauchySeq (fun n => v' (γ n) l) ∧
            Tendsto (fun n => v' (γ n) l) atTop (𝓝 (q' l))) ∧
        ∀ γ : ℕ → ℕ, StrictMono γ →
          let d := fun n l => v' (γ n) l - q' l
          (∀ n, OrderedWeakJets O (k+1) (d n) ∧
            ((fun z => d n [] z) =ᵐ[Flat O] fun z =>
              enc (fun j => Z j (γ n) z) - enc (fun j => z₀ j z))) ∧
          (∀ l : List (Fin 4), l.length ≤ k+1 →
            Tendsto (fun n => d n l) atTop (𝓝 0)) ∧
          ∀ δ : ℕ → ℕ, StrictMono δ →
            let e := fun n l => v' (γ n) l - v' (δ n) l
            (∀ n, OrderedWeakJets O (k+1) (e n) ∧
              ((fun z => e n [] z) =ᵐ[Flat O] fun z =>
                enc (fun j => Z j (γ n) z) - enc (fun j => Z j (δ n) z))) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              Tendsto (fun n => e n l) atTop (𝓝 0)) ∧
      (∀ j, StrongReadAt (k+1) x (Z j) ∧
        StrongReadAt (k+1) x (fun _ => z₀ j) ∧
        StrongReadAt (k+1) x (fun n z => matrixRead (Z j n z)) ∧
        StrongReadAt (k+1) x (fun _ z => matrixRead (z₀ j z))) ∧
      ∀ γ : ℕ → ℕ, StrictMono γ →
        (∀ j, StrongReadAt (k+1) x (fun n => Z j (γ n)) ∧
          StrongReadAt (k+1) x (fun n z => matrixRead (Z j (γ n) z))) ∧
        (∀ d : Fin 4 → ℝ,
          StrongReadAt (k+1) x (fun n z => ∑ j, d j • matrixRead (Z j (γ n) z))) ∧
        (∀ (U : Set E4) (D : Fin 4 → E4 → Matrix2 →L[ℝ] Matrix2),
          IsOpen U → x ∈ U → (∀ j, ContDiffOn ℝ ∞ (D j) U) →
          StrongReadAt (k+1) x (fun n z => ∑ j, D j z (matrixRead (Z j (γ n) z)))) ∧
        ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : V →L[ℝ] G),
          ∀ j, StrongReadAt (k+1) x (fun n z => L (Z j (γ n) z)) ∧
            StrongReadAt (k+1) x (fun _ z => L (z₀ j z)) := by
  intro b K enc T hT hTK a da W w hW hw k v q H hH hv hq hq₀ hl extend Z z₀ x hx
  have hK : K ⊆ Metric.ball (0 : E4) 1 :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 1)
  have hseq (n : ℕ) :
      (fun z => v n [] z) =ᵐ[Flat T] fun z => enc (fun j => Z j n z) := by
    refine (hv n).2.1.trans ?_
    filter_upwards [extended_values hT hTK (a n) (W n) (hW n)] with z hz
    exact congrArg enc (funext fun j => (hz j).symm)
  have hlim : (fun z => q [] z) =ᵐ[Flat T] fun z => enc (fun j => z₀ j z) := by
    filter_upwards [hq₀, ae_restrict_mem hT.measurableSet] with z hz hzt
    have he : (fun j => w j ⟨z,hTK hzt⟩) = (fun j => z₀ j z) := by
      funext j
      change w j ⟨z,hTK hzt⟩ = (if h : z ∈ K then w j ⟨z,h⟩ else 0)
      rw [dite_eq_left (hTK hzt)]
    exact (hz (hTK hzt)).trans (congrArg enc he)
  have smaller (O : Set E4) (h : O ⊆ T) :
      let v' := fun n l => physicalRestriction T O h (v n l)
      let q' := fun l => physicalRestriction T O h (q l)
      (∀ n, OrderedWeakJets O (k+1) (v' n) ∧
        ((fun z => v' n [] z) =ᵐ[Flat O] fun z => enc (fun j => Z j n z)) ∧
        (∀ j, (fun z => v' n [j] z) =ᵐ[Flat O] da n j)) ∧
      OrderedWeakJets O (k+1) q' ∧
      ((fun z => q' [] z) =ᵐ[Flat O] fun z => enc (fun j => z₀ j z)) ∧
      ∀ l : List (Fin 4), l.length ≤ k+1 →
        ‖q' l‖ ≤ H ∧ (∀ n, ‖v' n l‖ ≤ H) ∧
        ∀ γ : ℕ → ℕ, StrictMono γ →
          CauchySeq (fun n => v' (γ n) l) ∧
          Tendsto (fun n => v' (γ n) l) atTop (𝓝 (q' l)) := by
    intro v' q'
    have hμ : Flat O ≤ Flat T := Measure.restrict_mono h le_rfl
    refine ⟨?_, same_actual_ordered_weak_jets_restrict_to_the_smaller_patch T O h (k+1) q hq,
      (same_physical_restriction_has_the_literal_read T O h (q [])).trans
        (ae_mono hμ hlim), ?_⟩
    · intro n
      refine ⟨same_actual_ordered_weak_jets_restrict_to_the_smaller_patch T O h (k+1)
        (v n) (hv n).1, ?_, ?_⟩
      · exact (same_physical_restriction_has_the_literal_read T O h (v n [])).trans
          (ae_mono hμ (hseq n))
      · intro j
        exact (same_physical_restriction_has_the_literal_read T O h (v n [j])).trans
          (ae_mono hμ ((hv n).2.2 j))
    · intro l hlen
      obtain ⟨_, ht, hb, hb'⟩ := hl l hlen
      exact restricted_bounds h (fun n => v n l) (q l) H hH ht hb hb'
  obtain ⟨R, hR, hRT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hx)
  refine ⟨⟨R, hR, hRT⟩, ?_, ?_⟩
  · intro r _hr _hs O h v' q'
    have hc : IsCompact (closure O) :=
      (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨hs, ht, he, hb⟩ := smaller O h
    refine ⟨hs, ht, he, hb, ?_⟩
    exact restricted_errors O hc (k+1) v' q'
      (fun n z => enc (fun j => Z j n z)) (fun z => enc (fun j => z₀ j z))
      (fun n => (hs n).1) ht (fun n => (hs n).2.1) he
      (fun l hlen γ hγ => ((hb l hlen).2.2 γ hγ).2)
  let O := Metric.ball x R
  have h : O ⊆ T := Metric.ball_subset_closedBall.trans hRT
  let v' := fun n l => physicalRestriction T O h (v n l)
  let q' := fun l => physicalRestriction T O h (q l)
  obtain ⟨hs, ht, he, hb⟩ := smaller O h
  have fixed := read_on_ball b K hK x R hR (hRT.trans hTK) (k+1)
    (fun _ => w) w (fun _ => tendsto_const_nhds) (fun _ => q')
    (fun _ => ht) (fun _ => he) (fun l _ => cauchySeq_const (q' l))
  have main := read_on_ball b K hK x R hR (hRT.trans hTK) (k+1) W w hw v'
    (fun n => (hs n).1) (fun n => (hs n).2.1)
    (fun l hlen => (physicalRestriction T O h).uniformContinuous.comp_cauchySeq
      (hl l hlen).1)
  refine ⟨fun j => ⟨main.1 j, fixed.1 j, main.2.1 j, fixed.2.1 j⟩, ?_⟩
  intro γ hγ
  have sub := read_on_ball b K hK x R hR (hRT.trans hTK) (k+1)
    (fun n => W (γ n)) w (fun j => (hw j).comp hγ.tendsto_atTop)
    (fun n => v' (γ n)) (fun n => (hs (γ n)).1) (fun n => (hs (γ n)).2.1)
    (fun l hlen => ((hb l hlen).2.2 γ hγ).1)
  have hdir := all_directions (k+1) x (hK (hTK hx))
    (fun j n z => matrixRead (Z j (γ n) z)) sub.2.1
  refine ⟨fun j => ⟨sub.1 j, sub.2.1 j⟩, hdir.1, hdir.2, ?_⟩
  intro G _ _ L j
  exact ⟨sub.2.2 L j, fixed.2.2 L j⟩

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V),
    let K := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    let enc := fun Y : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
    ∀ (T : Set E4), IsOpen T → T ⊆ K →
    ∀ (a : ℕ → Fin 4 → E4 → V) (da : ℕ → Fin 4 → E4 → C)
      (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V)),
      (∀ n j, ∀ᵐ z ∂Flat K, ∀ hz : z ∈ K, W n j ⟨z,hz⟩ = a n j z) →
      (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) →
    ∀ (k : ℕ) (v : ℕ → Slots T) (q : Slots T) (H : ℝ), 0 ≤ H →
      (∀ n, OrderedWeakJets T (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[Flat T] fun z => enc (fun j => a n j z)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[Flat T] da n j)) →
      OrderedWeakJets T (k+1) q →
      (∀ᵐ z ∂Flat T, ∀ hz : z ∈ K, q [] z = enc (fun j => w j ⟨z,hz⟩)) →
      (∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) ∧
        ‖q l‖ ≤ H ∧ ∀ n, ‖v n l‖ ≤ H) →
    let extend := fun (p : ↥K →ᵇ V) (z : E4) => if hz : z ∈ K then p ⟨z,hz⟩ else 0
    let Z := fun j n => extend (W n j)
    let z₀ := fun j => extend (w j)
    ∀ x ∈ T,
      (∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ T) ∧
      (∀ R : ℝ, 0 < R → Metric.closedBall x R ⊆ T →
        let O := Metric.ball x R
        ∀ h : O ⊆ T,
        let v' := fun n l => physicalRestriction T O h (v n l)
        let q' := fun l => physicalRestriction T O h (q l)
        (∀ n, OrderedWeakJets O (k+1) (v' n) ∧
          ((fun z => v' n [] z) =ᵐ[Flat O] fun z => enc (fun j => Z j n z)) ∧
          (∀ j, (fun z => v' n [j] z) =ᵐ[Flat O] da n j)) ∧
        OrderedWeakJets O (k+1) q' ∧
        ((fun z => q' [] z) =ᵐ[Flat O] fun z => enc (fun j => z₀ j z)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q' l‖ ≤ H ∧ (∀ n, ‖v' n l‖ ≤ H) ∧
          ∀ γ : ℕ → ℕ, StrictMono γ →
            CauchySeq (fun n => v' (γ n) l) ∧
            Tendsto (fun n => v' (γ n) l) atTop (𝓝 (q' l))) ∧
        ∀ γ : ℕ → ℕ, StrictMono γ →
          let d := fun n l => v' (γ n) l - q' l
          (∀ n, OrderedWeakJets O (k+1) (d n) ∧
            ((fun z => d n [] z) =ᵐ[Flat O] fun z =>
              enc (fun j => Z j (γ n) z) - enc (fun j => z₀ j z))) ∧
          (∀ l : List (Fin 4), l.length ≤ k+1 →
            Tendsto (fun n => d n l) atTop (𝓝 0)) ∧
          ∀ δ : ℕ → ℕ, StrictMono δ →
            let e := fun n l => v' (γ n) l - v' (δ n) l
            (∀ n, OrderedWeakJets O (k+1) (e n) ∧
              ((fun z => e n [] z) =ᵐ[Flat O] fun z =>
                enc (fun j => Z j (γ n) z) - enc (fun j => Z j (δ n) z))) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              Tendsto (fun n => e n l) atTop (𝓝 0)) ∧
      (∀ j, StrongReadAt (k+1) x (Z j) ∧
        StrongReadAt (k+1) x (fun _ => z₀ j) ∧
        StrongReadAt (k+1) x (fun n z => matrixRead (Z j n z)) ∧
        StrongReadAt (k+1) x (fun _ z => matrixRead (z₀ j z))) ∧
      ∀ γ : ℕ → ℕ, StrictMono γ →
        (∀ j, StrongReadAt (k+1) x (fun n => Z j (γ n)) ∧
          StrongReadAt (k+1) x (fun n z => matrixRead (Z j (γ n) z))) ∧
        (∀ d : Fin 4 → ℝ,
          StrongReadAt (k+1) x (fun n z => ∑ j, d j • matrixRead (Z j (γ n) z))) ∧
        (∀ (U : Set E4) (D : Fin 4 → E4 → Matrix2 →L[ℝ] Matrix2),
          IsOpen U → x ∈ U → (∀ j, ContDiffOn ℝ ∞ (D j) U) →
          StrongReadAt (k+1) x (fun n z => ∑ j, D j z (matrixRead (Z j (γ n) z)))) ∧
        ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : V →L[ℝ] G),
          ∀ j, StrongReadAt (k+1) x (fun n z => L (Z j (γ n) z)) ∧
            StrongReadAt (k+1) x (fun _ z => L (z₀ j z)) := all_inner_balls_retain_the_given_strong_slots_and_every_physical_read

end KnotHolonomy.ProofExecution20261113.OriginalEveryInnerPhysicalBallKeepsBothActualStrongColorReadingsAndAllRestrictedJets
