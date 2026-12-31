import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
set_option maxHeartbeats 832000000
set_option maxRecDepth 157000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow

private theorem linearColor (k : ℕ) (x : V) (hx : x ∈ Metric.ball (0 : V) 1)
    (f : ℕ → V → C) (hf : StrongColorAt k x f) (A : C →L[ℝ] C) :
    StrongColorAt k x (fun n z => A (f n z)) := by
  obtain ⟨_, hcongr, hconst, _, hprod⟩ :=
    bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products
      k x hx
  let e : C := EuclideanSpace.single (0, 0) 1
  let r : C →L[ℝ] ℝ := EuclideanSpace.proj (0, 0)
  let T := (ContinuousLinearMap.smulRightL ℝ C C r).comp A
  have he : r e = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  refine hcongr _ _ (hprod f (fun _ _ => e) univ (fun _ => T) hf (hconst e)
    isOpen_univ (mem_univ x) contDiffOn_const) ?_
  exact Eventually.of_forall fun z n => by
    change r e • A (f n z) = A (f n z)
    rw [he, one_smul]

private def flatten {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 3) ℝ E) :
    (Fin 4 → E) →L[ℝ] C :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (fun q : Fin 3 × Fin 4 => b.repr (f q.2) q.1)
      map_add' := fun f g => PiLp.ext fun q => by
        change b.repr (f q.2 + g q.2) q.1 = b.repr (f q.2) q.1 + b.repr (g q.2) q.1
        exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u q.1) (map_add b.repr (f q.2) (g q.2))
      map_smul' := fun t f => PiLp.ext fun q => by
        change b.repr (t • f q.2) q.1 = t • b.repr (f q.2) q.1
        exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u q.1) (map_smul b.repr t (f q.2)) }

private def column (j : Fin 4) : C →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => WithLp.toLp 2 (fun i => c (i,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem the_actual_bounded_continuous_coulomb_fields_and_every_continuous_read_keep_all_original_words :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (k : ℕ) (x : V)
    (B : Set V) (a : ℕ → Fin 4 → V → E) (W : ℕ → Fin 4 → (↥B →ᵇ E))
    (p : Fin 4 → (↥B →ᵇ E)),
    let enc := fun f : Fin 4 → E => (WithLp.toLp 2
      (fun q : Fin 3 × Fin 4 => b.repr (f q.2) q.1) : C)
    let w := fun (j : Fin 4) n z => if hz : z ∈ B then W n j ⟨z,hz⟩ else 0
    (∀ n j, ∀ᵐ z ∂(volume : Measure V).restrict B,
      ∀ hz : z ∈ B, W n j ⟨z,hz⟩ = a n j z) →
    (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (p j))) →
    ∀ R : ℝ, 0 < R → Metric.closedBall x R ⊆ B → B ⊆ Metric.ball (0 : V) 1 →
      let O := Metric.ball x R
      ∀ v : ℕ → Slots O,
        (∀ n, OrderedWeakJets O k (v n) ∧
          ((fun z => v n [] z) =ᵐ[(volume : Measure V).restrict O] fun z => enc (fun j => a n j z))) →
        (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => v n l)) →
        (∀ j, StrongReadAt k x (w j)) ∧
        ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G),
          ∀ j, StrongReadAt k x (fun n z => L (w j n z)) := by
  intro E _ _ _ b k x B a W p enc w ha hp R hR hB hU O v hv hc
  have hOB : O ⊆ B := Metric.ball_subset_closedBall.trans hB
  have hx := hU (hOB (Metric.mem_ball_self hR))
  let f := fun n z => enc (fun j => w j n z)
  have hw (j n z) (hz : z ∈ B) : w j n z = W n j ⟨z,hz⟩ := dite_eq_left hz
  have hf : StrongColorAt k x f := by
    refine ⟨R, hR, hB.trans hU, ?_, ?_, ?_, v, ?_, hc⟩
    · intro n
      have hcont (j : Fin 4) : ContinuousOn (w j n) B := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have he : B.domRestrict (w j n) = ⇑(W n j) := by
          funext z
          exact hw j n z z.property
        rw [he]
        exact (W n j).continuous
      have ht : ContinuousOn (fun z j => w j n z) O := continuousOn_pi.mpr fun j => (hcont j).mono hOB
      exact (flatten b).continuous.comp_continuousOn ht
    · have ht : Tendsto W atTop (𝓝 p) := tendsto_pi_nhds.mpr hp
      obtain ⟨M, hM, hb⟩ := (Metric.isBounded_range_of_tendsto W ht).exists_pos_norm_le
      refine ⟨‖flatten b‖ * M, mul_nonneg (flatten b).opNorm_nonneg hM.le, fun n z hz => ?_⟩
      apply (flatten b).le_opNorm_of_le (x := fun j => w j n z)
      refine (pi_norm_le_iff_of_nonneg hM.le).mpr fun j => ?_
      change ‖w j n z‖ ≤ M
      rw [hw j n z (hOB hz)]
      exact ((W n j).norm_coe_le_norm _).trans
        ((norm_le_pi_norm (W n) j).trans (hb _ (mem_range_self n)))
    · intro z hz
      let y : B := ⟨z, hOB hz⟩
      have ht : Tendsto (fun n j => w j n z) atTop (𝓝 (fun j => p j y)) := by
        refine tendsto_pi_nhds.mpr fun j => ?_
        have he : (fun n => w j n z) = (fun n => W n j y) :=
          funext fun n => hw j n z y.property
        change Tendsto (fun n => w j n z) atTop (𝓝 (p j y))
        rw [he]
        exact ((continuous_eval_const y).tendsto (p j)).comp (hp j)
      exact ((flatten b).continuous.continuousAt.tendsto.comp ht).cauchySeq
    · intro n
      refine ⟨(hv n).1, (hv n).2.trans ?_⟩
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) (show MeasurableSet O from Metric.isOpen_ball.measurableSet),
        ae_all_iff.mpr (fun j => ae_restrict_of_ae_restrict_of_subset hOB (ha n j))] with z hz hall
      exact congrArg enc (funext fun j => ((hall j) (hOB hz)).symm.trans (hw j n z (hOB hz)).symm)
  have hread (j : Fin 4) : StrongReadAt k x (w j) := by
    intro L
    let D := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (column j)
    have hd (u : Fin 4 → E) : D (enc u) = u j := by
      change b.repr.symm (b.repr (u j)) = u j
      exact b.repr.symm_apply_apply _
    have he : (fun n z => (L.comp D) (f n z)) = (fun n z => L (w j n z)) :=
      funext fun n => funext fun z => congrArg L (hd (fun i => w i n z))
    rw [← he]
    exact linearColor k x hx f hf (L.comp D)
  refine ⟨hread, ?_⟩
  intro G _ _ L j
  exact (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    k x hx).2.2.1 L (w j) (hread j)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTwelveStrongSlotsRecoverEveryPhysicalColorInEverySelectedOverlapWindow
