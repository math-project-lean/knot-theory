import KnotHolonomy.ProofExecution20261113.OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open Filter MeasureTheory
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
open OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongLowerRowsGiveAllSixteenCauchySlotFamilies

/- Read a fixed output coordinate on four coordinate vectors. The first
   component of the physical index is deliberately ignored. This makes each
   real row available in all three copies used by the product theorem. -/
private def rowLinear (coord : (Fin 2 × Fin 2) ≃ Fin 4) (a : Fin 4) :
    (C4 →L[ℂ] C4) →ₗ[ℝ] C where
  toFun T := WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
    ((T (EuclideanSpace.single (coord.symm p.2) (1 : ℂ))).ofLp (coord.symm a)).re)
  map_add' T S := by
    apply WithLp.ofLp_injective 2
    funext p
    let u : C4 := EuclideanSpace.single (coord.symm p.2) (1 : ℂ)
    change (((T + S) u) (coord.symm a)).re =
      (T u (coord.symm a)).re + (S u (coord.symm a)).re
    rw [_root_.add_apply, PiLp.add_apply, Complex.add_re]
  map_smul' c T := by
    apply WithLp.ofLp_injective 2
    funext p
    let u : C4 := EuclideanSpace.single (coord.symm p.2) (1 : ℂ)
    change (((c • T) u) (coord.symm a)).re = c • (T u (coord.symm a)).re
    rw [_root_.smul_apply, PiLp.smul_apply]
    exact map_smul Complex.reCLM c (T u (coord.symm a))

private def rowRead (coord : (Fin 2 × Fin 2) ≃ Fin 4) (a : Fin 4) :
    (C4 →L[ℂ] C4) →L[ℝ] C :=
  (rowLinear coord a).toContinuousLinearMap

private theorem rowRead_apply
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (a : Fin 4)
    (T : C4 →L[ℂ] C4) (p : Fin 3 × Fin 4) :
    (rowRead coord a T).ofLp p =
      ((T (EuclideanSpace.single (coord.symm p.2) (1 : ℂ))).ofLp
        (coord.symm a)).re := by
  rfl

/- The coefficients act by real scalar multiplication on complex entries.
   Taking the real part after evaluation at a basis vector therefore recovers
   the coefficient itself. -/
private theorem read_column
    (c : (Fin 2 × Fin 2) → ℝ) (j : Fin 2 × Fin 2) :
    (∑ i, c i • (EuclideanSpace.single j (1 : ℂ) : C4) i).re = c j := by
  rw [Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same]
    change Complex.reCLM (c j • (1 : ℂ)) = c j
    rw [map_smul]
    change c j * (1 : ℂ).re = c j
    rw [Complex.one_re, mul_one]
  · intro i _ hij
    have hz : (EuclideanSpace.single j (1 : ℂ) : C4) i = 0 := by
      rw [PiLp.single_apply, ite_eq_right hij]
    rw [hz, smul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem read_entry
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (h : Fin 4 → Fin 4 → ℝ) (T : C4 →L[ℂ] C4)
    (hT : ∀ (u : C4) (r : Fin 2 × Fin 2),
      T u r = ∑ i : Fin 2 × Fin 2, h (coord r) (coord i) • u i)
    (a : Fin 4) (p : Fin 3 × Fin 4) :
    (rowRead coord a T).ofLp p = h a p.2 := by
  rw [rowRead_apply]
  let u : C4 := EuclideanSpace.single (coord.symm p.2) (1 : ℂ)
  change (T u (coord.symm a)).re = h a p.2
  rw [hT, Equiv.apply_symm_apply]
  exact (read_column (fun i => h a (coord i)) (coord.symm p.2)).trans
    (congrArg (h a) (coord.apply_symm_apply p.2))

/- The zeroth slot is an L² representative. For a pointwise sequence we
   must remove a single exceptional set, valid for every time index. -/
private theorem values_on_patch
    (O : Set E4) (hO : MeasurableSet O)
    (f : ℕ → E4 → C) (jets : ℕ → Slots O)
    (hzero : ∀ n, (fun z => jets n [] z) =ᵐ[Flat O] f n)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ z ∈ O, ‖f n z‖ ≤ K)
    (hc : ∀ z ∈ O, CauchySeq (fun n => f n z)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
      (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z) := by
  obtain ⟨K, hK, hKf⟩ := hbound
  refine ⟨K, hK, ?_⟩
  have hsim : ∀ᵐ z ∂Flat O, ∀ n, jets n [] z = f n z :=
    ae_all_iff.mpr hzero
  have hmem : ∀ᵐ z ∂Flat O, z ∈ O := ae_restrict_mem hO
  filter_upwards [hsim, hmem] with z heq hz
  constructor
  · intro n
    rw [heq n]
    exact hKf n z hz
  · have he : (fun n => jets n [] z) = (fun n => f n z) := funext heq
    rw [he]
    exact hc z hz

private def Patch (O : Set E4) (f : ℕ → E4 → C) : Prop :=
  ∃ jets : ℕ → Slots O,
    (∀ n, OrderedWeakJets O 2 (jets n) ∧
      (fun z => jets n [] z) =ᵐ[Flat O] f n) ∧
    (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
      (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z))

/- Restrict the existing representatives before dropping the third order.
   The same bounded linear restriction acts on every word and time index. -/
private theorem restrict_patch
    (U O : Set E4) (hOU : O ⊆ U) (hO : MeasurableSet O)
    (f : ℕ → E4 → C) (w : ℕ → Slots U)
    (hw : ∀ n, OrderedWeakJets U 3 (w n) ∧
      (fun z => w n [] z) =ᵐ[Flat U] f n)
    (hc : ∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => w n u))
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ K)
    (hp : ∀ z ∈ U, CauchySeq (fun n => f n z)) :
    Patch O f := by
  let ρ := physicalRestriction U O hOU
  let jets : ℕ → Slots O := fun n u => ρ (w n u)
  have hzero : ∀ n, (fun z => jets n [] z) =ᵐ[Flat O] f n := by
    intro n
    have hm : Flat O ≤ Flat U := Measure.restrict_mono hOU le_rfl
    exact (same_physical_restriction_has_the_literal_read U O hOU (w n [])).trans
      (ae_mono hm (hw n).2)
  have hweak : ∀ n, OrderedWeakJets O 2 (jets n) := by
    intro n u i hu
    have h3 : OrderedWeakJets O 3 (jets n) :=
      same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
        U O hOU 3 (w n) (hw n).1
    exact h3 u i (lt_trans hu (by decide : 2 < 3))
  refine ⟨jets, fun n => ⟨hweak n, hzero n⟩, ?_, ?_⟩
  · intro u hu
    have hu3 : u.length ≤ 3 := hu.trans (by decide : 2 ≤ 3)
    exact ρ.uniformContinuous.comp_cauchySeq (hc u hu3)
  · obtain ⟨K, hK, hKf⟩ := hb
    exact values_on_patch O hO f jets hzero
      ⟨K, hK, fun n z hz => hKf n z (hOU hz)⟩
      (fun z hz => hp z (hOU hz))

private theorem small_patches
    (x₀ : E4) (f : ℕ → E4 → C) (hf : StrongColorAt 3 x₀ f) :
    ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ),
      ∀ r : ℝ, 0 < r → r < R → Patch (Metric.ball x₀ r) f := by
  obtain ⟨S, hS, _, _, hb, hp, w, hw, hc⟩ := hf
  have hs : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ), R < S :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hS)
  filter_upwards [hs] with R hR
  intro r _hr hrR
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x₀ S :=
    Metric.ball_subset_ball (hrR.trans hR).le
  exact restrict_patch _ _ hsub Metric.isOpen_ball.measurableSet f w hw hc hb hp

private theorem common_radius
    (x₀ : E4) (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (f : Fin 4 → Fin 4 → Fin 4 → ℕ → E4 → C)
    (hf : ∀ l s a, StrongColorAt 3 x₀ (f l s a)) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 ∧
      ∀ r : ℝ, 0 < r → r < R →
        ∀ l s a, Patch (Metric.ball x₀ r) (f l s a) := by
  have hrows : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ),
      ∀ l s a, ∀ r : ℝ, 0 < r → r < R →
        Patch (Metric.ball x₀ r) (f l s a) := by
    refine Filter.eventually_all.mpr fun l => ?_
    refine Filter.eventually_all.mpr fun s => ?_
    exact Filter.eventually_all.mpr fun a => small_patches x₀ _ (hf l s a)
  obtain ⟨S, hS, hunit⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds hx)
  have hpos : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ), 0 < R := self_mem_nhdsWithin
  have hsmall : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ), R < S :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hS)
  obtain ⟨R, hR, hRS, hall⟩ := (hpos.and (hsmall.and hrows)).exists
  refine ⟨R, hR, (Metric.closedBall_subset_closedBall hRS.le).trans hunit, ?_⟩
  intro r hr hrR l s a
  exact hall l s a r hr hrR

theorem the_actual_strong_lower_rows_give_all_sixteen_cauchy_slot_families :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 ∧
    ∀ r : ℝ, 0 < r → r < R →
      let O := Metric.ball x₀ r
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots O,
        (∀ n, OrderedWeakJets O 2 (jets n) ∧
          ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 n z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := by
  intro x₀ hx P B C b hP hB hC d L h coord
  obtain ⟨_, H, _, _, hH, hentry⟩ :=
    the_same_real_entries_produce_the_principal_family_and_all_strong_lower_operators
      x₀ hx P B C b hP hB hC coord
  let f := fun (l s a : Fin 4) (n : ℕ) (z : E4) =>
    rowRead coord a (H l s n z)
  have hf : ∀ l s a, StrongColorAt 3 x₀ (f l s a) := by
    intro l s a
    exact hH l s (rowRead coord a)
  obtain ⟨R, hR, hunit, hrows⟩ := common_radius x₀ hx f hf
  refine ⟨R, hR, hunit, ?_⟩
  intro r hr hrR O l s a
  obtain ⟨jets, hj, hc, hb⟩ := hrows r hr hrR l s a
  refine ⟨jets, ?_, hc, hb⟩
  intro n
  refine ⟨(hj n).1, ?_⟩
  filter_upwards [(hj n).2] with z hz
  intro p
  change jets n [] z = f l s a n z at hz
  rw [hz]
  exact read_entry coord (fun t i => h l s t i n z)
    (H l s n z) (hentry l s n z) a p

private theorem checkedExpected :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 ∧
    ∀ r : ℝ, 0 < r → r < R →
      let O := Metric.ball x₀ r
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots O,
        (∀ n, OrderedWeakJets O 2 (jets n) ∧
          ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 n z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := the_actual_strong_lower_rows_give_all_sixteen_cauchy_slot_families

end KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongLowerRowsGiveAllSixteenCauchySlotFamilies
