import KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BoundedContinuousFunction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
set_option maxHeartbeats 137000000
set_option maxRecDepth 42000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows

private theorem actual_color_equivalence
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    ∃ E : (Fin 4 → V) ≃L[ℝ] C,
      ∀ F, E F = WithLp.toLp 2 (fun t : Fin 3 × Fin 4 =>
        colorRead b t.1 (F t.2)) := by
  let read : (Fin 4 → V) → C := fun F =>
    WithLp.toLp 2 (fun t : Fin 3 × Fin 4 => colorRead b t.1 (F t.2))
  let restore : C → Fin 4 → V := fun v j =>
    b.repr.symm (WithLp.toLp 2 (fun c : Fin 3 => v (c, j)))
  have hleft : LeftInverse restore read := by
    intro F
    funext j
    change b.repr.symm (b.repr (F j)) = F j
    exact b.repr.symm_apply_apply (F j)
  have hright : RightInverse restore read := by
    intro v
    apply PiLp.ext
    intro t
    let u : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun c : Fin 3 => v (c, t.2))
    change b.repr (b.repr.symm u) t.1 = v t
    rw [b.repr.apply_symm_apply]
  have hadd : ∀ F G : Fin 4 → V, read (F + G) = read F + read G := by
    intro F G
    apply PiLp.ext
    intro t
    exact map_add (colorRead b t.1) (F t.2) (G t.2)
  have hsmul : ∀ (a : ℝ) (F : Fin 4 → V), read (a • F) = a • read F := by
    intro a F
    apply PiLp.ext
    intro t
    exact map_smul (colorRead b t.1) a (F t.2)
  let e : (Fin 4 → V) ≃ₗ[ℝ] C :=
    { toFun := read
      invFun := restore
      left_inv := hleft
      right_inv := hright
      map_add' := hadd
      map_smul' := hsmul }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl⟩

private theorem agreement_on_restricted_volume
    (B : Set E4) (hB : MeasurableSet B)
    (E : (Fin 4 → V) ≃L[ℝ] C)
    (W : Fin 4 → (↥B →ᵇ V)) (a : Fin 4 → E4 → V)
    (w : E4 → C)
    (hw : ∀ x : ↥B, w x.val = E (fun j => W j x))
    (ha : ∀ j, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, W j ⟨x, hx⟩ = a j x) :
    w =ᵐ[(volume : Measure E4).restrict B] fun x => E (fun j => a j x) := by
  have hmem : ∀ᵐ x ∂(volume : Measure E4).restrict B, x ∈ B :=
    ae_restrict_mem hB
  have hall : ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ j, ∀ hx : x ∈ B, W j ⟨x, hx⟩ = a j x :=
    Filter.eventually_all.mpr ha
  apply (hmem.and hall).mono
  intro x hx
  let y : ↥B := ⟨x, hx.1⟩
  have heq : (fun j => W j y) = fun j => a j x :=
    funext fun j => hx.2 j hx.1
  exact (hw y).trans (congrArg E heq)

private theorem uniform_color_convergence
    (B : Set E4) (E : (Fin 4 → V) ≃L[ℝ] C)
    (W : ℕ → Fin 4 → (↥B →ᵇ V)) (Z : Fin 4 → (↥B →ᵇ V))
    (w : ℕ → E4 → C) (z : E4 → C)
    (hw : ∀ n (x : ↥B), w n x.val = E (fun j => W n j x))
    (hz : ∀ x : ↥B, z x.val = E (fun j => Z j x))
    (hconv : ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (Z j))) :
    TendstoUniformlyOn w z atTop B := by
  have huc : UniformContinuous (fun v => E v) :=
    E.toContinuousLinearMap.uniformContinuous
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  have hall : ∀ᶠ n in atTop, ∀ j, dist (W n j) (Z j) < δ := by
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.tendsto_nhds.mp (hconv j) δ hδ
  apply hall.mono
  intro n hn x hx
  let y : ↥B := ⟨x, hx⟩
  have hdist : dist (fun j => W n j y) (fun j => Z j y) < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro j
    have hpt : dist (W n j y) (Z j y) ≤ dist (W n j) (Z j) :=
      BoundedContinuousFunction.dist_coe_le_dist y
    exact hpt.trans_lt (hn j)
  change dist (z y.val) (w n y.val) < ε
  rw [dist_comm, hw n y, hz y]
  exact hd hdist

private theorem local_color_estimate
    (B : Set E4) (E : (Fin 4 → V) ≃L[ℝ] C)
    (D : ℝ) (hD : 0 ≤ D)
    (W : Fin 4 → (↥B →ᵇ V)) (w : E4 → C)
    (hw : ∀ x : ↥B, w x.val = E (fun j => W j x))
    (hbound : ∀ j (x y : ↥B), ‖W j x‖ ≤ D ∧
      ‖W j x - W j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ))
    (S : Set E4) (hS : S ⊆ B)
    (L : ℝ) (hL : ‖E.toContinuousLinearMap‖ * D ≤ L) :
    (∀ x ∈ S, ‖w x‖ ≤ L) ∧
    ∀ x ∈ S, ∀ y ∈ S, ‖w x - w y‖ ≤ L * dist x y ^ (1 / 3 : ℝ) := by
  let T := E.toContinuousLinearMap
  let F : ↥B → Fin 4 → V := fun x j => W j x
  have hread : ∀ x : ↥B, w x.val = T (F x) := hw
  constructor
  · intro x hx
    let u : ↥B := ⟨x, hS hx⟩
    have hF : ‖F u‖ ≤ D := by
      apply (pi_norm_le_iff_of_nonneg hD).mpr
      intro j
      exact (hbound j u u).1
    calc
      ‖w x‖ = ‖T (F u)‖ := congrArg norm (hread u)
      _ ≤ ‖T‖ * D := T.le_opNorm_of_le hF
      _ ≤ L := hL
  intro x hx y hy
  let u : ↥B := ⟨x, hS hx⟩
  let v : ↥B := ⟨y, hS hy⟩
  let d : ℝ := dist x y ^ (1 / 3 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  have hF : ‖F u - F v‖ ≤ D * d := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD hd)).mpr
    intro j
    exact (hbound j u v).2
  have heq : w x - w y = T (F u - F v) := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (hread u) (hread v)
  calc
    ‖w x - w y‖ = ‖T (F u - F v)‖ := congrArg norm heq
    _ ≤ ‖T‖ * (D * d) := T.le_opNorm_of_le hF
    _ = ‖T‖ * D * d := (mul_assoc _ _ _).symm
    _ ≤ L * d := mul_le_mul_of_nonneg_right hL hd

private theorem compact_interior_estimates
    (B U : Set E4) (hU : IsOpen U) (hUB : U ⊆ B)
    (w : ℕ → E4 → C) (z : E4 → C)
    (hconv : TendstoUniformlyOn w z atTop B)
    (M : ℝ) (hM : 0 < M)
    (hlocal : ∀ S : Set E4, S ⊆ B →
      let bound := fun f : E4 → C =>
        (∀ x ∈ S, ‖f x‖ ≤ M) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ (1 / 3 : ℝ)
      (∀ n, bound (w n)) ∧ bound z)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ U) :
    TendstoUniformlyOn w z atTop K ∧
    ∀ p : ℝ, 0 < p → p ≤ 1/3 →
    let good := fun (L : ℝ) (f : E4 → C) =>
      (∀ x ∈ K, ‖f x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p
    ∀ᶠ L : ℝ in atTop, (∀ n, good L (w n)) ∧ good L z := by
  have hballs : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ B := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨r, hr, hrU.trans hUB⟩
  obtain ⟨htransfer, huniform⟩ :=
    local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent
      K hK w z
  constructor
  · apply huniform
    intro x hx
    obtain ⟨r, hr, hsub⟩ := hballs x hx
    exact ⟨r, hr, hconv.mono hsub⟩
  have hthird : (0 : ℝ) < 1/3 := by norm_num
  have hinput := htransfer (1/3) hthird (by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := hballs x hx
    obtain ⟨hw, hz⟩ := hlocal (Metric.ball x r) hsub
    exact ⟨r, M, hr, hM, hw, hz⟩)
  obtain ⟨A, _, hA⟩ := hinput
  intro p hp hp3 good
  obtain ⟨hw, hz⟩ := hA p hp hp3
  apply (eventually_ge_atTop A).mono
  intro L hL
  have enlarge : ∀ f : E4 → C, good A f → good L f := by
    intro f hf
    constructor
    · intro x hx
      exact (hf.1 x hx).trans hL
    · intro x hx y hy
      have hpos : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
      exact (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL hpos)
  exact ⟨fun n => enlarge (w n) (hw n), enlarge z hz⟩

theorem the_actual_twelve_coordinate_map_and_the_same_continuous_representatives_supply_every_lower_interior_exponent :
  ∀ b : OrthonormalBasis (Fin 3) ℝ V,
    ∃ E : (Fin 4 → V) ≃L[ℝ] C,
      (∀ F, E F = WithLp.toLp 2 (fun t : Fin 3 × Fin 4 => colorRead b t.1 (F t.2))) ∧
    let B := Metric.closedBall (0 : E4) (1/8)
    let U := Metric.ball (0 : E4) (1/8)
    ∀ (W : ℕ → Fin 4 → (↥B →ᵇ V)) (Z : Fin 4 → (↥B →ᵇ V))
      (a : ℕ → Fin 4 → E4 → V),
    (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, W n j ⟨x,hx⟩ = a n j x) →
    (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (Z j))) →
    (∃ D : ℝ, 0 ≤ D ∧
      (∀ n j (x y : ↥B), ‖W n j x‖ ≤ D ∧
        ‖W n j x - W n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
      ∀ j (x y : ↥B), ‖Z j x‖ ≤ D ∧
        ‖Z j x - Z j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) →
    ∃ (w : ℕ → E4 → C) (z : E4 → C),
      (∀ n (x : ↥B), w n x.val = E (fun j => W n j x)) ∧
      (∀ x : ↥B, z x.val = E (fun j => Z j x)) ∧
      (∀ n, w n =ᵐ[(volume : Measure E4).restrict B] fun x => E (fun j => a n j x)) ∧
      ∀ K : Set E4, IsCompact K → K ⊆ U →
        TendstoUniformlyOn w z atTop K ∧
        ∀ p : ℝ, 0 < p → p ≤ 1/3 →
        let good := fun (L : ℝ) (f : E4 → C) =>
          (∀ x ∈ K, ‖f x‖ ≤ L) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p
        ∀ᶠ L : ℝ in atTop, (∀ n, good L (w n)) ∧ good L z := by
  classical
  intro b
  obtain ⟨E, hE⟩ := actual_color_equivalence b
  refine ⟨E, hE, ?_⟩
  intro B U W Z a ha hconv hbound
  let extend : (Fin 4 → (↥B →ᵇ V)) → E4 → C := fun F x =>
    if h : x ∈ B then E (fun j => F j ⟨x, h⟩) else 0
  have hrestrict : ∀ (F : Fin 4 → (↥B →ᵇ V)) (x : ↥B),
      extend F x.val = E (fun j => F j x) := by
    intro F x
    exact dite_eq_left x.property
  let w : ℕ → E4 → C := fun n => extend (W n)
  let z : E4 → C := extend Z
  have hw : ∀ n (x : ↥B), w n x.val = E (fun j => W n j x) :=
    fun n => hrestrict (W n)
  have hz : ∀ x : ↥B, z x.val = E (fun j => Z j x) :=
    hrestrict Z
  refine ⟨w, z, hw, hz, ?_, ?_⟩
  · intro n
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    exact agreement_on_restricted_volume B hB E (W n) (a n) (w n) (hw n) (ha n)
  have hlim := uniform_color_convergence B E W Z w z hw hz hconv
  obtain ⟨D, hD, hwD, hzD⟩ := hbound
  let M : ℝ := max 1 (‖E.toContinuousLinearMap‖ * D)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMD : ‖E.toContinuousLinearMap‖ * D ≤ M := le_max_right _ _
  have hU : IsOpen U := Metric.isOpen_ball
  have hUB : U ⊆ B := Metric.ball_subset_closedBall
  refine compact_interior_estimates B U hU hUB w z hlim M hM ?_
  intro S hS bound
  constructor
  · intro n
    exact local_color_estimate B E D hD (W n) (w n) (hw n) (hwD n) S hS M hMD
  · exact local_color_estimate B E D hD Z z hz hzD S hS M hMD

end KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows
