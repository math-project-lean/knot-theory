import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead firstPairs nativePairRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open private actual_color_equivalence from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows
set_option maxHeartbeats 277000000
set_option maxRecDepth 88000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2350000

namespace KnotHolonomy.ProofExecution20261113.OriginalSixteenGaugedPhysicalEntriesGiveTheActualRescaledForcingAndItsInteriorDerivative

private theorem signed_forcing_is_linear :
    ∃ S : (Fin 6 → V) →L[ℝ] (Fin 4 → V),
      ∀ u j, S u j = (if j = 0 then (-1 : ℝ) else 1) • forcingRead u j := by
  let read : (Fin 6 → V) → Fin 4 → V := fun u j =>
    (if j = 0 then (-1 : ℝ) else 1) • forcingRead u j
  have hadd : ∀ u v : Fin 6 → V, read (u + v) = read u + read v := by
    intro u v
    funext j
    have hj : forcingRead (u + v) j = forcingRead u j + forcingRead v j := by
      induction j using Fin.cases with
      | zero => simp [forcingRead]
      | succ r => simp [forcingRead, smul_add]
    change (if j = 0 then (-1 : ℝ) else 1) • forcingRead (u + v) j =
      (if j = 0 then (-1 : ℝ) else 1) • forcingRead u j +
      (if j = 0 then (-1 : ℝ) else 1) • forcingRead v j
    rw [hj, smul_add]
  have hscale : ∀ (c : ℝ) (u : Fin 6 → V), read (c • u) = c • read u := by
    intro c u
    funext j
    have hj : forcingRead (c • u) j = c • forcingRead u j := by
      induction j using Fin.cases with
      | zero => simp [forcingRead]
      | succ r =>
        change (2 : ℝ) • (c • u (firstPairs r)) = c • ((2 : ℝ) • u (firstPairs r))
        exact smul_comm _ _ _
    change (if j = 0 then (-1 : ℝ) else 1) • forcingRead (c • u) j =
      c • ((if j = 0 then (-1 : ℝ) else 1) • forcingRead u j)
    rw [hj]
    exact smul_comm _ _ _
  let L : (Fin 6 → V) →ₗ[ℝ] (Fin 4 → V) :=
    { toFun := read
      map_add' := hadd
      map_smul' := hscale }
  exact ⟨L.toContinuousLinearMap, fun _ _ => rfl⟩

private theorem physical_entry_projection
    (P : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    ∃ T : (Fin 4 × Fin 4 → V) →L[ℝ] C,
      ∀ (U : SU2) (Y : Fin 4 → Fin 4 → V),
        let F := fun j l : Fin 4 =>
          ∑ a : Fin 4, ∑ d : Fin 4, (P a j * P d l) • Y a d
        let u := fun r => actualAd U (t ^ 2 • nativePairRead F r)
        T (fun i => actualAd U (Y i.1 i.2)) =
          WithLp.toLp 2 (fun i : Fin 3 × Fin 4 =>
            colorRead b i.1 ((if i.2 = 0 then (-1 : ℝ) else 1) • forcingRead u i.2)) := by
  obtain ⟨S, hS⟩ := signed_forcing_is_linear
  obtain ⟨E, hE⟩ := actual_color_equivalence b
  let grid : (Fin 4 × Fin 4 → V) → Fin 4 → Fin 4 → V := fun v j l =>
    ∑ a : Fin 4, ∑ d : Fin 4, (P a j * P d l) • v (a, d)
  have grid_add : ∀ v w, grid (v + w) = grid v + grid w := by
    intro v w
    funext j l
    simp only [grid, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have grid_scale : ∀ (c : ℝ) v, grid (c • v) = c • grid v := by
    intro c v
    funext j l
    simp only [grid, Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    exact smul_comm _ _ _
  let pairs : (Fin 4 × Fin 4 → V) → Fin 6 → V :=
    fun v r => t ^ 2 • nativePairRead (grid v) r
  have pair_add : ∀ v w, pairs (v + w) = pairs v + pairs w := by
    intro v w
    funext r
    simp only [pairs, grid_add, nativePairRead, Pi.add_apply, smul_add]
  have pair_scale : ∀ (c : ℝ) v, pairs (c • v) = c • pairs v := by
    intro c v
    funext r
    simp only [pairs, grid_scale, nativePairRead, Pi.smul_apply]
    exact smul_comm _ _ _
  let A : (Fin 4 × Fin 4 → V) →ₗ[ℝ] (Fin 6 → V) :=
    { toFun := pairs
      map_add' := pair_add
      map_smul' := pair_scale }
  refine ⟨E.toContinuousLinearMap.comp (S.comp A.toContinuousLinearMap), ?_⟩
  intro U Y F u
  let v := fun i : Fin 4 × Fin 4 => actualAd U (Y i.1 i.2)
  have hgrid : ∀ j l, grid v j l = actualAd U (F j l) := by
    intro j l
    simp only [grid, v, F, map_sum, map_smul]
  have hpairs : pairs v = u := by
    funext r
    simp only [pairs, u, nativePairRead, hgrid, map_smul]
  change E (S (pairs v)) = _
  rw [hpairs, hE]
  apply PiLp.ext
  intro i
  change colorRead b i.1 (S u i.2) = _
  exact congrArg (colorRead b i.1) (hS u i.2)

private theorem bounds_for_finite_linear_combination
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Ω : Set E4) (p : ℝ)
    (T : (Fin 4 × Fin 4 → A) →L[ℝ] B)
    (f : Fin 4 × Fin 4 → ℕ → E4 → A) (g : ℕ → E4 → B)
    (hf : ∀ i, SameInteriorHolderBounds Ω p (f i))
    (hg : ∀ n, ∀ x ∈ Ω, g n x = T (fun i => f i n x)) :
    SameInteriorHolderBounds Ω p g := by
  intro K hK hsub
  let good := fun (D : ℝ) (i : Fin 4 × Fin 4) =>
    ∀ n, (∀ x ∈ K, ‖f i n x‖ ≤ D) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f i n x - f i n y‖ ≤ D * dist x y ^ p
  have hall : ∀ᶠ D : ℝ in atTop, ∀ i, good D i := by
    apply Filter.eventually_all.mpr
    intro i
    exact hf i K hK hsub
  obtain ⟨D, hD, hentries⟩ := ((eventually_ge_atTop (0 : ℝ)).and hall).exists
  apply (eventually_ge_atTop (‖T‖ * D)).mono
  intro L hL n
  let w := fun (x : E4) (i : Fin 4 × Fin 4) => f i n x
  have hw : ∀ x ∈ K, g n x = T (w x) := fun x hx => hg n x (hsub hx)
  constructor
  · intro x hx
    have hsize : ‖w x‖ ≤ D := by
      apply (pi_norm_le_iff_of_nonneg hD).mpr
      intro i
      exact (hentries i n).1 x hx
    rw [hw x hx]
    exact (T.le_opNorm_of_le hsize).trans hL
  intro x hx y hy
  have hd : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
  have hdiff : ‖w x - w y‖ ≤ D * dist x y ^ p := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD hd)).mpr
    intro i
    exact (hentries i n).2 x hx y hy
  rw [hw x hx, hw y hy, ← map_sub]
  calc
    ‖T (w x - w y)‖ ≤ ‖T‖ * (D * dist x y ^ p) := T.le_opNorm_of_le hdiff
    _ = ‖T‖ * D * dist x y ^ p := (mul_assoc _ _ _).symm
    _ ≤ L * dist x y ^ p := mul_le_mul_of_nonneg_right hL hd

private theorem derivative_projection
    (T : (Fin 4 × Fin 4 → V) →L[ℝ] C) :
    ∃ D : (Fin 4 × Fin 4 → (E4 →L[ℝ] V)) →L[ℝ] (E4 →L[ℝ] C),
      ∀ F, D F = T.comp (ContinuousLinearMap.pi F) := by
  let action : (Fin 4 × Fin 4 → (E4 →L[ℝ] V)) → (E4 →L[ℝ] C) :=
    fun F => T.comp (ContinuousLinearMap.pi F)
  have hadd : ∀ F G, action (F + G) = action F + action G := by
    intro F G
    apply ContinuousLinearMap.ext
    intro x
    exact map_add T (fun i => F i x) (fun i => G i x)
  have hscale : ∀ (c : ℝ) F, action (c • F) = c • action F := by
    intro c F
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul T c (fun i => F i x)
  let L : (Fin 4 × Fin 4 → (E4 →L[ℝ] V)) →ₗ[ℝ] (E4 →L[ℝ] C) :=
    { toFun := action
      map_add' := hadd
      map_smul' := hscale }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem differentiated_combination
    (Ω : Set E4) (p : ℝ)
    (T : (Fin 4 × Fin 4 → V) →L[ℝ] C)
    (f : Fin 4 × Fin 4 → ℕ → E4 → V)
    (hf : ∀ i n, ∀ x ∈ Ω, DifferentiableAt ℝ (f i n) x)
    (hb : ∀ i, SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f i n))) :
    let g := fun n x => T (fun i => f i n x)
    (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (g n) x) ∧
      SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (g n)) := by
  intro g
  obtain ⟨D, hD⟩ := derivative_projection T
  let df := fun (i : Fin 4 × Fin 4) n => fderiv ℝ (f i n)
  have chain : ∀ n, ∀ x ∈ Ω, HasFDerivAt (g n) (D (fun i => df i n x)) x := by
    intro n x hx
    let W : E4 → Fin 4 × Fin 4 → V := fun y i => f i n y
    let F := fun i => df i n x
    have hW : HasFDerivAt W (ContinuousLinearMap.pi F) x := by
      apply hasFDerivAt_pi.mpr
      intro i
      exact (hf i n x hx).hasFDerivAt
    rw [hD]
    have hT : HasFDerivAt (fun v => T v) T (W x) := T.hasFDerivAt
    have hcomp : HasFDerivAt ((fun v => T v) ∘ W) (T.comp (ContinuousLinearMap.pi F)) x :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := E4) (F := Fin 4 × Fin 4 → V) (G := C)
        (f := W) (f' := ContinuousLinearMap.pi F) (g := fun v => T v) (g' := T) x hT hW
    exact hcomp
  constructor
  · intro n x hx
    exact (chain n x hx).differentiableAt
  apply bounds_for_finite_linear_combination Ω p D df _ hb
  intro n x hx
  exact (chain n x hx).fderiv

theorem the_exact_physical_projection_preserves_the_interior_holder_bounds_on_the_gauged_entries_and_their_derivatives :
  ∀ (Ω : Set E4) (p : ℝ) (nextStep : Prop)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ)
    (Us : ℕ → E4 → SU2) (Y : ℕ → E4 → Fin 4 → Fin 4 → V),
    let FL := fun n z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ d : Fin 4, (P a j * P d l) • Y n z a d
    let ξ := fun n z r => t ^ 2 • nativePairRead (FL n z) r
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun i : Fin 3 × Fin 4 => colorRead b i.1 (F i.2)) : C)
    let R := fun n z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun r => actualAd (Us n z) (ξ n z r)) j)
    (∀ a d, (∃ f : ℕ → E4 → V, (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] (fun z => actualAd (Us n z) (Y n z a d))) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n))))) →
    (∃ f : ℕ → E4 → C, (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] R n) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)))) := by
  intro Ω p nextStep b P t Us Y FL ξ enc R h
  obtain ⟨T, hT⟩ := physical_entry_projection P t b
  choose w hw using h
  let f := fun (i : Fin 4 × Fin 4) => w i.1 i.2
  let g := fun n x => T (fun i => f i n x)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n
    have hall : ∀ᵐ x ∂(volume : Measure E4).restrict Ω,
        ∀ i : Fin 4 × Fin 4, f i n x = actualAd (Us n x) (Y n x i.1 i.2) := by
      apply Filter.eventually_all.mpr
      intro i
      exact (hw i.1 i.2).1 n
    apply hall.mono
    intro x hx
    have heq : (fun i => f i n x) =
        fun i : Fin 4 × Fin 4 => actualAd (Us n x) (Y n x i.1 i.2) :=
      funext hx
    exact (congrArg T heq).trans (hT (Us n x) (Y n x))
  · apply bounds_for_finite_linear_combination Ω p T f g
    · intro i
      exact (hw i.1 i.2).2.1
    · intro n x _
      rfl
  · intro hnext
    apply differentiated_combination Ω p T f
    · intro i
      exact ((hw i.1 i.2).2.2 hnext).1
    · intro i
      exact ((hw i.1 i.2).2.2 hnext).2

end KnotHolonomy.ProofExecution20261113.OriginalSixteenGaugedPhysicalEntriesGiveTheActualRescaledForcingAndItsInteriorDerivative
