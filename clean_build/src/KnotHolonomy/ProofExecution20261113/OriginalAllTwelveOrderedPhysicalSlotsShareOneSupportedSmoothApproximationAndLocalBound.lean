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

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound

private abbrev orderedDerivative
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin 4)) (f : V → F) : V → F :=
  l.foldr
    (fun i g x => fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) f

/-- The induction retains smoothness of the tail, so the derivative
of the composite is computed with a genuine differentiability proof. -/
private theorem read_ordered_derivative
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] C)
    (f : V → F) (hf : ContDiff ℝ ∞ f)
    (l : List (Fin 4)) :
    ContDiff ℝ ∞ (orderedDerivative l f) ∧
      orderedDerivative l (B ∘ f) = B ∘ orderedDerivative l f := by
  induction l with
  | nil =>
      exact ⟨hf, rfl⟩
  | cons i l ih =>
      obtain ⟨htail, hread⟩ := ih
      let d := EuclideanSpace.single i (1 : ℝ)
      constructor
      · change ContDiff ℝ ∞ (fun x => fderiv ℝ (orderedDerivative l f) x d)
        exact (htail.fderiv_right (by simp)).clm_apply contDiff_const
      · funext x
        change fderiv ℝ (orderedDerivative l (B ∘ f)) x d =
          B (fderiv ℝ (orderedDerivative l f) x d)
        rw [hread]
        have hdiff : DifferentiableAt ℝ (orderedDerivative l f) x :=
          htail.differentiable (by simp) x
        exact congrArg (fun L => L d)
          ((B.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv)

/-- A coordinate isometry preserves every summand of the jet norm,
including those indexed by the empty word. -/
private theorem read_lp_norm
    {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃ₗᵢ[ℝ] G)
    (μ : Measure V) (u : Lp F 2 μ) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ u‖ = ‖u‖ := by
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let v := A.compLpL 2 μ u
  have hnorm : ∀ᵐ x ∂μ, ‖v x‖ = ‖u x‖ := by
    filter_upwards [A.coeFn_compLpL u] with x hx
    change ‖A.compLpL 2 μ u x‖ = ‖u x‖
    rw [hx]
    exact e.norm_map (u x)
  have hLp : eLpNorm v 2 μ = eLpNorm u 2 μ :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable v) (Lp.aestronglyMeasurable u) hnorm
  change ‖v‖ = ‖u‖
  rw [Lp.norm_def, Lp.norm_def, hLp]

/-- Both Lp maps use the ball measure. Their representative identities
descend to the compact set before applying the pointwise inverse. -/
private theorem recover_on_compact
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : C ≃ₗᵢ[ℝ] F)
    (μ ν : Measure V) (hle : ν ≤ μ)
    (u : Lp C 2 μ) (h : Lp F 2 μ)
    (heq : (fun x => h x) =ᵐ[ν] fun x =>
      e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ u x) :
    (fun x => e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ h x)
      =ᵐ[ν] fun x => u x := by
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : ∀ᵐ x ∂ν, A.compLpL 2 μ u x = A (u x) :=
    ae_mono hle (A.coeFn_compLpL u)
  have hb : ∀ᵐ x ∂ν, B.compLpL 2 μ h x = B (h x) :=
    ae_mono hle (B.coeFn_compLpL h)
  filter_upwards [ha, hb, heq] with x hx hy hz
  change h x = A.compLpL 2 μ u x at hz
  change B.compLpL 2 μ h x = u x
  rw [hy, hz, hx]
  exact e.symm_apply_apply (u x)

/-- Extract only the common approximation and its bounds. The cutoff
and its larger support are chosen before the order and the field. -/
private theorem finite_coordinate_core
    (r : ℕ) (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hbox : Metric.closedBall x₀ R ⊆
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (K : Set V) (hK : IsCompact K) (hKO : K ⊆ Metric.ball x₀ R) :
    let F := EuclideanSpace ℝ (Fin r)
    let O := Metric.ball x₀ R
    let μ := (volume : Measure V).restrict O
    let J := List (Fin 4) → Lp F 2 μ
    ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ u : J, OrderedWeakJets O k u →
    ∃ (h : J) (f : ℕ → V → F) (v : ℕ → J),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ O) ∧
      ∀ l : List (Fin 4), l.length ≤ k →
        ((fun x => h l x) =ᵐ[(volume : Measure V).restrict K] fun x => u l x) ∧
        (∀ n, (fun x => v n l x) =ᵐ[μ] orderedDerivative l (f n)) ∧
        Tendsto (fun n => v n l) atTop (𝓝 (h l)) ∧
        ‖h l‖ ≤ D * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
  intro F O μ J k
  obtain ⟨χ, η, _, _, _, _, _, hη, _, _, hcore⟩ :=
    the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      r x₀ R hR hbox K hK hKO
  obtain ⟨D, hD, hsolve⟩ := hcore k
  refine ⟨D, hD, ?_⟩
  intro u hu
  have htest :
      ∀ (l : List (Fin 4)) (i : Fin 4), l.length < k →
        ∀ g : V → F, (ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ O) →
          (∫ x, inner ℝ (u (i :: l) x) (g x) ∂μ) =
            -(∫ x, inner ℝ (u l x)
              (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) ∂μ) := by
    intro l i hl g hg
    exact hu l i hl g hg.1 hg.2.1 hg.2.2
  obtain ⟨h, f, v, hf, hv, hbound⟩ := hsolve u htest
  refine ⟨h, f, fun n l => v l n, ?_, ?_⟩
  · intro n
    obtain ⟨hs, hc, ht⟩ := hf n
    exact ⟨hs, hc, ht.trans hη⟩
  · intro l hl
    obtain ⟨_, _, heq, hderiv, hlim⟩ := hv l hl
    refine ⟨heq, hderiv, hlim, ?_⟩
    have hn := hbound l.length l.get hl
    rw [List.ofFn_get] at hn
    exact hn

theorem each_order_of_the_actual_twelve_color_weak_field_has_one_bounded_smooth_approximation_on_the_smaller_compact_set :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ K : Set V, IsCompact K → K ⊆ O →
    let deriv := fun (l : List (Fin 4)) (f : V → C) =>
      l.foldr (fun i g x => fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) f
    ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ u : Slots O, OrderedWeakJets O k u →
    ∃ (h : Slots O) (f : ℕ → V → C) (v : ℕ → Slots O),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ O) ∧
      ∀ l : List (Fin 4), l.length ≤ k →
        ((fun x => h l x) =ᵐ[(volume : Measure V).restrict K] fun x => u l x) ∧
        (∀ n, (fun x => v n l x) =ᵐ[muO] deriv l (f n)) ∧
        Tendsto (fun n => v n l) atTop (𝓝 (h l)) ∧
        ‖h l‖ ≤ D * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
  intro x₀ R hR hbox O muO K hK hKO deriv k
  let I := Fin 3 × Fin 4
  let r := Fintype.card I
  let F := EuclideanSpace ℝ (Fin r)
  let e : C ≃ₗᵢ[ℝ] F :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I)
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := A.compLpL 2 muO
  let Q := B.compLpL 2 muO
  obtain ⟨D, hD, hcore⟩ :=
    finite_coordinate_core r x₀ R hR hbox K hK hKO k
  refine ⟨D, hD, ?_⟩
  intro u hu
  let uF := fun l => P (u l)
  have huF : OrderedWeakJets O k uF :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
      A O k u hu
  obtain ⟨hF, fF, vF, hsmooth, hwords⟩ := hcore uF huF
  let h : Slots O := fun l => Q (hF l)
  let f : ℕ → V → C := fun n => B ∘ fF n
  let v : ℕ → Slots O := fun n l => Q (vF n l)
  have htest : ∀ n,
      ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ O := by
    intro n
    obtain ⟨hs, hc, ht⟩ := hsmooth n
    have hsc : ContDiff ℝ ∞ (f n) :=
      B.contDiff.comp hs
    have hcc : HasCompactSupport (f n) :=
      hc.comp_left (map_zero B)
    have htc : tsupport (f n) ⊆ O :=
      (tsupport_comp_subset (map_zero B) (fF n)).trans ht
    exact ⟨hsc, hcc, htc⟩
  have hle : (volume : Measure V).restrict K ≤ muO :=
    Measure.restrict_mono hKO le_rfl
  have hsum :
      (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖uF (List.ofFn a)‖) =
       ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro a _
    exact read_lp_norm e muO (u (List.ofFn a))
  refine ⟨h, f, v, htest, ?_⟩
  intro l hl
  obtain ⟨heq, happrox, hlim, hnorm⟩ := hwords l hl
  have hlocal :
      (fun x => h l x) =ᵐ[(volume : Measure V).restrict K] fun x => u l x :=
    recover_on_compact e muO ((volume : Measure V).restrict K) hle
      (u l) (hF l) heq
  have hderiv : ∀ n, (fun x => v n l x) =ᵐ[muO] deriv l (f n) := by
    intro n
    have hread :
        orderedDerivative l (B ∘ fF n) = B ∘ orderedDerivative l (fF n) :=
      (read_ordered_derivative B (fF n) (hsmooth n).1 l).2
    change (fun x => B.compLpL 2 muO (vF n l) x) =ᵐ[muO]
      orderedDerivative l (B ∘ fF n)
    rw [hread]
    filter_upwards [B.coeFn_compLpL (vF n l), happrox n] with x hx hy
    change B.compLpL 2 muO (vF n l) x = B (orderedDerivative l (fF n) x)
    change vF n l x = orderedDerivative l (fF n) x at hy
    rw [hx, hy]
  have hconv : Tendsto (fun n => v n l) atTop (𝓝 (h l)) := by
    have hcont : ContinuousAt Q (hF l) := Q.continuous.continuousAt
    exact hcont.tendsto.comp hlim
  have hnorm' :
      ‖h l‖ ≤ D * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
    have he : ‖h l‖ = ‖hF l‖ := read_lp_norm e.symm muO (hF l)
    rw [he, ← hsum]
    exact hnorm
  exact ⟨hlocal, hderiv, hconv, hnorm'⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
