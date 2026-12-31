import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open private ordered_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation

abbrev V4 := EuclideanSpace ℝ (Fin 4)
abbrev Word := List (Fin 4)

def axisOrdered {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : Word) (f : V4 → F) : V4 → F :=
  List.foldr (fun i g x => fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) f word

/-- A fixed coordinate reconstruction commutes with every ordered derivative.
The derivatives remain the literal derivatives of the reconstructed function. -/
theorem same_fixed_reconstruction_commutes_with_every_ordered_derivative
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F →L[ℝ] H) (f : V4 → F) (hf : ContDiff ℝ ∞ f) (word : Word) :
    axisOrdered word (A ∘ f) = A ∘ axisOrdered word f := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change (fun x => fderiv ℝ (axisOrdered word (A ∘ f)) x
      (EuclideanSpace.single i (1 : ℝ))) =
      fun x => A (fderiv ℝ (axisOrdered word f) x (EuclideanSpace.single i (1 : ℝ)))
    rw [ih]
    have hSmooth : ContDiff ℝ ∞ (axisOrdered word f) := ordered_smooth word hf
    funext x
    exact congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
      ((A.hasFDerivAt.comp x ((hSmooth.differentiable (by simp) x).hasFDerivAt)).fderiv)

/-- The original full-axis compact approximation theorem is applied to the
given finite coordinates, then its actual smooth functions, every weak word,
and both convergent L2 sequences are reconstructed by the same inverse map.
The finite deck action and the physical density are kept exactly as supplied.
This theorem makes no claim of native-core admission before that admission
has been established independently. -/
theorem same_given_inverse_coordinates_return_full_axis_smooth_approximants
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin r))
    (Gamma : Subgroup ((V4 ≃ₗᵢ[ℝ] V4) ×
      (EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))))
    [Fintype Gamma]
    (radius : ℝ) (hradius : 0 < radius)
    (hBox : Metric.closedBall 0 radius ⊆
      {x : V4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (Q : Set V4) (hQ : IsCompact Q) (hQB : Q ⊆ Metric.ball 0 radius)
    (hQinv : ∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) Q Q)
    (ρ : V4 → ℝ) (hρ : ContinuousOn ρ (Metric.closedBall 0 radius))
    (hρpos : ∀ x ∈ Metric.closedBall 0 radius, 0 < ρ x)
    (hρinv : ∀ (h : Gamma), ∀ x ∈ Metric.ball 0 radius, ρ (h.val.1 x) = ρ x)
    (k : ℕ)
    (jets : Word → Lp (EuclideanSpace ℝ (Fin r)) 2
      ((volume : Measure V4).restrict (Metric.ball 0 radius)))
    (hEquiv : ∀ h : Gamma,
      (fun x => h.val.2 (jets [] (h.val.1.symm x))) =ᵐ[
        (volume : Measure V4).restrict (Metric.ball 0 radius)] fun x => jets [] x)
    (hWeak : OrderedWeakJets (Metric.ball 0 radius) k jets) :
    let μ := (volume : Measure V4).restrict (Metric.ball 0 radius)
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
    ∃ (Kc : Set V4) (theta : ℕ → V4 → F)
      (limitJets : Word → Lp F 2 μ) (approx : Word → ℕ → Lp F 2 μ)
      (localPhys : Word → Lp F 2 phys) (approxPhys : Word → ℕ → Lp F 2 phys),
      IsCompact Kc ∧ Kc ⊆ Metric.ball 0 radius ∧
      (∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) Kc Kc) ∧
      (∀ n, ContDiff ℝ ∞ (theta n) ∧ HasCompactSupport (theta n) ∧
        tsupport (theta n) ⊆ Kc ∧
        ∀ (h : Gamma) (x : V4),
          e (theta n (h.val.1 x)) = h.val.2 (e (theta n x))) ∧
      ∀ word, word.length ≤ k →
        ((fun x => limitJets word x) =ᵐ[(volume : Measure V4).restrict Q]
          fun x => e.symm (jets word x)) ∧
        ((fun x => limitJets word x) =ᵐ[μ.restrict Kcᶜ] fun _ => 0) ∧
        (∀ n, (fun x => approx word n x) =ᵐ[μ] axisOrdered word (theta n)) ∧
        Tendsto (approx word) atTop (𝓝 (limitJets word)) ∧
        ((fun x => localPhys word x) =ᵐ[phys] fun x => limitJets word x) ∧
        (∀ n, (fun x => approxPhys word n x) =ᵐ[phys] axisOrdered word (theta n)) ∧
        Tendsto (approxPhys word) atTop (𝓝 (localPhys word)) := by
  classical
  intro μ phys
  let B := e.symm.toContinuousLinearMap
  have hParent :=
    OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores.the_same_full_axis_weak_jets_have_one_equivariant_compact_smooth_core_in_both_measures
      r Gamma radius hradius hBox Q hQ hQB hQinv ρ hρ hρpos hρinv
  obtain ⟨Kc,w,v,localJets,approxJets,localPhysical,approxPhysical,
    hKc,hKcB,hKcInv,hw,hv,hWords⟩ := hParent.2 k jets hEquiv
      (fun word i hi test ht => hWeak word i hi test ht.1 ht.2.1 ht.2.2)
  let theta := fun n => B ∘ v n
  let limitJets := fun word => B.compLpL 2 μ (localJets word)
  let approx := fun word n => B.compLpL 2 μ (approxJets word n)
  let localPhys := fun word => B.compLpL 2 phys (localPhysical word)
  let approxPhys := fun word n => B.compLpL 2 phys (approxPhysical word n)
  refine ⟨Kc,theta,limitJets,approx,localPhys,approxPhys,hKc,hKcB,hKcInv,?_,?_⟩
  · intro n
    refine ⟨B.contDiff.comp (hv n).1,
      (hv n).2.1.comp_left (map_zero B),
      (tsupport_comp_subset (map_zero B) (v n)).trans (hv n).2.2.1,?_⟩
    intro h x
    have he := congrFun ((hv n).2.2.2 h) (h.val.1 x)
    change h.val.2 (v n (h.val.1.symm (h.val.1 x))) = v n (h.val.1 x) at he
    change e (e.symm (v n (h.val.1 x))) = h.val.2 (e (e.symm (v n x)))
    simpa only [e.apply_symm_apply,h.val.1.symm_apply_apply] using he.symm
  · intro word hword
    obtain ⟨hSame,hOut,hApprox,hLim,hPhysical,hApproxPhysical,hLimPhysical⟩ :=
      hWords word hword
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · filter_upwards [ae_mono (Measure.restrict_mono hQB le_rfl)
        (B.coeFn_compLpL (localJets word)),hSame] with x hx hsame
      change B.compLpL 2 μ (localJets word) x = _
      rw [hx,hsame]
      rfl
    · filter_upwards [ae_mono Measure.restrict_le_self
        (B.coeFn_compLpL (localJets word)),hOut] with x hx hout
      change B.compLpL 2 μ (localJets word) x = _
      rw [hx,hout]
      exact map_zero B
    · intro n
      filter_upwards [B.coeFn_compLpL (approxJets word n),hApprox n] with x hx ha
      change B.compLpL 2 μ (approxJets word n) x = _
      rw [hx,ha]
      exact (congrFun
        (same_fixed_reconstruction_commutes_with_every_ordered_derivative
          B (v n) (hv n).1 word) x).symm
    · exact ((B.compLpL 2 μ).continuous.tendsto (localJets word)).comp hLim
    · filter_upwards [B.coeFn_compLpL (localPhysical word),hPhysical,
        (withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))).ae_le
          (B.coeFn_compLpL (localJets word))] with x hx hp hl
      change B.compLpL 2 phys (localPhysical word) x = B.compLpL 2 μ (localJets word) x
      rw [hx,hp,hl]
    · intro n
      filter_upwards [B.coeFn_compLpL (approxPhysical word n),hApproxPhysical n]
        with x hx ha
      change B.compLpL 2 phys (approxPhysical word n) x = _
      rw [hx,ha]
      exact (congrFun
        (same_fixed_reconstruction_commutes_with_every_ordered_derivative
          B (v n) (hv n).1 word) x).symm
    · exact ((B.compLpL 2 phys).continuous.tendsto (localPhysical word)).comp hLimPhysical

/-- The actual convergent coordinate approximants restrict continuously to
their compact support, as required by the original native full-axis closure.
No new approximation sequence and no new jet value is chosen. -/
theorem same_actual_smooth_approximants_restrict_to_their_native_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B Q : Set V4) (hQB : Q ⊆ B) (k : ℕ) (theta : ℕ → V4 → F)
    (limitJets : Word → Lp F 2 ((volume : Measure V4).restrict B))
    (approx : Word → ℕ → Lp F 2 ((volume : Measure V4).restrict B))
    (hRead : ∀ word, word.length ≤ k → ∀ n,
      (fun x => approx word n x) =ᵐ[(volume : Measure V4).restrict B]
        axisOrdered word (theta n))
    (hLim : ∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (limitJets word))) :
    ∃ (localQ : Word → Lp F 2 ((volume : Measure V4).restrict Q))
      (approxQ : Word → ℕ → Lp F 2 ((volume : Measure V4).restrict Q)),
      (∀ word, (fun x => localQ word x) =ᵐ[(volume : Measure V4).restrict Q]
        fun x => limitJets word x) ∧
      ∀ word, word.length ≤ k →
        (∀ n, (fun x => approxQ word n x) =ᵐ[(volume : Measure V4).restrict Q]
          axisOrdered word (theta n)) ∧
        Tendsto (approxQ word) atTop (𝓝 (localQ word)) := by
  let μB := (volume : Measure V4).restrict B
  let μQ := (volume : Measure V4).restrict Q
  have hLe : μQ ≤ μB := Measure.restrict_mono hQB le_rfl
  have hDom : μQ ≤ (1 : ℝ≥0∞) • μB := by simpa only [one_smul] using hLe
  let R : Lp F 2 μB →L[ℝ] Lp F 2 μQ :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom
  have hLiteral (f : Lp F 2 μB) : (fun x => R f x) =ᵐ[μQ] fun x => f x :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom f
  refine ⟨fun word => R (limitJets word),fun word n => R (approx word n),(fun word => hLiteral (limitJets word)),?_⟩
  intro word hword
  refine ⟨?_,(R.continuous.tendsto (limitJets word)).comp (hLim word hword)⟩
  intro n
  exact (hLiteral (approx word n)).trans (ae_mono hLe (hRead word hword n))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
