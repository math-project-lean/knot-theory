import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores

noncomputable section
open scoped Topology ContDiff ENNReal MeasureTheory InnerProductSpace BigOperators
open Set Function MeasureTheory Filter ContinuousLinearMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore

section OrderedAxisJets

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev AxisCoeff (rank : ℕ) := EuclideanSpace ℝ (Fin rank)

variable {axisRank : ℕ}
private abbrev Word := List (Fin 4)
private abbrev ball (radius : ℝ) := Metric.ball (0 : Coord) radius
private abbrev flat (B : Set Coord) := (volume : Measure Coord).restrict B
private abbrev weighted (B : Set Coord) (ρ : Coord → ℝ) :=
  (flat B).withDensity (fun x => ENNReal.ofReal (ρ x))
private abbrev dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)
private abbrev derivIn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Coord → F) (i : Fin 4) (x : Coord) := fderiv ℝ v x (dir i)

private abbrev weightedDeriv (ρ : Coord → ℝ) (v : Coord → (AxisCoeff axisRank)) (i : Fin 4) (x : Coord) :=
  derivIn v i x + (derivIn ρ i x / ρ x) • v x

private abbrev TestOn (U : Set Coord) (v : Coord → (AxisCoeff axisRank)) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private abbrev WeakOn (M : Measure Coord)
    (D : (Coord → (AxisCoeff axisRank)) → Fin 4 → Coord → (AxisCoeff axisRank))
    (U : Set Coord) (m : ℕ) (jets : Word → Coord → (AxisCoeff axisRank)) :=
  ∀ (word : Word) (i : Fin 4), word.length < m → ∀ v, TestOn U v →
    (∫ x, inner ℝ (jets (i :: word) x) (v x) ∂M) =
      -(∫ x, inner ℝ (jets word x) (D v i x) ∂M)

private theorem scale_test {B U : Set Coord} (hB : IsOpen B) (hU : U ⊆ B)
    {c : Coord → ℝ} (hc : ContDiffOn ℝ ∞ c B)
    {v : Coord → (AxisCoeff axisRank)} (hv : TestOn U v) :
    TestOn U (fun x => c x • v x) := by
  have hs := tsupport_smul_subset_right c v
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ B
  · exact ((hc.smul hv.1.contDiffOn) x hx).contDiffAt (hB.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : (AxisCoeff axisRank)))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds
      (fun h => hx (hU (hv.2.2 h)))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private theorem density_product_deriv
    {ρ : Coord → ℝ} {v : Coord → (AxisCoeff axisRank)} {x : Coord}
    (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (hpos : 0 < ρ x) (i : Fin 4) :
    derivIn (fun y => ρ y • v y) i x = ρ x • weightedDeriv ρ v i x := by
  change fderiv ℝ (fun y => ρ y • v y) x (dir i) = _
  rw [fderiv_fun_smul hρ hv, add_apply, smul_apply, smulRight_apply]
  simp only [weightedDeriv, derivIn, smul_add, smul_smul]
  rw [show ρ x * (fderiv ℝ ρ x (dir i) / ρ x) = fderiv ℝ ρ x (dir i) by
    field_simp [hpos.ne']]

private theorem density_pair {B : Set Coord} (hB : IsOpen B)
    {ρ : Coord → ℝ} (hρ : Measurable ρ) (hpos : ∀ x ∈ B, 0 < ρ x)
    (f g h : Coord → (AxisCoeff axisRank)) (hScale : ∀ x ∈ B, ρ x • g x = h x) :
    (∫ x, inner ℝ (f x) (g x) ∂weighted B ρ) =
      ∫ x, inner ℝ (f x) (h x) ∂flat B := by
  have hFinite : ∀ᵐ x ∂flat B, ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal hFinite]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hpos x hx).le, ← hScale x hx, real_inner_smul_right]
  rfl

/-- The same jet representatives satisfy the two weak formulations on any tested open piece. -/
private theorem weak_withDensity_iff {B U : Set Coord} (hB : IsOpen B) (hU : U ⊆ B)
    {ρ : Coord → ℝ} (hρ : Measurable ρ) (hSmooth : ContDiffOn ℝ ∞ ρ B)
    (hpos : ∀ x ∈ B, 0 < ρ x) (m : ℕ) (jets : Word → Coord → (AxisCoeff axisRank)) :
    WeakOn (weighted B ρ) (weightedDeriv ρ) U m jets ↔
      WeakOn (flat B) derivIn U m jets := by
  have hρDiff (x : Coord) (hx : x ∈ B) : DifferentiableAt ℝ ρ x :=
    ((hSmooth x hx).contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)
  constructor
  · intro hWeak word i hlen v hv
    let z : Coord → (AxisCoeff axisRank) := fun x => (ρ x)⁻¹ • v x
    have hz : TestOn U z :=
      scale_test hB hU (hSmooth.inv fun x hx => (hpos x hx).ne') hv
    have hVal (x : Coord) (hx : x ∈ B) : ρ x • z x = v x := by
      simp only [z, smul_smul, mul_inv_cancel₀ (hpos x hx).ne', one_smul]
    have hDer (x : Coord) (hx : x ∈ B) : ρ x • weightedDeriv ρ z i x = derivIn v i x := by
      have he : (fun y => ρ y • z y) =ᶠ[𝓝 x] v := by
        filter_upwards [hB.mem_nhds hx] with y hy
        exact hVal y hy
      rw [← density_product_deriv (hρDiff x hx) (hz.1.differentiable (by simp) x) (hpos x hx)]
      exact congrArg (fun L : Coord →L[ℝ] (AxisCoeff axisRank) => L (dir i)) (he.fderiv_eq (𝕜 := ℝ))
    have hp := hWeak word i hlen z hz
    rwa [density_pair hB hρ hpos (jets (i :: word)) z v hVal,
      density_pair hB hρ hpos (jets word) (weightedDeriv ρ z i) (derivIn v i) hDer] at hp
  · intro hWeak word i hlen v hv
    let z : Coord → (AxisCoeff axisRank) := fun x => ρ x • v x
    have hz : TestOn U z := scale_test hB hU hSmooth hv
    have hp := hWeak word i hlen z hz
    rw [density_pair hB hρ hpos (jets (i :: word)) v z (fun _ _ => rfl),
      density_pair hB hρ hpos (jets word) (weightedDeriv ρ v i) (derivIn z i)
        (fun x hx => (density_product_deriv (hρDiff x hx)
          (hv.1.differentiable (by simp) x) (hpos x hx) i).symm)]
    exact hp

private theorem flat_le_smul_weighted {radius : ℝ} (hrad : 0 < radius) {ρ : Coord → ℝ}
    (hρ : ContinuousOn ρ (Metric.closedBall (0 : Coord) radius))
    (hpos : ∀ x ∈ Metric.closedBall (0 : Coord) radius, 0 < ρ x) :
    ∃ k : ℝ≥0∞, k ≠ ⊤ ∧ flat (ball radius) ≤ k • weighted (ball radius) ρ := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Coord) radius).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hrad.le⟩ hρ
  let a := ENNReal.ofReal (ρ x)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos x hx)).ne'
  have hLower : a • flat (ball radius) ≤ weighted (ball radius) ρ := by
    rw [← withDensity_const a]
    apply withDensity_mono
    exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
      ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hy))
  refine ⟨a⁻¹, ENNReal.inv_ne_top.mpr ha, ?_⟩
  calc
    flat (ball radius) = a⁻¹ • (a • flat (ball radius)) := by
      rw [smul_smul, ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := by gcongr

private theorem weak_congr {M : Measure Coord}
    {D : (Coord → (AxisCoeff axisRank)) → Fin 4 → Coord → (AxisCoeff axisRank)} {U : Set Coord} {m : ℕ}
    {jets native : Word → Coord → (AxisCoeff axisRank)} (h : ∀ w, jets w =ᵐ[M] native w)
    (hWeak : WeakOn M D U m native) :
    WeakOn M D U m jets := by
  intro word i hlen v hv
  have hNext := integral_congr_ae <| (h (i :: word)).mono fun x hx =>
    congrArg (fun a : (AxisCoeff axisRank) => inner ℝ a (v x)) hx
  have hPrior := integral_congr_ae <| (h word).mono fun x hx =>
    congrArg (fun a : (AxisCoeff axisRank) => inner ℝ a (D v i x)) hx
  rw [hNext, hPrior]
  exact hWeak word i hlen v hv

private theorem axis_null
    (split : Coord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)) (B : Set Coord) :
    flat B {x : Coord | (WithLp.ofLp (split x)).2 = 0} = 0 := by
  let normal : Coord →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℂ)).toContinuousLinearMap
  let K := LinearMap.ker normal.toLinearMap
  have hK : K ≠ ⊤ := by
    intro hTop
    let x := split.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℂ)))
    have hmem : x ∈ K := by rw [hTop]; trivial
    have hZero : normal x = 0 := hmem
    have hOne : normal x = 1 := by
      change (WithLp.ofLp (split (split.symm (WithLp.toLp 2
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℂ)))))).2 = 1
      simp
    exact one_ne_zero (hOne.symm.trans hZero)
  change flat B (K : Set Coord) = 0
  exact le_antisymm
    ((Measure.restrict_apply_le (s := B) (K : Set Coord)).trans
      (Measure.addHaar_submodule volume K hK).le) zero_le

private theorem compact_pair_integrable {M : Measure Coord} {f g : Coord → (AxisCoeff axisRank)}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun x => inner ℝ (f x) (g x)) M := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

/-- For a fixed initial word and direction, apply the axis extension to its entire directional tail. -/
private theorem extend_flat_jets
    (split : Coord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    {B : Set Coord} (hB : IsOpen B) (m : ℕ) (jets : Word → Lp (AxisCoeff axisRank) 2 (flat B))
    (hWeak : WeakOn (flat B) derivIn {x : Coord | x ∈ B ∧ (WithLp.ofLp (split x)).2 ≠ 0}
      m (fun word x => jets word x)) :
    WeakOn (flat B) derivIn B m (fun word x => jets word x) := by
  intro word i hlen v hv
  let tail (j : ℕ) := List.replicate j i ++ word
  let w (j : ℕ) : Coord → (AxisCoeff axisRank) := jets (tail j)
  let step : (Coord →L[ℝ] (AxisCoeff axisRank)) →L[ℝ] (AxisCoeff axisRank) := ContinuousLinearMap.apply ℝ (AxisCoeff axisRank) (dir i)
  let r := m - word.length
  have hTail (j : ℕ) : tail (j + 1) = i :: tail j := by
    simp only [tail, List.replicate_succ, List.cons_append]
  have extend := OriginalCodimensionTwoSobolevExtension.all_finite_native_weak_jets_extend_across_codimension_two
    split B (fun _ => 1) hB measurable_const continuousOn_const (fun _ _ => zero_lt_one)
    ℝ (fun _ => (AxisCoeff axisRank)) (fun _ _ => step) (fun _ _ => 0) r w
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul] at extend
  have he := extend
    (fun _ _ => ⟨continuousOn_const, continuousOn_const⟩)
    (fun j _ => Lp.memLp (jets (tail j)))
  have hComplete := (he (by
    intro j hj φ hφ hc hs
    have hLen : (tail j).length < m := by
      have hj' : j < m - word.length := hj
      simpa only [tail, List.length_append, List.length_replicate] using
        (show j + word.length < m by omega)
    have hPair := hWeak (tail j) i hLen φ ⟨hφ, hc, hs⟩
    have hφLp : MemLp φ 2 (flat B) := hφ.continuous.memLp_of_hasCompactSupport hc
    have hDLp : MemLp (derivIn φ i) 2 (flat B) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) (dir i))
    change Integrable (fun x => inner ℝ (φ x) (w (j + 1) x)) (flat B) ∧
      Integrable (fun x => inner ℝ (0 - step (fderiv ℝ φ x)) (w j x)) (flat B) ∧
      (∫ x, inner ℝ (φ x) (w (j + 1) x) ∂flat B) =
        ∫ x, inner ℝ (0 - step (fderiv ℝ φ x)) (w j x) ∂flat B
    have hNext : w (j + 1) = (fun x => jets (i :: tail j) x) := by simp [w, hTail]
    rw [hNext]
    simp only [step, ContinuousLinearMap.apply_apply, zero_sub]
    refine ⟨compact_pair_integrable hφLp (Lp.memLp _),
      compact_pair_integrable hDLp.neg (Lp.memLp _), ?_⟩
    simp only [w, ← real_inner_comm (φ _) _, inner_neg_left, integral_neg]
    rw [hPair]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => real_inner_comm _ _)).2.1
  have hzero : 0 < r := Nat.sub_pos_of_lt hlen
  have hFull := (hComplete 0 hzero v hv.1 hv.2.1 hv.2.2).2.2
  change (∫ x, inner ℝ (v x) (w (0 + 1) x) ∂flat B) =
    ∫ x, inner ℝ (0 - step (fderiv ℝ v x)) (w 0 x) ∂flat B at hFull
  rw [show w (0 + 1) = (fun x => jets (i :: word) x) by simp [w, tail],
    show w 0 = (fun x => jets word x) by simp [w, tail]] at hFull
  simp only [step, ContinuousLinearMap.apply_apply, zero_sub, inner_neg_left, integral_neg] at hFull
  calc
    (∫ x, inner ℝ (jets (i :: word) x) (v x) ∂flat B) =
        ∫ x, inner ℝ (v x) (jets (i :: word) x) ∂flat B :=
          integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    _ = _ := hFull.trans (congrArg Neg.neg
      (integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)))

open private wordSplits wordSplits_lengths list_sum_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

open private deckAct deckMix deckAvg deckAct_avg deckAct_smooth deckAct_tsupport_subset
  avgJetLp avgJetLp_coeFn avgJetLp_tendsto avgJetLp_smooth_value weak_jets_equivariant
  toPhysCLM toPhysCLM_coeFn from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores

private abbrev orderedDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : Word) (v : Coord → F) : Coord → F :=
  word.foldr (fun i f => derivIn f i) v

private theorem local_cutoff_keeps_supported_slots {rank : ℕ} {radius : ℝ}
    {Q : Set Coord} (hQ : IsCompact Q) (hQB : Q ⊆ ball radius) {m : ℕ}
    {J L : Word → Lp (AxisCoeff rank) 2 (flat (ball radius))} (χ : Coord → ℝ)
    (hSupport : ∀ w, w.length ≤ m → ∀ᵐ x ∂flat (ball radius), x ∉ Q → J w x = 0)
    (hFormula : ∀ w, w.length ≤ m →
      (fun x => L w x) =ᵐ[flat (ball radius)] fun x =>
        ((wordSplits w).map (fun p => orderedDerivative p.1 χ x • J p.2 x)).sum)
    (hOnQ : ∀ w, w.length ≤ m →
      (fun x => L w x) =ᵐ[(volume : Measure Coord).restrict Q] fun x => J w x)
    (w : Word) (hw : w.length ≤ m) : L w = J w := by
  apply Lp.ext
  have hQMeas := hQ.isClosed.measurableSet
  have hQEq : (flat (ball radius)).restrict Q = (volume : Measure Coord).restrict Q :=
    Measure.restrict_restrict_of_subset hQB
  have hin : ∀ᵐ x ∂flat (ball radius), x ∈ Q → L w x = J w x := by
    apply (ae_restrict_iff' hQMeas).mp
    rw [hQEq]
    exact hOnQ w hw
  have hsplit : ∀ᵐ x ∂flat (ball radius), ∀ p ∈ wordSplits w, x ∉ Q → J p.2 x = 0 := by
    have hAll := ((wordSplits w).toFinset).eventually_all.2 fun p hp =>
      hSupport p.2 ((wordSplits_lengths w p (List.mem_toFinset.mp hp)).2.trans hw)
    exact hAll.mono fun x hx p hp => hx p (List.mem_toFinset.mpr hp)
  filter_upwards [hin, hFormula w hw, hsplit, hSupport w hw] with x hIn hF hS h0
  by_cases h : x ∈ Q
  · exact hIn h
  · rw [hF, h0 h]
    exact list_sum_zero _ _ fun p hp => by rw [hS p hp h, smul_zero]

/-- The ordered jets are localized once and then averaged in the same deck action.
Compact support of every input slot makes the localization the literal identity. -/
private theorem compact_deck_core_keeps_supported_slots {rank : ℕ}
    (Gamma : Subgroup ((Coord ≃ₗᵢ[ℝ] Coord) × (AxisCoeff rank ≃ₗᵢ[ℝ] AxisCoeff rank)))
    [Fintype Gamma] (radius : ℝ) (hrad : 0 < radius)
    (hBox : Metric.closedBall (0 : Coord) radius ⊆
      {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi})
    (Q : Set Coord) (hQ : IsCompact Q) (hQB : Q ⊆ ball radius)
    (ρ : Coord → ℝ) (hρ : ContinuousOn ρ (Metric.closedBall (0 : Coord) radius))
    (m : ℕ) (J : Word → Lp (AxisCoeff rank) 2 (flat (ball radius)))
    (hInv : ∀ h : Gamma, deckAct h (fun x => J [] x) =ᵐ[flat (ball radius)] fun x => J [] x)
    (hWeak : WeakOn (flat (ball radius)) derivIn (ball radius) m (fun word x => J word x))
    (hSupport : ∀ word, word.length ≤ m →
      ∀ᵐ x ∂flat (ball radius), x ∉ Q → J word x = 0) :
    ∃ (v : ℕ → Coord → AxisCoeff rank)
      (L : Word → Lp (AxisCoeff rank) 2 (weighted (ball radius) ρ))
      (P : Word → ℕ → Lp (AxisCoeff rank) 2 (flat (ball radius)))
      (R : Word → ℕ → Lp (AxisCoeff rank) 2 (weighted (ball radius) ρ)),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
        tsupport (v n) ⊆ ball radius ∧ ∀ h : Gamma, deckAct h (v n) = v n) ∧
      ∀ word, word.length ≤ m →
        ((fun x => L word x) =ᵐ[weighted (ball radius) ρ] fun x => J word x) ∧
        (∀ n, (fun x => P word n x) =ᵐ[flat (ball radius)] orderedDerivative word (v n)) ∧
        Tendsto (P word) atTop (𝓝 (J word)) ∧
        (∀ n, (fun x => R word n x) =ᵐ[weighted (ball radius) ρ] orderedDerivative word (v n)) ∧
        Tendsto (R word) atTop (𝓝 (L word)) := by
  classical
  obtain ⟨χ, η, _, _, _, _, hηC, hηB, _, _, h54⟩ :=
    OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      rank (0 : Coord) radius hrad hBox Q hQ hQB
  obtain ⟨_, _, hCore⟩ := h54 m
  obtain ⟨L₀, w, P₀, hw, hWords, _⟩ := hCore J hWeak
  have hLocal (word : Word) (hlen : word.length ≤ m) : L₀ word = J word :=
    local_cutoff_keeps_supported_slots hQ hQB χ hSupport (fun w hw => (hWords w hw).1)
      (fun w hw => (hWords w hw).2.2.1) word hlen
  have hDir := fun word i hlen (v : Coord → AxisCoeff rank) hs hc hb =>
    hWeak word i hlen v ⟨hs, hc, hb⟩
  have hCard : (Fintype.card Gamma : ℝ) ≠ 0 := by
    have : Nonempty Gamma := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAvg (word : Word) (hlen : word.length ≤ m) : avgJetLp Gamma L₀ word = J word := by
    apply Lp.ext
    have hPres (h : Gamma) := weak_jets_equivariant J hInv hDir h word.length word.get hlen
    have hEvery : ∀ᵐ x ∂flat (ball radius), ∀ h : Gamma,
        (∑ a : Fin word.length → Fin 4, deckMix h word.length word.get a •
          deckAct h (fun y => J (List.ofFn a) y) x) = J word x := by
      apply ae_all_iff.mpr
      intro h
      have hh := hPres h
      rw [List.ofFn_get] at hh
      exact hh
    have hBase := avgJetLp_coeFn Gamma L₀ word
    have hRewrite (a : Fin word.length → Fin 4) : L₀ (List.ofFn a) = J (List.ofFn a) :=
      hLocal _ (by simpa only [List.length_ofFn] using hlen)
    simp_rw [hRewrite] at hBase
    filter_upwards [hBase, hEvery] with x hx hy
    rw [hx]
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hCard, one_smul]
  let v (n : ℕ) := deckAvg Gamma (w n)
  let P (word : Word) (n : ℕ) := avgJetLp Gamma (fun z => P₀ z n) word
  let bounds := (isCompact_closedBall (0 : Coord) radius).exists_bound_of_continuousOn hρ
  obtain ⟨c, hc⟩ := bounds
  let C := max 0 c
  have hC : 0 ≤ C := le_max_left _ _
  have hDensity : weighted (ball radius) ρ ≤ ENNReal.ofReal C • flat (ball radius) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      ((hc x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)))
  let toPhys := toPhysCLM (r := rank) hC hDensity
  refine ⟨v, fun w => toPhys (J w), P, fun w n => toPhys (P w n), ?_, ?_⟩
  · intro n
    have hSmooth : ContDiff ℝ ∞ (v n) :=
      (ContDiff.sum fun h _ => deckAct_smooth h (hw n).1).const_smul _
    let Kc : Set Coord := ⋃ h : Gamma, (h.val.1 : Coord → Coord) '' tsupport η
    have hKc : IsCompact Kc := isCompact_iUnion fun h => hηC.image h.val.1.continuous
    have hKcB : Kc ⊆ ball radius := by
      intro x hx
      obtain ⟨h, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      simpa only [ball, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hηB hy
    have hSupp : tsupport (v n) ⊆ Kc := by
      intro x hx
      by_contra hOut
      have each (h : Gamma) : deckAct h (w n) =ᶠ[𝓝 x] fun _ => 0 := by
        apply notMem_tsupport_iff_eventuallyEq.mp
        intro hIn
        have hs := deckAct_tsupport_subset h (w n) hIn
        have hg : (h.val.1 : Coord → Coord) '' tsupport η ⊆ Kc :=
          subset_iUnion (fun g : Gamma => (g.val.1 : Coord → Coord) '' tsupport η) h
        exact hOut ((image_mono (hw n).2.2).trans hg hs)
      have hzero : v n =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(Finset.univ : Finset Gamma).eventually_all.2 fun h _ => each h] with y hy
        change (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h (w n) y = 0
        simp only [show ∀ h : Gamma, deckAct h (w n) y = 0 from fun h => hy h (Finset.mem_univ h),
          Finset.sum_const_zero, smul_zero]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx
    exact ⟨hSmooth, hKc.of_isClosed_subset (isClosed_tsupport _) hSupp, hSupp.trans hKcB,
      fun h => deckAct_avg h (w n)⟩
  · intro word hlen
    have hLen (a : Fin word.length → Fin 4) : (List.ofFn a).length ≤ m := by
      simpa only [List.length_ofFn] using hlen
    have hVal (n : ℕ) : (fun x => P word n x) =ᵐ[flat (ball radius)]
        orderedDerivative word (v n) :=
      avgJetLp_smooth_value Gamma (fun w => P₀ w n) (w n) (hw n).1 word
        (fun a => (hWords _ (hLen a)).2.2.2.1 n)
    have hLim : Tendsto (P word) atTop (𝓝 (J word)) := by
      rw [← hAvg word hlen]
      exact avgJetLp_tendsto Gamma P₀ L₀ word fun a => (hWords _ (hLen a)).2.2.2.2
    exact ⟨toPhysCLM_coeFn hC hDensity (J word), hVal, hLim,
      fun n => (toPhysCLM_coeFn hC hDensity (P word n)).trans
        ((withDensity_absolutelyContinuous _ _).ae_le (hVal n)),
      (toPhys.continuous.tendsto _).comp hLim⟩

namespace CovariantAxisRecursion

-- This is the ordered correction recursion from AGY88 at arbitrary finite color rank.
-- In the adjoint application the color includes all the original degree slots.
variable {tensorRank : ℕ}

private abbrev EndCoeff (tensorRank : ℕ) := (AxisCoeff tensorRank) →L[ℝ] (AxisCoeff tensorRank)
private abbrev Dir := Fin 4
private abbrev Slots (k : ℕ) := Fin k → Dir
private abbrev Family (tensorRank : ℕ) := ∀ k : ℕ, Slots k → Coord → (AxisCoeff tensorRank)
private abbrev L2Family (tensorRank : ℕ) (M : Measure Coord) := ∀ k : ℕ, Slots k → Lp (AxisCoeff tensorRank) 2 M
private abbrev Connection (tensorRank : ℕ) := Dir → Coord → (EndCoeff tensorRank)
private abbrev Tangent := Coord → Dir → Dir → Dir → ℝ
private abbrev dir (i : Dir) : Coord := EuclideanSpace.single i 1
private abbrev delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (v : Coord → F) (x : Coord) := fderiv ℝ v x (dir i)
private abbrev deltaWord (w : List Dir) (v : Coord → (AxisCoeff tensorRank)) := w.foldr delta v
private abbrev TestOn (S : Set Coord) (v : Coord → (AxisCoeff tensorRank)) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S
private abbrev weightedDelta (ρ : Coord → ℝ) (i : Dir) (v : Coord → (AxisCoeff tensorRank)) (x : Coord) :=
  delta i v x + (delta i ρ x / ρ x) • v x
private abbrev pair (M : Measure Coord) (f g : Coord → (AxisCoeff tensorRank)) :=
  ∫ x, inner ℝ (f x) (g x) ∂M

private structure Window (M : Measure Coord) (B U : Set Coord) (ρ : Coord → ℝ) : Prop where
  openBall : IsOpen B
  openDomain : IsOpen U
  ballSubset : B ⊆ U
  compactClosure : IsCompact (closure B)
  closureSubset : closure B ⊆ U
  onBall : ∀ᵐ x ∂M, x ∈ B
  densitySmooth : ContDiffOn ℝ ∞ ρ B
  densityPos : ∀ x ∈ B, 0 < ρ x

private theorem derivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Coord} (hU : IsOpen U) {f : Coord → F}
    (hf : ContDiffOn ℝ ∞ f U) (i : Dir) : ContDiffOn ℝ ∞ (delta i f) U :=
  (hf.fderiv_of_isOpen hU (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiffOn_const

private theorem local_supported_test {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {f v : Coord → (AxisCoeff tensorRank)} (hf : ContDiffOn ℝ ∞ f U) (hv : TestOn S v)
    (hs : tsupport f ⊆ tsupport v) : TestOn S f := by
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : (AxisCoeff tensorRank)))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
      (fun h => hx (hSU (hv.2.2 (hs h))))] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private theorem test_operator {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {a : Coord → (EndCoeff tensorRank)} (ha : ContDiffOn ℝ ∞ a U) {v : Coord → (AxisCoeff tensorRank)}
    (hv : TestOn S v) : TestOn S (fun x => a x (v x)) := by
  apply local_supported_test hU hSU (ha.clm_apply hv.1.contDiffOn) hv
  apply closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hy
  exact hx (by change a x (v x) = 0; rw [image_eq_zero_of_notMem_tsupport hy, map_zero])

private theorem weighted_test {M : Measure Coord} {B U S : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) (hSB : S ⊆ B) {v : Coord → (AxisCoeff tensorRank)}
    (hv : TestOn S v) (i : Dir) : TestOn S (weightedDelta ρ i v) := by
  have hSmooth : ContDiffOn ℝ ∞ (weightedDelta ρ i v) B :=
    (derivative_smooth win.openBall hv.1.contDiffOn i).add
      (((derivative_smooth win.openBall win.densitySmooth i).div win.densitySmooth
        (fun x hx => (win.densityPos x hx).ne')).smul hv.1.contDiffOn)
  apply local_supported_test win.openBall hSB hSmooth hv
  exact (tsupport_add _ _).trans (union_subset
    (tsupport_fderiv_apply_subset ℝ (dir i)) (tsupport_smul_subset_right _ v))

private theorem operator_mem {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → (EndCoeff tensorRank)} (ha : ContinuousOn a U)
    {f : Coord → (AxisCoeff tensorRank)} (hf : MemLp f 2 M) : MemLp (fun x => a x (f x)) 2 M := by
  obtain ⟨K, hK⟩ := win.compactClosure.exists_bound_of_continuousOn (ha.mono win.closureSubset)
  have ham : AEStronglyMeasurable a M := by
    have hRest : M.restrict B = M := Measure.restrict_eq_self_of_ae_mem win.onBall
    rw [← hRest]
    exact (ha.mono win.ballSubset).aestronglyMeasurable win.openBall.measurableSet
  have he : Continuous (fun p : (EndCoeff tensorRank) × (AxisCoeff tensorRank) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hf.of_le_mul (c := K) (he.comp_aestronglyMeasurable (ham.prodMk hf.aestronglyMeasurable))
  filter_upwards [win.onBall] with x hx
  exact ((a x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right (hK x (subset_closure hx)) (norm_nonneg _))

private theorem pair_integrable {M : Measure Coord} {f g : Coord → (AxisCoeff tensorRank)}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun x => inner ℝ (f x) (g x)) M := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem pair_left {M : Measure Coord} {f f' g : Coord → (AxisCoeff tensorRank)}
    (h : f =ᵐ[M] f') : pair M f g = pair M f' g :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun a => inner ℝ a (g x)) hx)

private theorem pair_right {M : Measure Coord} {f g g' : Coord → (AxisCoeff tensorRank)}
    (h : g =ᵐ[M] g') : pair M f g = pair M f g' :=
  integral_congr_ae (h.mono fun x hx => congrArg (inner ℝ (f x)) hx)

private theorem pair_add_left {M : Measure Coord} {f g v : Coord → (AxisCoeff tensorRank)}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => f x + g x) v = pair M f v + pair M g v := by
  simp only [pair, inner_add_left]
  exact integral_add (pair_integrable hf hv) (pair_integrable hg hv)

private theorem pair_add_right {M : Measure Coord} {f v w : Coord → (AxisCoeff tensorRank)}
    (hf : MemLp f 2 M) (hv : MemLp v 2 M) (hw : MemLp w 2 M) :
    pair M f (fun x => v x + w x) = pair M f v + pair M f w := by
  simp only [pair, inner_add_right]
  exact integral_add (pair_integrable hf hv) (pair_integrable hf hw)

private theorem pair_sum {M : Measure Coord} {n : ℕ}
    {f : Fin n → Coord → (AxisCoeff tensorRank)} {v : Coord → (AxisCoeff tensorRank)}
    (hf : ∀ j, MemLp (f j) 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => ∑ j, f j x) v = ∑ j, pair M (f j) v := by
  simp only [pair, sum_inner]
  exact integral_finsetSum _ (fun j _ => pair_integrable (hf j) hv)

private structure WeakPair (M : Measure Coord) (ρ : Coord → ℝ)
    (S : Set Coord) (i : Dir) (f g : Coord → (AxisCoeff tensorRank)) : Prop where
  mem_val : MemLp f 2 M
  mem_deriv : MemLp g 2 M
  eqn : ∀ v, TestOn S v → pair M g v = -pair M f (weightedDelta ρ i v)

private theorem WeakPair.congr {M : Measure Coord} {ρ : Coord → ℝ} {S : Set Coord}
    {i : Dir} {f g f' g' : Coord → (AxisCoeff tensorRank)} (h : WeakPair M ρ S i f g)
    (hf : f =ᵐ[M] f') (hg : g =ᵐ[M] g') : WeakPair M ρ S i f' g' := by
  refine ⟨h.mem_val.ae_eq hf, h.mem_deriv.ae_eq hg, fun v hv => ?_⟩
  rw [← pair_left hf, ← pair_left hg]
  exact h.eqn v hv

private theorem WeakPair.add {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {f g df dg : Coord → (AxisCoeff tensorRank)}
    (h : WeakPair M ρ S i f df) (h' : WeakPair M ρ S i g dg) :
    WeakPair M ρ S i (fun x => f x + g x) (fun x => df x + dg x) := by
  refine ⟨h.mem_val.add h'.mem_val, h.mem_deriv.add h'.mem_deriv, fun v hv => ?_⟩
  have ht := weighted_test win hSB hv i
  rw [pair_add_left h.mem_deriv h'.mem_deriv (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_add_left h.mem_val h'.mem_val (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1),
    h.eqn v hv, h'.eqn v hv, neg_add]

private theorem WeakPair.sum {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {n : ℕ} {f g : Fin n → Coord → (AxisCoeff tensorRank)} (h : ∀ j, WeakPair M ρ S i (f j) (g j)) :
    WeakPair M ρ S i (fun x => ∑ j, f j x) (fun x => ∑ j, g j x) := by
  have hf (j : Fin n) := (h j).mem_val
  have hg (j : Fin n) := (h j).mem_deriv
  refine ⟨memLp_finsetSum _ (fun j _ => hf j), memLp_finsetSum _ (fun j _ => hg j), fun v hv => ?_⟩
  have ht := weighted_test win hSB hv i
  rw [pair_sum hg (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_sum hf (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => (h j).eqn v hv)

private def realAdjoint : (EndCoeff tensorRank) →L[ℝ] (EndCoeff tensorRank) := by
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := (AxisCoeff tensorRank)) (F := (AxisCoeff tensorRank))
  refine { toFun := fun a => e a, map_add' := e.map_add, map_smul' := ?_, cont := e.continuous }
  intro c a
  simp

private theorem adjoint_pair (M : Measure Coord) (a : Coord → (EndCoeff tensorRank))
    (f v : Coord → (AxisCoeff tensorRank)) :
    pair M f (fun x => realAdjoint (a x) (v x)) = pair M (fun x => a x (f x)) v :=
  integral_congr_ae (Eventually.of_forall fun x => (a x).adjoint_inner_right (f x) (v x))

private theorem weighted_adjoint_derivative {ρ : Coord → ℝ} {a : Coord → (EndCoeff tensorRank)}
    {v : Coord → (AxisCoeff tensorRank)} {x : Coord} (ha : DifferentiableAt ℝ a x)
    (hv : DifferentiableAt ℝ v x) (i : Dir) :
    weightedDelta ρ i (fun y => realAdjoint (a y) (v y)) x =
      realAdjoint (a x) (weightedDelta ρ i v x) + realAdjoint (delta i a x) (v x) := by
  have hD := ((realAdjoint.hasFDerivAt.comp x ha.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv
  have hDir : delta i (fun y => realAdjoint (a y) (v y)) x =
      realAdjoint (a x) (delta i v x) + realAdjoint (delta i a x) (v x) :=
    DFunLike.congr_fun hD (dir i)
  simp only [weightedDelta, hDir, map_add, map_smul]
  abel

private theorem WeakPair.apply_coefficient {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {f df : Coord → (AxisCoeff tensorRank)} (h : WeakPair M ρ S i f df)
    {a : Coord → (EndCoeff tensorRank)} (ha : ContDiffOn ℝ ∞ a U) :
    WeakPair M ρ S i (fun x => a x (f x))
      (fun x => a x (df x) + delta i a x (f x)) := by
  have hd := derivative_smooth win.openDomain ha i
  have hfa := operator_mem win ha.continuousOn h.mem_val
  have hdfa := operator_mem win ha.continuousOn h.mem_deriv
  have hfda := operator_mem win hd.continuousOn h.mem_val
  refine ⟨hfa, hdfa.add hfda, fun v hv => ?_⟩
  have hSU := hSB.trans win.ballSubset
  have haA : ContDiffOn ℝ ∞ (fun x => realAdjoint (a x)) U := realAdjoint.contDiff.comp_contDiffOn ha
  have hdA : ContDiffOn ℝ ∞ (fun x => realAdjoint (delta i a x)) U :=
    realAdjoint.contDiff.comp_contDiffOn hd
  have hTest := test_operator win.openDomain hSU haA hv
  have hTestD := weighted_test win hSB hv i
  have hV := hv.1.continuous.memLp_of_hasCompactSupport (μ := M) (p := 2) hv.2.1
  have hL := operator_mem win haA.continuousOn
    (hTestD.1.continuous.memLp_of_hasCompactSupport (μ := M) (p := 2) hTestD.2.1)
  have hR := operator_mem win hdA.continuousOn hV
  have hEq : weightedDelta ρ i (fun x => realAdjoint (a x) (v x)) =ᵐ[M]
      (fun x => realAdjoint (a x) (weightedDelta ρ i v x) + realAdjoint (delta i a x) (v x)) := by
    filter_upwards [win.onBall] with x hx
    have hxu := win.ballSubset hx
    exact weighted_adjoint_derivative
      (((ha x hxu).contDiffAt (win.openDomain.mem_nhds hxu)).differentiableAt (by simp))
      (hv.1.differentiable (by simp) x) i
  have hWeak := h.eqn _ hTest
  rw [pair_right hEq, pair_add_right h.mem_val hL hR, adjoint_pair M a df v,
    adjoint_pair M a f (weightedDelta ρ i v), adjoint_pair M (delta i a) f v] at hWeak
  rw [pair_add_left hdfa hfda hV]
  linarith

private theorem weighted_finite {radius : ℝ} {ρ : Coord → ℝ}
    (hρ : ContinuousOn ρ (Metric.closedBall (0 : Coord) radius)) :
    IsFiniteMeasure (((volume : Measure Coord).restrict (Metric.ball 0 radius)).withDensity
      (fun x => ENNReal.ofReal (ρ x))) := by
  let B := Metric.ball (0 : Coord) radius
  let μ := (volume : Measure Coord).restrict B
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (Metric.ball_subset_closedBall (x := (0 : Coord)) (ε := radius))).trans_lt
      ((isCompact_closedBall (0 : Coord) radius).measure_lt_top)).ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord) radius).exists_bound_of_continuousOn hρ
  have hLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal C • μ := by
    rw [← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self (ρ x)).trans (hC x (Metric.ball_subset_closedBall hx))))
  refine ⟨?_⟩
  exact (hLe Set.univ).trans_lt (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))



/-- A finite linear formula in the stored covariant or ordinary slots. -/
private inductive Formula (tensorRank : ℕ) where
  | slot (k : ℕ) (w : Slots k)
  | add (p q : (Formula tensorRank))
  | apply (a : Coord → (EndCoeff tensorRank)) (p : (Formula tensorRank))
  | sum (n : ℕ) (p : Fin n → (Formula tensorRank))

private def Formula.eval : (Formula tensorRank) → (Family tensorRank) → Coord → (AxisCoeff tensorRank)
  | .slot k w, T => T k w
  | .add p q, T => fun x => p.eval T x + q.eval T x
  | .apply a p, T => fun x => a x (p.eval T x)
  | .sum n p, T => fun x => ∑ j : Fin n, (p j).eval T x

private inductive Legal (U : Set Coord) (n : ℕ) : (Formula tensorRank) → Prop where
  | slot (k : ℕ) (w : Slots k) (hk : k ≤ n) : Legal U n (.slot k w)
  | add {p q} : Legal U n p → Legal U n q → Legal U n (.add p q)
  | apply {a p} : ContDiffOn ℝ ∞ a U → Legal U n p → Legal U n (.apply a p)
  | sum {s : ℕ} {p : Fin s → (Formula tensorRank)} : (∀ j, Legal U n (p j)) → Legal U n (.sum s p)

private def Formula.deriv (step : Dir → (k : ℕ) → Slots k → (Formula tensorRank)) (i : Dir) :
    (Formula tensorRank) → (Formula tensorRank)
  | .slot k w => step i k w
  | .add p q => .add (p.deriv step i) (q.deriv step i)
  | .apply a p => .add (.apply a (p.deriv step i)) (.apply (delta i a) p)
  | .sum n p => .sum n (fun j => (p j).deriv step i)

private theorem Legal.raise {U : Set Coord} {n m : ℕ} {p : (Formula tensorRank)}
    (hp : Legal U n p) (hnm : n ≤ m) : Legal U m p := by
  induction hp with
  | slot k w hk => exact .slot k w (hk.trans hnm)
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha _ ih => exact .apply ha ih
  | sum _ ih => exact .sum ih

private theorem Legal.derive {U : Set Coord} {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    (hU : IsOpen U) {step : Dir → (k : ℕ) → Slots k → (Formula tensorRank)} {i : Dir}
    (hs : ∀ k, k ≤ n → ∀ w, Legal U (n+1) (step i k w)) :
    Legal U (n+1) (p.deriv step i) := by
  induction hp with
  | slot k w hk => exact hs k hk w
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha hp ih =>
      exact .add (.apply ha ih) (.apply (derivative_smooth hU ha i) (hp.raise (Nat.le_succ n)))
  | sum _ ih => exact .sum ih

private theorem eval_mem {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    (T : L2Family tensorRank M) : MemLp (p.eval (fun k w x => T k w x)) 2 M := by
  induction hp with
  | slot k w _ => exact Lp.memLp (T k w)
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact operator_mem win ha.continuousOn ih
  | sum _ ih => exact memLp_finsetSum _ (fun j _ => ih j)

private def value {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    (T : L2Family tensorRank M) : Lp (AxisCoeff tensorRank) 2 M :=
  (eval_mem win hp T).toLp (p.eval (fun k w x => T k w x))

private theorem value_ae {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    (T : L2Family tensorRank M) :
    (fun x => value win hp T x) =ᵐ[M] p.eval (fun k w x => T k w x) :=
  (eval_mem win hp T).coeFn_toLp

private theorem eval_agrees {M : Measure Coord} {U : Set Coord} {n : ℕ} {p : (Formula tensorRank)}
    (hp : Legal U n p) {T S : (Family tensorRank)} (hTS : ∀ k, k ≤ n → ∀ w, T k w =ᵐ[M] S k w) :
    p.eval T =ᵐ[M] p.eval S := by
  induction hp with
  | slot k w hk => exact hTS k hk w
  | add _ _ ih ih' =>
      filter_upwards [ih, ih'] with x hx hy
      simp only [Formula.eval, hx, hy]
  | apply _ _ ih =>
      filter_upwards [ih] with x hx
      simp only [Formula.eval, hx]
  | sum _ ih =>
      filter_upwards [ae_all_iff.2 ih] with x hx
      exact Finset.sum_congr rfl (fun j _ => hx j)

private theorem eval_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p) {T : (Family tensorRank)} {i : Dir}
    {step : Dir → (k : ℕ) → Slots k → (Formula tensorRank)}
    (h : ∀ k, k ≤ n → ∀ w, WeakPair M ρ S i (T k w) ((step i k w).eval T)) :
    WeakPair M ρ S i (p.eval T) ((p.deriv step i).eval T) := by
  induction hp with
  | slot k w hk => exact h k hk w
  | add _ _ ih ih' => exact ih.add win hSB ih'
  | apply ha _ ih => exact ih.apply_coefficient win hSB ha
  | sum _ ih => exact WeakPair.sum win hSB ih

private theorem eval_smooth {U : Set Coord} {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    {T : (Family tensorRank)} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U) :
    ContDiffOn ℝ ∞ (p.eval T) U := by
  induction hp with
  | slot k w hk => exact ht k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact ha.clm_apply ih
  | sum _ ih => exact ContDiffOn.sum (fun j _ => ih j)

private theorem eval_deriv {U : Set Coord} {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    (hU : IsOpen U) {T : (Family tensorRank)} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U)
    {i : Dir} {step : Dir → (k : ℕ) → Slots k → (Formula tensorRank)}
    (hs : ∀ k, k ≤ n → ∀ w x, x ∈ U → delta i (T k w) x = (step i k w).eval T x)
    {x : Coord} (hx : x ∈ U) :
    delta i (p.eval T) x = (p.deriv step i).eval T x := by
  have diffAt {f : Coord → (AxisCoeff tensorRank)} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  induction hp with
  | slot k w hk => exact hs k hk w x hx
  | @add p q hp hq ih ih' =>
      change fderiv ℝ (fun y => p.eval T y + q.eval T y) x (dir i) = _
      rw [fderiv_fun_add (diffAt (eval_smooth hp ht)) (diffAt (eval_smooth hq ht)),
        add_apply]
      change delta i (p.eval T) x + delta i (q.eval T) x = _
      rw [ih, ih']
      rfl
  | @apply a p ha hp ih =>
      have hAd : DifferentiableAt ℝ a x :=
        ((ha x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun y => a y (p.eval T y)) x (dir i) = _
      rw [fderiv_clm_apply hAd (diffAt (eval_smooth hp ht)), add_apply]
      change a x (delta i (p.eval T) x) + delta i a x (p.eval T x) = _
      rw [ih]
      rfl
  | @sum s p hp ih =>
      change fderiv ℝ (fun y => ∑ j : Fin s, (p j).eval T y) x (dir i) = _
      rw [fderiv_fun_sum (fun j _ => diffAt (eval_smooth (hp j) ht)), sum_apply]
      exact Finset.sum_congr rfl (fun j _ => ih j)

private def coefficientLp {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → (EndCoeff tensorRank)} (ha : ContinuousOn a U)
    (f : Lp (AxisCoeff tensorRank) 2 M) : Lp (AxisCoeff tensorRank) 2 M :=
  (operator_mem win ha (Lp.memLp f)).toLp (fun x => a x (f x))

private theorem coefficientLp_ae {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → (EndCoeff tensorRank)} (ha : ContinuousOn a U)
    (f : Lp (AxisCoeff tensorRank) 2 M) : (fun x => coefficientLp win ha f x) =ᵐ[M] fun x => a x (f x) :=
  (operator_mem win ha (Lp.memLp f)).coeFn_toLp

private theorem coefficientLp_continuous {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → (EndCoeff tensorRank)} (ha : ContinuousOn a U) :
    Continuous (coefficientLp win ha) := by
  obtain ⟨K, hK⟩ := win.compactClosure.exists_bound_of_continuousOn (ha.mono win.closureSubset)
  let R : NNReal := ⟨max K 0, le_max_right _ _⟩
  have hBound : ∀ᵐ x ∂M, ‖a x‖ ≤ (R : ℝ) :=
    win.onBall.mono fun x hx => (hK x (subset_closure hx)).trans (le_max_left _ _)
  apply (show LipschitzWith R (coefficientLp win ha) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let y := coefficientLp win ha f - coefficientLp win ha g
  let z := f - g
  have hyz : ∀ᵐ x ∂M, ‖y x‖ ≤ (R : ℝ) * ‖z x‖ := by
    filter_upwards [hBound, Lp.coeFn_sub (coefficientLp win ha f) (coefficientLp win ha g),
      Lp.coeFn_sub f g, coefficientLp_ae win ha f, coefficientLp_ae win ha g] with x hb hy hz hf hg
    change ‖(coefficientLp win ha f - coefficientLp win ha g) x‖ ≤ (R : ℝ) * ‖(f - g) x‖
    rw [hy, hz, Pi.sub_apply, Pi.sub_apply, hf, hg, ← map_sub]
    exact ((a x).le_opNorm (f x - g x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable y) hyz 2
  have hFinite : ENNReal.ofReal (R : ℝ) * eLpNorm z 2 M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp z).eLpNorm_ne_top
  rw [dist_eq_norm, dist_eq_norm]
  change ‖y‖ ≤ (R : ℝ) * ‖z‖
  rw [Lp.norm_def, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal (R : ℝ) * eLpNorm z 2 M).toReal := ENNReal.toReal_mono hFinite hE
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (R : ℝ) from R.property)]

private theorem value_tendsto {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : (Formula tensorRank)} (hp : Legal U n p)
    {T : ℕ → L2Family tensorRank M} {L : L2Family tensorRank M}
    (h : ∀ k, k ≤ n → ∀ w, Tendsto (fun j => T j k w) atTop (𝓝 (L k w))) :
    Tendsto (fun j => value win hp (T j)) atTop (𝓝 (value win hp L)) := by
  induction hp with
  | slot k w hk =>
      have hv (S : L2Family tensorRank M) : value win (.slot k w hk) S = S k w :=
        Lp.ext (value_ae win (.slot k w hk) S)
      simpa only [hv] using h k hk w
  | @add p q hp hq ih ih' =>
      have hv (S : L2Family tensorRank M) :
          value win (.add hp hq) S = value win hp S + value win hq S := by
        apply Lp.ext
        filter_upwards [value_ae win (.add hp hq) S, value_ae win hp S, value_ae win hq S,
          Lp.coeFn_add (value win hp S) (value win hq S)] with x hx hy hz hSum
        simpa only [Pi.add_apply, hy, hz, Formula.eval, hSum] using hx
      simpa only [hv] using ih.add ih'
  | @apply a p ha hp ih =>
      have hv (S : L2Family tensorRank M) :
          value win (.apply ha hp) S = coefficientLp win ha.continuousOn (value win hp S) := by
        apply Lp.ext
        filter_upwards [value_ae win (.apply ha hp) S, value_ae win hp S,
          coefficientLp_ae win ha.continuousOn (value win hp S)] with x hx hy hz
        simpa only [Formula.eval, hz, hy] using hx
      rw [show (fun j => value win (.apply ha hp) (T j)) =
        (fun j => coefficientLp win ha.continuousOn (value win hp (T j))) from funext (fun j => hv (T j)),
        hv L]
      exact ((coefficientLp_continuous win ha.continuousOn).tendsto _).comp ih
  | @sum s p hp ih =>
      have hv (S : L2Family tensorRank M) : value win (.sum hp) S = ∑ j, value win (hp j) S := by
        apply Lp.ext
        filter_upwards [value_ae win (.sum hp) S, ae_all_iff.2 (fun j => value_ae win (hp j) S),
          Lp.coeFn_finsetSum Finset.univ (fun j => value win (hp j) S)] with x hx hy hz
        rw [hx, hz, Finset.sum_apply]
        exact Finset.sum_congr rfl (fun j _ => (hy j).symm)
      simpa only [hv] using tendsto_finsetSum Finset.univ (fun j _ => ih j)



private abbrev minusId : (EndCoeff tensorRank) := -(ContinuousLinearMap.id ℝ (AxisCoeff tensorRank))

private abbrev correction (C : (Connection tensorRank)) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (T : Slots k → (AxisCoeff tensorRank)) (x : Coord) :=
  C i x (T w) -
    ∑ l : Fin k, ∑ j : Dir, Γ x i (w l) j • T (Function.update w l j)

private def correctionFormula (C : (Connection tensorRank)) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → (Formula tensorRank)) : (Formula tensorRank) :=
  .add (.apply (C i) (base w))
    (.apply (fun _ => minusId) (.sum k (fun l => .sum 4 (fun j =>
      .apply (fun x => Γ x i (w l) j • ContinuousLinearMap.id ℝ (AxisCoeff tensorRank))
        (base (Function.update w l j))))))

private theorem correction_eval (C : (Connection tensorRank)) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → (Formula tensorRank)) (T : (Family tensorRank)) (x : Coord) :
    (correctionFormula C Γ k i w base).eval T x =
      correction C Γ k i w (fun a => (base a).eval T x) x := by
  simp only [correctionFormula, Formula.eval, minusId, neg_apply, id_apply, smul_apply,
    sub_eq_add_neg]

private theorem correction_legal {U : Set Coord} {n : ℕ} {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (k : ℕ) (i : Dir) (w : Slots k) {base : Slots k → (Formula tensorRank)}
    (hb : ∀ a, Legal U n (base a)) : Legal U n (correctionFormula C Γ k i w base) := by
  refine .add (.apply (hC i) (hb w)) (.apply contDiffOn_const (.sum fun l =>
    .sum fun j => .apply ?_ (hb (Function.update w l j))))
  exact ((contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hΓ i) (w l)) j).smul
    contDiffOn_const)

private def covStep (C : (Connection tensorRank)) (Γ : Tangent) (i : Dir) (k : ℕ) (w : Slots k) : (Formula tensorRank) :=
  .add (.slot (k+1) (Fin.cons i w))
    (.apply (fun _ => minusId) (correctionFormula C Γ k i w (Formula.slot k)))

private abbrev plainStep (i : Dir) (k : ℕ) (w : Slots k) : (Formula tensorRank) :=
  .slot (k+1) (Fin.cons i w)

private theorem covStep_legal {U : Set Coord} {n : ℕ} {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (i : Dir) (k : ℕ) (hk : k ≤ n) (w : Slots k) :
    Legal U (n+1) (covStep C Γ i k w) :=
  .add (.slot (k+1) (Fin.cons i w) (Nat.succ_le_succ hk))
    (.apply contDiffOn_const (correction_legal hC hΓ k i w
      (fun a => .slot k a (hk.trans (Nat.le_succ n)))))

private abbrev CovWeak (M : Measure Coord) (ρ : Coord → ℝ) (S : Set Coord)
    (C : (Connection tensorRank)) (Γ : Tangent) (m : ℕ) (T : (Family tensorRank)) :=
  ∀ k, k < m → ∀ (i : Dir) (w : Slots k) (v : Coord → (AxisCoeff tensorRank)), TestOn S v →
    pair M (T (k+1) (Fin.cons i w)) v =
      -pair M (T k w) (weightedDelta ρ i v) +
        pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v

private theorem covStep_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} (T : L2Family tensorRank M) (hT : CovWeak M ρ S C Γ m (fun k w x => T k w x))
    (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
    WeakPair M ρ S i (T k w) ((covStep C Γ i k w).eval (fun k w x => T k w x)) := by
  let f : (Family tensorRank) := fun k w x => T k w x
  let p := correctionFormula C Γ k i w (Formula.slot k)
  have hCorr : MemLp (p.eval f) 2 M :=
    eval_mem win (correction_legal hC hΓ k i w (fun a => .slot k a le_rfl)) T
  refine ⟨Lp.memLp _, eval_mem win (covStep_legal hC hΓ i k le_rfl w) T, fun v hv => ?_⟩
  have hTest : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  change pair M (fun x => T (k+1) (Fin.cons i w) x + -(p.eval f x)) v = _
  have hTop : MemLp (fun x => T (k+1) (Fin.cons i w) x) 2 M := Lp.memLp _
  have hNeg : MemLp (fun x => -(p.eval f x)) 2 M := hCorr.neg
  rw [pair_add_left hTop hNeg hTest]
  have hMinus : pair M (fun x => -(p.eval f x)) v = -pair M (p.eval f) v := by
    simp only [pair, inner_neg_left]
    exact integral_neg _
  have hOld := hT k hk i w v hv
  change pair M (T (k+1) (Fin.cons i w)) v =
    -pair M (T k w) (weightedDelta ρ i v) +
      pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v at hOld
  rw [hMinus, hOld]
  have hCorrEq : pair M (p.eval f) v =
      pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v :=
    pair_left (Eventually.of_forall (correction_eval C Γ k i w _ f))
  rw [hCorrEq, add_neg_cancel_right]

private def forward (C : (Connection tensorRank)) (Γ : Tangent) : (k : ℕ) → Slots k → (Formula tensorRank)
  | 0, w => .slot 0 w
  | k+1, w => (forward C Γ k (Fin.tail w)).deriv (covStep C Γ) (w 0)

private def reverse (C : (Connection tensorRank)) (Γ : Tangent) : (k : ℕ) → Slots k → (Formula tensorRank)
  | 0, w => .slot 0 w
  | k+1, w => .add ((reverse C Γ k (Fin.tail w)).deriv plainStep (w 0))
      (correctionFormula C Γ k (w 0) (Fin.tail w) (reverse C Γ k))

private theorem forward_legal {U : Set Coord} (hU : IsOpen U) {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (forward C Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact (ih (Fin.tail w)).derive hU (fun s hs a => covStep_legal hC hΓ (w 0) s hs a)

private theorem reverse_legal {U : Set Coord} (hU : IsOpen U) {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (reverse C Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact .add ((ih (Fin.tail w)).derive hU (fun s hs a =>
        .slot (s+1) (Fin.cons (w 0) a) (Nat.succ_le_succ hs)))
        ((correction_legal hC hΓ k (w 0) (Fin.tail w) ih).raise (Nat.le_succ k))

private theorem forward_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B) {C : (Connection tensorRank)} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} (T : L2Family tensorRank M) (hT : CovWeak M ρ S C Γ m (fun k w x => T k w x))
    (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
    WeakPair M ρ S i
      ((forward C Γ k w).eval (fun k w x => T k w x))
      ((forward C Γ (k+1) (Fin.cons i w)).eval (fun k w x => T k w x)) := by
  have h := eval_weak win hSB (forward_legal win.openDomain hC hΓ k w)
    (step := covStep C Γ) (i := i) (fun s hs a => covStep_weak win hC hΓ T hT s (hs.trans_lt hk) i a)
  simpa only [forward, Fin.cons_zero, Fin.tail_cons] using h

private theorem cons_get (i : Dir) (w : List Dir) : (i :: w).get = Fin.cons i w.get := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · rfl
  · rfl

private def covDerivative (C : (Connection tensorRank)) (Γ : Tangent) :
    (k : ℕ) → (Coord → (AxisCoeff tensorRank)) → Slots k → Coord → (AxisCoeff tensorRank)
  | 0, v, _ => v
  | k+1, v, w => fun x =>
      delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x +
        correction C Γ k (w 0) (Fin.tail w) (fun a => covDerivative C Γ k v a x) x

private theorem deltaWord_smooth (v : Coord → (AxisCoeff tensorRank)) (hv : ContDiff ℝ ∞ v)
    (w : List Dir) : ContDiff ℝ ∞ (deltaWord w v) := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
      exact (ih.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private theorem reverse_smooth_value {U : Set Coord} (hU : IsOpen U)
    {C : (Connection tensorRank)} {Γ : Tangent} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (v : Coord → (AxisCoeff tensorRank)) (hv : ContDiff ℝ ∞ v) :
    ∀ (k : ℕ) (w : Slots k) x, x ∈ U →
      (reverse C Γ k w).eval (fun _ a => deltaWord (List.ofFn a) v) x = covDerivative C Γ k v w x := by
  let F : (Family tensorRank) := fun _ a => deltaWord (List.ofFn a) v
  have hSmooth (k : ℕ) (w : Slots k) : ContDiffOn ℝ ∞ (F k w) U :=
    (deltaWord_smooth v hv (List.ofFn w)).contDiffOn
  have hPlain (i : Dir) (k : ℕ) (w : Slots k) (x : Coord) :
      delta i (F k w) x = (plainStep i k w).eval F x := by
    simp [F, Formula.eval]
  intro k
  induction k with
  | zero =>
      intro w x hx
      change deltaWord (List.ofFn w) v x = v x
      simp
  | succ k ih =>
      intro w x hx
      let p := reverse C Γ k (Fin.tail w)
      have hDiff := eval_deriv (reverse_legal hU hC hΓ k (Fin.tail w)) hU
        (T := F) (fun s _ a => hSmooth s a) (step := plainStep) (i := w 0)
        (fun s _ a y _ => hPlain (w 0) s a y) hx
      have hg : p.eval F =ᶠ[𝓝 x] covDerivative C Γ k v (Fin.tail w) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih (Fin.tail w) y hy
      have hD : delta (w 0) (p.eval F) x =
          delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x :=
        congrArg (fun L : Coord →L[ℝ] (AxisCoeff tensorRank) => L (dir (w 0))) (hg.fderiv_eq (𝕜 := ℝ))
      have hA : (fun a => (reverse C Γ k a).eval F x) =
          (fun a => covDerivative C Γ k v a x) := funext (fun a => ih a x hx)
      change (p.deriv plainStep (w 0)).eval F x +
        (correctionFormula C Γ k (w 0) (Fin.tail w) (reverse C Γ k)).eval F x = _
      rw [← hDiff, hD, correction_eval, hA]
      rfl

private theorem same_of_pairs {M : Measure Coord} {S : Set Coord}
    (separate : ∀ f : Coord → (AxisCoeff tensorRank), MemLp f 2 M →
      (∀ v, TestOn S v → pair M f v = 0) → ∀ᵐ x ∂M, f x = 0)
    [IsFiniteMeasure M] {f g : Coord → (AxisCoeff tensorRank)}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M)
    (h : ∀ v, TestOn S v → pair M f v = pair M g v) : f =ᵐ[M] g := by
  have he := separate (fun x => f x - g x) (hf.sub hg) (by
    intro v hv
    have hvLp : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    simp only [pair, inner_sub_left]
    rw [integral_sub (pair_integrable hf hvLp) (pair_integrable hg hvLp)]
    change pair M f v - pair M g v = 0
    rw [h v hv, sub_self])
  exact he.mono (fun x hx => sub_eq_zero.mp hx)

private theorem reverse_recovers {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    (separate : ∀ f : Coord → (AxisCoeff tensorRank), MemLp f 2 M →
      (∀ v, TestOn S v → pair M f v = 0) → ∀ᵐ x ∂M, f x = 0)
    {C : (Connection tensorRank)} {Γ : Tangent} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {m : ℕ} (X T : L2Family tensorRank M)
    (hZero : ∀ w, (fun x => X 0 w x) =ᵐ[M] fun x => T 0 w x)
    (hPlain : ∀ k, k < m → ∀ i w, WeakPair M ρ S i (X k w) (X (k+1) (Fin.cons i w)))
    (hCov : CovWeak M ρ S C Γ m (fun k w x => T k w x)) :
    ∀ k, k ≤ m → ∀ w, (reverse C Γ k w).eval (fun k w x => X k w x) =ᵐ[M] fun x => T k w x := by
  let F : (Family tensorRank) := fun k w x => X k w x
  intro k
  induction k with
  | zero => intro _ w; exact hZero w
  | succ k ih =>
      intro hk w
      let i := w 0
      let a := Fin.tail w
      have hw : Fin.cons i a = w := Fin.cons_self_tail w
      have hkm : k < m := Nat.lt_of_succ_le hk
      let p := reverse C Γ k a
      let c := correctionFormula C Γ k i a (reverse C Γ k)
      have hP := eval_weak win hSB (reverse_legal win.openDomain hC hΓ k a)
        (step := plainStep) (i := i) (T := F)
        (fun s hs z => hPlain s (hs.trans_lt hkm) i z)
      have hCmem : MemLp (c.eval F) 2 M :=
        eval_mem win (correction_legal hC hΓ k i a (reverse_legal win.openDomain hC hΓ k)) X
      have hCeq : c.eval F =ᵐ[M] fun x => correction C Γ k i a (fun z => T k z x) x := by
        have ha : ∀ z : Slots k, (reverse C Γ k z).eval F =ᵐ[M] fun x => T k z x :=
          ih hkm.le
        filter_upwards [ae_all_iff.2 ha] with x hx
        change (correctionFormula C Γ k i a (reverse C Γ k)).eval F x = _
        rw [correction_eval, show (fun z => (reverse C Γ k z).eval F x) = (fun z => T k z x)
          from funext hx]
      apply same_of_pairs separate (eval_mem win (reverse_legal win.openDomain hC hΓ _ w) X)
        (Lp.memLp (T (k+1) w))
      intro v hv
      have hvLp : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
      change pair M (fun x => (p.deriv plainStep i).eval F x + c.eval F x) v =
        pair M (T (k+1) w) v
      rw [pair_add_left hP.mem_deriv hCmem hvLp, hP.eqn v hv,
        pair_left (ih hkm.le a), pair_left hCeq, ← hw]
      exact (hCov k hkm i a v hv).symm

private theorem formula_zero {U : Set Coord} {n : ℕ} {p : Formula tensorRank}
    (hp : Legal U n p) (x : Coord) : p.eval (fun _ _ _ => 0) x = 0 := by
  induction hp with
  | slot k w hk => rfl
  | add _ _ ih ih' => simp only [Formula.eval, ih, ih', add_zero]
  | apply _ _ ih => simp only [Formula.eval, ih, map_zero]
  | sum _ ih => simp only [Formula.eval, ih, Finset.sum_const_zero]

open private isometry_preimage_ball isometry_measurePreserving_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores

/-- All orders converge in the original positive density, with the same
covariant slots globally whenever those slots already have compact support. -/
private theorem compact_covariant_axis_approximation
    (Gamma : Subgroup ((Coord ≃ₗᵢ[ℝ] Coord) ×
      ((AxisCoeff tensorRank) ≃ₗᵢ[ℝ] (AxisCoeff tensorRank)))) [Fintype Gamma]
    (radius : ℝ) (hr : 0 < radius)
    (hBox : Metric.closedBall (0 : Coord) radius ⊆
      {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi})
    (split : Coord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (Q : Set Coord) (hQ : IsCompact Q) (hQB : Q ⊆ ball radius)
    (ρ : Coord → ℝ) (hρ : Measurable ρ) (hρSmooth : ContDiffOn ℝ ∞ ρ (ball radius))
    (hρClosed : ContinuousOn ρ (Metric.closedBall (0 : Coord) radius))
    (hPos : ∀ x ∈ Metric.closedBall (0 : Coord) radius, 0 < ρ x)
    (U : Set Coord) (hU : IsOpen U) (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    (C : Connection tensorRank) (Γ : Tangent)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (m : ℕ) (T : L2Family tensorRank (weighted (ball radius) ρ))
    (hInv : ∀ g : Gamma, deckAct g (fun x => T 0 Fin.elim0 x) =ᵐ[weighted (ball radius) ρ]
      fun x => T 0 Fin.elim0 x)
    (hWeak : CovWeak (weighted (ball radius) ρ) ρ
      {x : Coord | x ∈ ball radius ∧ (WithLp.ofLp (split x)).2 ≠ 0}
      C Γ m (fun k w x => T k w x))
    (hSupport : ∀ k, k ≤ m → ∀ w, ∀ᵐ x ∂weighted (ball radius) ρ, x ∉ Q → T k w x = 0) :
    ∃ (v : ℕ → Coord → AxisCoeff tensorRank)
      (J : ∀ k : ℕ, Slots k → ℕ → Lp (AxisCoeff tensorRank) 2 (weighted (ball radius) ρ)),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
        tsupport (v n) ⊆ ball radius ∧ ∀ h : Gamma, deckAct h (v n) = v n) ∧
      ∀ k, k ≤ m → ∀ w : Slots k,
        (∀ n, (fun x => J k w n x) =ᵐ[weighted (ball radius) ρ] covDerivative C Γ k (v n) w) ∧
        Tendsto (J k w) atTop (𝓝 (T k w)) := by
  classical
  let B := ball radius
  let phys := weighted B ρ
  let Ω := {x : Coord | x ∈ B ∧ (WithLp.ofLp (split x)).2 ≠ 0}
  have hB : IsOpen B := Metric.isOpen_ball
  have hΩB : Ω ⊆ B := fun _ h => h.1
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hBC : closure B ⊆ Metric.closedBall (0 : Coord) radius :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hBall : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hB.measurableSet)
  have hPosB (x : Coord) (hx : x ∈ B) : 0 < ρ x :=
    hPos x (Metric.ball_subset_closedBall hx)
  have win : Window phys B U ρ := ⟨hB, hU, hBU,
    (isCompact_closedBall (0 : Coord) radius).of_isClosed_subset isClosed_closure hBC,
    hBC.trans hClosed, hBall, hρSmooth, hPosB⟩
  let _ : IsFiniteMeasure phys := weighted_finite hρClosed
  let hf := forward_legal hU hC hΓ
  let ord (word : Word) : Lp (AxisCoeff tensorRank) 2 phys :=
    value win (hf word.length word.get) T
  have hZero : ord [] = T 0 Fin.elim0 := by
    have he : ([] : Word).get = (Fin.elim0 : Slots 0) := by
      funext i
      exact Fin.elim0 i
    have hBase := value_ae win (hf ([] : Word).length ([] : Word).get) T
    change (fun x => ord [] x) =ᵐ[phys] (fun x => T 0 ([] : Word).get x) at hBase
    rw [he] at hBase
    exact Lp.ext hBase
  have hOrd : WeakOn phys (weightedDeriv ρ) Ω m (fun word x => ord word x) := by
    intro word i hlen v hv
    have hp := forward_weak win hΩB hC hΓ T hWeak word.length hlen i word.get
    have h₁ := value_ae win (hf word.length word.get) T
    have h₂ := value_ae win (hf (i :: word).length (i :: word).get) T
    rw [cons_get] at h₂
    exact (hp.congr h₁.symm h₂.symm).eqn v hv
  obtain ⟨a, ha, hBound⟩ := flat_le_smul_weighted hr hρClosed hPos
  have hFlatPhys : flat B ≪ phys := Measure.absolutelyContinuous_of_le_smul hBound
  have hPhysFlat : phys ≪ flat B := withDensity_absolutelyContinuous _ _
  have hLP (w : Word) : MemLp (fun x => ord w x) 2 (flat B) :=
    (Lp.memLp (ord w)).of_measure_le_smul ha hBound
  let ordFlat (w : Word) := (hLP w).toLp (fun x => ord w x)
  have hReadFlat (w : Word) : (fun x => ordFlat w x) =ᵐ[flat B] fun x => ord w x :=
    (hLP w).coeFn_toLp
  have hWeakFlat : WeakOn (flat B) derivIn Ω m (fun w x => ordFlat w x) :=
    weak_congr hReadFlat ((weak_withDensity_iff hB hΩB hρ hρSmooth hPosB m
      (fun w x => ord w x)).mp hOrd)
  have hFull := extend_flat_jets split hB m ordFlat hWeakFlat
  have hFlatInv (g : Gamma) : deckAct g (fun x => ordFlat [] x) =ᵐ[flat B] fun x => ordFlat [] x := by
    have hMp := isometry_measurePreserving_restrict (isometry_preimage_ball g.val.1.symm radius)
    have hi := hFlatPhys.ae_le (hZero.symm ▸ hInv g)
    filter_upwards [hMp.quasiMeasurePreserving.ae_eq_comp (hReadFlat []), hi, hReadFlat []]
      with x hx hy hz
    change g.val.2 (ordFlat [] (g.val.1.symm x)) = ordFlat [] x
    rw [show ordFlat [] (g.val.1.symm x) = ord [] (g.val.1.symm x) from hx, hz]
    exact hy
  have hFlatSupport (word : Word) (hlen : word.length ≤ m) :
      ∀ᵐ x ∂flat B, x ∉ Q → ordFlat word x = 0 := by
    have hMeas := hQ.isClosed.isOpen_compl.measurableSet
    have hh := eval_agrees (M := phys.restrict Qᶜ) (hf word.length word.get)
      (T := fun k w x => T k w x) (S := fun _ _ _ => 0) fun k hk w =>
        (ae_restrict_iff' hMeas).mpr (hSupport k (hk.trans hlen) w)
    have hRead := ae_restrict_of_ae (s := Qᶜ) (value_ae win (hf word.length word.get) T)
    have hZ : (fun x => ord word x) =ᵐ[phys.restrict Qᶜ] fun _ => 0 := by
      filter_upwards [hRead, hh] with x hx hy
      exact hx.trans (hy.trans (formula_zero (hf word.length word.get) x))
    filter_upwards [hReadFlat word, hFlatPhys.ae_le ((ae_restrict_iff' hMeas).mp hZ)]
      with x hx hy hz
    exact hx.trans (hy hz)
  obtain ⟨v, L, _, P, hv, hApprox⟩ :=
    compact_deck_core_keeps_supported_slots Gamma radius hr hBox Q hQ hQB ρ hρClosed
      m ordFlat hFlatInv hFull hFlatSupport
  let normal : Coord →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℂ)).toContinuousLinearMap
  let A := {x : Coord | (WithLp.ofLp (split x)).2 = 0}
  have hA : IsClosed A := isClosed_eq normal.continuous continuous_const
  have hOpenΩ : IsOpen Ω := hB.sdiff hA
  have hNull : phys A = 0 := hPhysFlat (axis_null split B)
  have hFullAE : ∀ᵐ x ∂phys, x ∈ Ω := by
    have hn : ∀ᵐ x ∂phys, x ∉ A := by
      rw [ae_iff]
      have hSet : {x : Coord | ¬ x ∉ A} = A := by ext x; simp
      rw [hSet]
      exact hNull
    filter_upwards [hBall, hn] with x hx hy
    exact ⟨hx, hy⟩
  have hMeasure : LocalWeightedMatrixIBP.localWeightedVolume Ω ρ = phys := by
    have hRest : phys.restrict Ω = phys := Measure.restrict_eq_self_of_ae_mem hFullAE
    rw [← hRest]
    change ((volume : Measure Coord).restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x)) =
      (weighted B ρ).restrict Ω
    rw [weighted, restrict_withDensity hOpenΩ.measurableSet, Measure.restrict_restrict_of_subset hΩB]
  have hSeparate (f : Coord → AxisCoeff tensorRank) (hf : MemLp f 2 phys)
      (ht : ∀ v, TestOn Ω v → pair phys f v = 0) : ∀ᵐ x ∂phys, f x = 0 := by
    have hf' : MemLp f 2 (LocalWeightedMatrixIBP.localWeightedVolume Ω ρ) := hMeasure.symm ▸ hf
    have ht' (v : Coord → AxisCoeff tensorRank) (hv : TestOn Ω v) :
        pair (LocalWeightedMatrixIBP.localWeightedVolume Ω ρ) f v = 0 := by
      rw [hMeasure]
      exact ht v hv
    have hh := LocalWeightedTestSeparation.ae_eq_zero_of_smooth_tests Ω ρ hOpenΩ
      (hρSmooth.continuousOn.mono hΩB) f hf' (fun v hs hc ht => ht' v ⟨hs, hc, ht⟩)
    exact hMeasure ▸ hh
  let X : L2Family tensorRank phys := fun _ w => ord (List.ofFn w)
  have hX0 (w : Slots 0) : (fun x => X 0 w x) =ᵐ[phys] fun x => T 0 w x := by
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    have hx : X 0 w = T 0 w := by simpa only [X, List.ofFn_zero, hw] using hZero
    rw [hx]
  have hXWeak (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
      WeakPair phys ρ Ω i (X k w) (X (k+1) (Fin.cons i w)) := by
    refine ⟨Lp.memLp _, Lp.memLp _, fun v hv => ?_⟩
    have h := hOrd (List.ofFn w) i (by simpa only [List.length_ofFn] using hk) v hv
    simpa only [X, List.ofFn_cons] using h
  have hRecover := reverse_recovers win hΩB hSeparate hC hΓ X T hX0 hXWeak hWeak
  let Y : L2Family tensorRank phys := fun _ w => L (List.ofFn w)
  let Z (n : ℕ) : L2Family tensorRank phys := fun _ w => P (List.ofFn w) n
  let hr := reverse_legal hU hC hΓ
  let J (k : ℕ) (w : Slots k) (n : ℕ) := value win (hr k w) (Z n)
  refine ⟨v, J, hv, ?_⟩
  intro k hk w
  constructor
  · intro n
    have hApproxAs (s : ℕ) (hs : s ≤ k) (a : Slots s) :
        (fun x => Z n s a x) =ᵐ[phys] deltaWord (List.ofFn a) (v n) :=
      (hApprox (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.2.2.1 n
    have hSound : (reverse C Γ k w).eval (fun _ a => deltaWord (List.ofFn a) (v n)) =ᵐ[phys]
        covDerivative C Γ k (v n) w := by
      filter_upwards [hBall] with x hx
      exact reverse_smooth_value hU hC hΓ (v n) (hv n).1 k w x (hBU hx)
    exact (value_ae win (hr k w) (Z n)).trans
      ((eval_agrees (hr k w) hApproxAs).trans hSound)
  · have hEq : value win (hr k w) Y = T k w := by
      apply Lp.ext
      have hYX (s : ℕ) (hs : s ≤ k) (a : Slots s) :
          (fun x => Y s a x) =ᵐ[phys] fun x => X s a x :=
        ((hApprox (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).1).trans
          (hPhysFlat.ae_le (hReadFlat (List.ofFn a)))
      exact (value_ae win (hr k w) Y).trans
        ((eval_agrees (hr k w) hYX).trans (hRecover k hk w))
    rw [← hEq]
    apply value_tendsto win (hr k w)
    intro s hs a
    exact (hApprox (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.2.2.2

private theorem covDerivative_eq_natRec (C : Connection tensorRank) (Γ : Tangent) :
    ∀ k, covDerivative C Γ k =
      Nat.rec (motive := fun j => (Coord → AxisCoeff tensorRank) → Slots j → Coord → AxisCoeff tensorRank)
        (fun v _ => v)
        (fun j prev v w x =>
          fderiv ℝ (prev v (Fin.tail w)) x (dir (w 0)) +
            correction C Γ j (w 0) (Fin.tail w) (fun a => prev v a x) x) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v w x
    rw [covDerivative, ih]

end CovariantAxisRecursion
end OrderedAxisJets

/-- The original supported covariant slots are the physical L^2 limits of
one sequence of compact smooth deck-equivariant tensors. -/
theorem the_same_supported_physical_covariant_axis_slots_have_one_smooth_deck_core :
∀ tensorRank : ℕ,
  let Coord := EuclideanSpace ℝ (Fin 4);
  let Axis := EuclideanSpace ℝ (Fin tensorRank);
  let Dir := Fin 4;
  let Words := fun k : ℕ => Fin k → Dir;
  let Connection := Dir → Coord → Axis →L[ℝ] Axis;
  let Tangent := Coord → Dir → Dir → Dir → ℝ;
  let direction := fun i : Dir => (EuclideanSpace.single i (1 : ℝ) : Coord);
  let correction := fun (C : Connection) (Γ : Tangent) (k : ℕ) (i : Dir) (w : Words k)
      (f : Words k → Axis) (x : Coord) =>
    C i x (f w) - ∑ l : Fin k, ∑ j : Dir, Γ x i (w l) j • f (Function.update w l j);
  let covD := fun (C : Connection) (Γ : Tangent) =>
    Nat.rec (motive := fun k => (Coord → Axis) → Words k → Coord → Axis)
      (fun v _ => v)
      (fun k prev v w x =>
        fderiv ℝ (prev v (Fin.tail w)) x (direction (w 0)) +
          correction C Γ k (w 0) (Fin.tail w) (fun a => prev v a x) x);
  let Deck := (Coord ≃ₗᵢ[ℝ] Coord) × (Axis ≃ₗᵢ[ℝ] Axis);
  ∀ (Gamma : Subgroup Deck) [Fintype Gamma] (radius : ℝ),
    0 < radius →
    Metric.closedBall (0 : Coord) radius ⊆ {x | ∀ i : Dir, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ (split : Coord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
      (Q : Set Coord), IsCompact Q → Q ⊆ Metric.ball (0 : Coord) radius →
    let B := Metric.ball (0 : Coord) radius;
    let Ω := {x : Coord | x ∈ B ∧ (WithLp.ofLp (split x)).2 ≠ 0};
    ∀ (ρ : Coord → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ B →
      ContinuousOn ρ (Metric.closedBall (0 : Coord) radius) →
      (∀ x ∈ Metric.closedBall (0 : Coord) radius, 0 < ρ x) →
      let μ := ((volume : Measure Coord).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
      ∀ (U : Set Coord), IsOpen U → Metric.closedBall (0 : Coord) radius ⊆ U →
      ∀ (C : Connection) (Γ : Tangent), (∀ i, ContDiffOn ℝ ∞ (C i) U) → ContDiffOn ℝ ∞ Γ U →
      let deck := fun (h : Gamma) (f : Coord → Axis) (x : Coord) => h.val.2 (f (h.val.1.symm x));
      ∀ (m : ℕ) (T : ∀ k : ℕ, Words k → Lp Axis 2 μ),
        (∀ h : Gamma, deck h (fun x => T 0 Fin.elim0 x) =ᵐ[μ] fun x => T 0 Fin.elim0 x) →
        (∀ k < m, ∀ (i : Dir) (w : Words k) (v : Coord → Axis),
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω →
          (∫ x, inner ℝ (T (k+1) (Fin.cons i w) x) (v x) ∂μ) =
            -(∫ x, inner ℝ (T k w x)
              ((fderiv ℝ v x (direction i)) + (fderiv ℝ ρ x (direction i) / ρ x) • v x) ∂μ) +
            (∫ x, inner ℝ (correction C Γ k i w (fun a => T k a x) x) (v x) ∂μ)) →
        (∀ k, k ≤ m → ∀ w : Words k, ∀ᵐ x ∂μ, x ∉ Q → T k w x = 0) →
        ∃ (v : ℕ → Coord → Axis) (J : ∀ k : ℕ, Words k → ℕ → Lp Axis 2 μ),
          (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
            tsupport (v n) ⊆ B ∧ ∀ h : Gamma, deck h (v n) = v n) ∧
          ∀ k, k ≤ m → ∀ w : Words k,
            (∀ n, (fun x => J k w n x) =ᵐ[μ] covD C Γ k (v n) w) ∧
            Tendsto (J k w) atTop (𝓝 (T k w))
:= by
  intro tensorRank Coord' Axis' Dir' Words' Connection' Tangent' direction' correction' covD' Deck'
    Gamma instGamma radius hr hBox split Q hQ hQB B Ω ρ hρ hρSmooth hρClosed hPos μ
    U hU hClosed C Γ hC hΓ deck m T hInv hWeak hSupport
  obtain ⟨v, J, hv, hJ⟩ :=
    CovariantAxisRecursion.compact_covariant_axis_approximation
      (tensorRank := tensorRank) Gamma radius hr hBox split Q hQ hQB ρ hρ hρSmooth hρClosed hPos
      U hU hClosed C Γ hC hΓ m T hInv hWeak hSupport
  refine ⟨v, J, hv, fun k hk w => ⟨?_, (hJ k hk w).2⟩⟩
  intro n
  have hRec : CovariantAxisRecursion.covDerivative C Γ k = covD' C Γ k :=
    CovariantAxisRecursion.covDerivative_eq_natRec C Γ k
  rw [← hRec]
  exact (hJ k hk w).1 n

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore
