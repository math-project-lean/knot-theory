import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndGaugeJetsExtendAcrossAxisAndHaveEquivariantSmoothCores


private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Coeff := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev Word := List (Fin 4)
private abbrev ball (radius : ℝ) := Metric.ball (0 : Coord) radius
private abbrev flat (B : Set Coord) := (volume : Measure Coord).restrict B
private abbrev weighted (B : Set Coord) (ρ : Coord → ℝ) :=
  (flat B).withDensity (fun x => ENNReal.ofReal (ρ x))
private abbrev dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)
private abbrev derivIn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Coord → F) (i : Fin 4) (x : Coord) := fderiv ℝ v x (dir i)

private abbrev weightedDeriv (ρ : Coord → ℝ) (v : Coord → Coeff) (i : Fin 4) (x : Coord) :=
  derivIn v i x + (derivIn ρ i x / ρ x) • v x

private abbrev TestOn (U : Set Coord) (v : Coord → Coeff) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private abbrev WeakOn (M : Measure Coord)
    (D : (Coord → Coeff) → Fin 4 → Coord → Coeff)
    (U : Set Coord) (m : ℕ) (jets : Word → Coord → Coeff) :=
  ∀ (word : Word) (i : Fin 4), word.length < m → ∀ v, TestOn U v →
    (∫ x, inner ℝ (jets (i :: word) x) (v x) ∂M) =
      -(∫ x, inner ℝ (jets word x) (D v i x) ∂M)

private theorem scale_test {B U : Set Coord} (hB : IsOpen B) (hU : U ⊆ B)
    {c : Coord → ℝ} (hc : ContDiffOn ℝ ∞ c B)
    {v : Coord → Coeff} (hv : TestOn U v) :
    TestOn U (fun x => c x • v x) := by
  have hs := tsupport_smul_subset_right c v
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ B
  · exact ((hc.smul hv.1.contDiffOn) x hx).contDiffAt (hB.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Coeff))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds
      (fun h => hx (hU (hv.2.2 h)))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private theorem density_product_deriv
    {ρ : Coord → ℝ} {v : Coord → Coeff} {x : Coord}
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
    (f g h : Coord → Coeff) (hScale : ∀ x ∈ B, ρ x • g x = h x) :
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
    (hpos : ∀ x ∈ B, 0 < ρ x) (m : ℕ) (jets : Word → Coord → Coeff) :
    WeakOn (weighted B ρ) (weightedDeriv ρ) U m jets ↔
      WeakOn (flat B) derivIn U m jets := by
  have hρDiff (x : Coord) (hx : x ∈ B) : DifferentiableAt ℝ ρ x :=
    ((hSmooth x hx).contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)
  constructor
  · intro hWeak word i hlen v hv
    let z : Coord → Coeff := fun x => (ρ x)⁻¹ • v x
    have hz : TestOn U z :=
      scale_test hB hU (hSmooth.inv fun x hx => (hpos x hx).ne') hv
    have hVal (x : Coord) (hx : x ∈ B) : ρ x • z x = v x := by
      simp only [z, smul_smul, mul_inv_cancel₀ (hpos x hx).ne', one_smul]
    have hDer (x : Coord) (hx : x ∈ B) : ρ x • weightedDeriv ρ z i x = derivIn v i x := by
      have he : (fun y => ρ y • z y) =ᶠ[𝓝 x] v := by
        filter_upwards [hB.mem_nhds hx] with y hy
        exact hVal y hy
      rw [← density_product_deriv (hρDiff x hx) (hz.1.differentiable (by simp) x) (hpos x hx)]
      exact congrArg (fun L : Coord →L[ℝ] Coeff => L (dir i)) (he.fderiv_eq (𝕜 := ℝ))
    have hp := hWeak word i hlen z hz
    rwa [density_pair hB hρ hpos (jets (i :: word)) z v hVal,
      density_pair hB hρ hpos (jets word) (weightedDeriv ρ z i) (derivIn v i) hDer] at hp
  · intro hWeak word i hlen v hv
    let z : Coord → Coeff := fun x => ρ x • v x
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
    {D : (Coord → Coeff) → Fin 4 → Coord → Coeff} {U : Set Coord} {m : ℕ}
    {jets native : Word → Coord → Coeff} (h : ∀ w, jets w =ᵐ[M] native w)
    (hWeak : WeakOn M D U m native) :
    WeakOn M D U m jets := by
  intro word i hlen v hv
  have hNext := integral_congr_ae <| (h (i :: word)).mono fun x hx =>
    congrArg (fun a : Coeff => inner ℝ a (v x)) hx
  have hPrior := integral_congr_ae <| (h word).mono fun x hx =>
    congrArg (fun a : Coeff => inner ℝ a (D v i x)) hx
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

private theorem compact_pair_integrable {M : Measure Coord} {f g : Coord → Coeff}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun x => inner ℝ (f x) (g x)) M := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

/-- For a fixed initial word and direction, apply the axis extension to its entire directional tail. -/
private theorem extend_flat_jets
    (split : Coord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    {B : Set Coord} (hB : IsOpen B) (m : ℕ) (jets : Word → Lp Coeff 2 (flat B))
    (hWeak : WeakOn (flat B) derivIn {x : Coord | x ∈ B ∧ (WithLp.ofLp (split x)).2 ≠ 0}
      m (fun word x => jets word x)) :
    WeakOn (flat B) derivIn B m (fun word x => jets word x) := by
  intro word i hlen v hv
  let tail (j : ℕ) := List.replicate j i ++ word
  let w (j : ℕ) : Coord → Coeff := jets (tail j)
  let step : (Coord →L[ℝ] Coeff) →L[ℝ] Coeff := ContinuousLinearMap.apply ℝ Coeff (dir i)
  let r := m - word.length
  have hTail (j : ℕ) : tail (j + 1) = i :: tail j := by
    simp only [tail, List.replicate_succ, List.cons_append]
  have extend := OriginalCodimensionTwoSobolevExtension.all_finite_native_weak_jets_extend_across_codimension_two
    split B (fun _ => 1) hB measurable_const continuousOn_const (fun _ _ => zero_lt_one)
    ℝ (fun _ => Coeff) (fun _ _ => step) (fun _ _ => 0) r w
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

private theorem isometry_preserves_ball (e : Coord ≃ₗᵢ[ℝ] Coord) (radius : ℝ) :
    MeasurePreserving (e : Coord → Coord) (flat (ball radius)) (flat (ball radius)) := by
  have hW : (e : Coord → Coord) ⁻¹' ball radius = ball radius := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := e.measurePreserving
  have he : MeasurableEmbedding (e : Coord → Coord) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨h.measurable, ?_⟩
  calc
    Measure.map e (flat (ball radius)) = (Measure.map e volume).restrict (ball radius) := by
      rw [he.restrict_map, hW]
    _ = _ := congrArg (fun ν : Measure Coord => ν.restrict (ball radius)) h.map_eq

theorem the_same_physical_end_gauge_jets_extend_across_the_axis_and_have_one_smooth_core :
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma],
  let act := fun (h : Gamma) (f : E → A) (x : E) => h.val.2 (f (h.val.1.symm x));
  let mix := fun (h : Gamma) (k : ℕ) (i a : Fin k → Fin 4) =>
    ∏ j : Fin k, (h.val.1.symm (d (i j))).ofLp (a j);
  let avg := fun (f : E → A) (x : E) =>
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x;
  ∀ (radius : ℝ), 0 < radius → Metric.closedBall (0 : E) radius ⊆ openBox →
    let B := Metric.ball (0 : E) radius;
    let μ := vol.restrict B;
    ∀ (split : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let axis := {x : E | (WithLp.ofLp (split x)).2 = 0};
    ∀ (Q : Set E), IsCompact Q → Q ⊆ B →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
    ∀ (ρ : E → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ B →
      ContinuousOn ρ (Metric.closedBall (0 : E) radius) →
      (∀ x ∈ Metric.closedBall (0 : E) radius, 0 < ρ x) →
      (∀ h : Gamma, ∀ x ∈ B, ρ (h.val.1 x) = ρ x) →
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x));
    let δphys := fun (v : E → A) (i : Fin 4) x =>
      δ v i x + ((fderiv ℝ ρ x (d i)) / ρ x) • v x;
    let Weak := fun (M : Measure E) (D : (E → A) → Fin 4 → E → A) (U : Set E)
        (m : ℕ) (jets : List (Fin 4) → Lp A 2 M) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test U v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂M) =
          -(∫ x : E, inner ℝ (jets word x) (D v i x) ∂M);
    ∀ (m : ℕ) (nativeJets : List (Fin 4) → Lp A 2 phys),
      (∀ h : Gamma, act h (fun x : E => nativeJets [] x) =ᵐ[phys] fun x => nativeJets [] x) →
      Weak phys δphys (B \ axis) m nativeJets →
      μ axis = 0 ∧ phys axis = 0 ∧
      Weak phys δphys B m nativeJets ∧
      ∃ (jets : List (Fin 4) → Lp A 2 μ),
        (∀ word, (fun x : E => jets word x) =ᵐ[μ] fun x => nativeJets word x) ∧
        Weak μ δ B m jets ∧
      ∃ (Kc : Set E) (w v : ℕ → E → A)
        (localJets : List (Fin 4) → Lp A 2 μ) (approx : List (Fin 4) → ℕ → Lp A 2 μ)
        (localPhys : List (Fin 4) → Lp A 2 phys) (approxPhys : List (Fin 4) → ℕ → Lp A 2 phys),
        IsCompact Kc ∧ Kc ⊆ B ∧ (∀ h : Gamma, MapsTo (h.val.1 : E → E) Kc Kc) ∧
        (∀ n, ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ Kc ∧
          v n = avg (w n)) ∧
        (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Kc ∧
          ∀ h : Gamma, act h (v n) = v n) ∧
        ∀ word, word.length ≤ m →
          ((fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x => jets word x) ∧
          ((fun x : E => localJets word x) =ᵐ[μ.restrict Kcᶜ] fun _ => 0) ∧
          (∀ n, (fun x : E => approx word n x) =ᵐ[μ] δword word (v n)) ∧
          Tendsto (approx word) atTop (𝓝 (localJets word)) ∧
          ((fun x : E => localPhys word x) =ᵐ[phys] fun x => localJets word x) ∧
          ((fun x : E => localPhys word x) =ᵐ[phys.restrict Q] fun x => nativeJets word x) ∧
          (∀ n, ((fun x : E => approxPhys word n x) =ᵐ[phys] δword word (v n))) ∧
          Tendsto (approxPhys word) atTop (𝓝 (localPhys word))

:= by
  intro E A openBox vol d δ Test δword Gamma _ act mix avg radius hrad hBox B μ
    split axis Q hQ hQB hQMap ρ hρ hSmooth hρClosed hpos hρMap phys δphys Weak
    m nativeJets hInv hDeleted
  have hB : IsOpen B := Metric.isOpen_ball
  have hposB : ∀ x ∈ B, 0 < ρ x := fun x hx => hpos x (Metric.ball_subset_closedBall hx)
  obtain ⟨k, hk, hLe⟩ := flat_le_smul_weighted hrad hρClosed hpos
  have hFlatPhys : μ ≪ phys := Measure.absolutelyContinuous_of_le_smul hLe
  have hPhysFlat : phys ≪ μ := withDensity_absolutelyContinuous μ _
  have hMem (word : Word) : MemLp (fun x => nativeJets word x) 2 μ :=
    (Lp.memLp (nativeJets word)).of_measure_le_smul hk hLe
  let jets (word : Word) : Lp A 2 μ := (hMem word).toLp (fun x => nativeJets word x)
  have hSame (word : Word) : (fun x => jets word x) =ᵐ[μ] fun x => nativeJets word x :=
    (hMem word).coeFn_toLp
  have hFlatDeleted : Weak μ δ (B \ axis) m jets :=
    weak_congr hSame ((weak_withDensity_iff hB Set.sdiff_subset hρ hSmooth hposB
      m (fun word x => nativeJets word x)).mp hDeleted)
  have hFlatFull : Weak μ δ B m jets := extend_flat_jets split hB m jets hFlatDeleted
  have hNativeFlatFull : WeakOn μ derivIn B m (fun word x => nativeJets word x) :=
    weak_congr (fun word => (hSame word).symm) hFlatFull
  have hPhysFull : Weak phys δphys B m nativeJets :=
    (weak_withDensity_iff hB Subset.rfl hρ hSmooth hposB
      m (fun word x => nativeJets word x)).mpr hNativeFlatFull
  have hAxis : μ axis = 0 := axis_null split B
  refine ⟨hAxis, hPhysFlat hAxis, hPhysFull, jets, hSame, hFlatFull, ?_⟩
  have hInvFlat (h : Gamma) : act h (fun x => jets [] x) =ᵐ[μ] fun x => jets [] x := by
    have hPres := isometry_preserves_ball h.val.1.symm radius
    have hAct := hPres.quasiMeasurePreserving.ae (hSame [])
    filter_upwards [hAct, hFlatPhys.ae_le (hInv h), hSame []] with x hx hNative hBase
    change h.val.2 (jets [] (h.val.1.symm x)) = jets [] x
    change jets [] (h.val.1.symm x) = nativeJets [] (h.val.1.symm x) at hx
    rw [hx, hBase]
    exact hNative
  have makeCore :=
    OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores.the_same_full_axis_weak_jets_have_one_equivariant_compact_smooth_core_in_both_measures
      ASDWeightedGauge.endCoefficientDimension Gamma radius hrad hBox Q hQ hQB hQMap
      ρ hρClosed hpos hρMap
  obtain ⟨Kc, w, v, localJets, approx, localPhys, approxPhys, hKc, hKcB, hKcMap, hw, hv, hWords⟩ :=
    makeCore.2 m jets hInvFlat hFlatFull
  refine ⟨Kc, w, v, localJets, approx, localPhys, approxPhys, hKc, hKcB, hKcMap, hw, hv, ?_⟩
  intro word hlen
  obtain ⟨hLocal, hSupport, hApprox, hLim, hLocalPhys, hApproxPhys, hLimPhys⟩ := hWords word hlen
  refine ⟨hLocal, hSupport, hApprox, hLim, hLocalPhys, ?_, hApproxPhys, hLimPhys⟩
  have hFlatQ : μ.restrict Q = vol.restrict Q := Measure.restrict_restrict_of_subset hQB
  have hPhysQ : phys.restrict Q ≪ vol.restrict Q := by
    rw [← hFlatQ]
    exact hPhysFlat.restrict Q
  have hFirst : (fun x => localPhys word x) =ᵐ[phys.restrict Q] fun x => localJets word x :=
    ae_restrict_of_ae hLocalPhys
  have hSecond : (fun x => localJets word x) =ᵐ[phys.restrict Q] fun x => jets word x :=
    hPhysQ.ae_le hLocal
  have hThird : (fun x => jets word x) =ᵐ[phys.restrict Q] fun x => nativeJets word x :=
    ae_restrict_of_ae (hPhysFlat.ae_le (hSame word))
  exact hFirst.trans (hSecond.trans hThird)


end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndGaugeJetsExtendAcrossAxisAndHaveEquivariantSmoothCores
