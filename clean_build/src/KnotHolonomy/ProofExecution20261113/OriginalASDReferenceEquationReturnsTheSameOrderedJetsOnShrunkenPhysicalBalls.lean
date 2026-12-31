import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisReciprocalEquationUsesItsSamePrimalTestWithTheShiftedDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise ENNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def affineHomeomorph (x₀ : E4) (L : E4 ≃L[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := fun x => x₀ + L x
  invFun := fun y => L.symm (y - x₀)
  left_inv := fun x => by simp
  right_inv := fun y => by simp only [ContinuousLinearEquiv.apply_symm_apply]; abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private theorem restrict_map_coord (x₀ : E4) (L : E4 ≃L[ℝ] E4)
    {s : ℝ} (hVol : Measure.map (fun x => x₀ + L x) (volume : Measure E4) = ENNReal.ofReal s • volume)
    (O Ohat : Set E4) (hPre : (fun x => x₀ + L x) ⁻¹' O = Ohat) :
    Measure.map (affineHomeomorph x₀ L) ((volume : Measure E4).restrict Ohat) =
      ENNReal.ofReal s • ((volume : Measure E4).restrict O) := by
  let e := affineHomeomorph x₀ L
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  subst hPre
  change Measure.map (e : E4 → E4) ((volume : Measure E4).restrict ((e : E4 → E4) ⁻¹' O)) = _
  rw [← hEmb.restrict_map]
  change (Measure.map (fun x => x₀ + L x) (volume : Measure E4)).restrict O = _
  rw [hVol, Measure.restrict_smul]

private theorem scaled_inverse_map (e : E4 ≃ₜ E4) (m n : Measure E4)
    {s : ℝ} (hs : 0 < s) (h : Measure.map e m = ENNReal.ofReal s • n) :
    Measure.map e.symm n = ENNReal.ofReal s⁻¹ • m := by
  let c := ENNReal.ofReal s
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hh : Measure.map e.symm (Measure.map e m) = m := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  calc
    _ = c⁻¹ • (c • Measure.map e.symm n) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]
    _ = c⁻¹ • Measure.map e.symm (Measure.map e m) := by
      rw [h, Measure.map_smul _ e.symm.continuous.measurable.aemeasurable]
    _ = _ := by rw [hh, ENNReal.ofReal_inv_of_pos hs]

private theorem ae_comp_of_scaled_map (e : E4 ≃ₜ E4) (m n : Measure E4)
    {s : ℝ} (hs : 0 < s) (hMap : Measure.map e m = ENNReal.ofReal s • n)
    {p : E4 → Prop} (hp : ∀ᵐ y ∂n, p y) :
    ∀ᵐ x ∂m, p (e x) := by
  have mp : MeasurePreserving e m (ENNReal.ofReal s • n) := ⟨e.continuous.measurable, hMap⟩
  apply mp.quasiMeasurePreserving.ae (p := p)
  rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hs).ne']

private theorem flat_ac_withDensity {Uhat O : Set E4} (hO : IsOpen O) (hSub : O ⊆ Uhat)
    {rhoHat : E4 → ℝ} (hRho : ContDiffOn ℝ ∞ rhoHat Uhat) (hRhoPos : ∀ x ∈ Uhat, 0 < rhoHat x) :
    (volume : Measure E4).restrict O ≪
      ((volume : Measure E4).restrict O).withDensity (fun x => ENNReal.ofReal (rhoHat x)) := by
  have hM : AEMeasurable (fun x => ENNReal.ofReal (rhoHat x)) ((volume : Measure E4).restrict O) :=
    ((hRho.continuousOn.mono hSub).aemeasurable hO.measurableSet).ennreal_ofReal
  apply withDensity_absolutelyContinuous' hM
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact (ENNReal.ofReal_pos.mpr (hRhoPos x (hSub hx))).ne'

private abbrev WeakJets (r : ℕ) (O : Set E4) (k : ℕ)
    (jets : List (Fin 4) → Lp (EuclideanSpace ℝ (Fin r)) 2 ((volume : Measure E4).restrict O)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : E4 → EuclideanSpace ℝ (Fin r),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O →
      (∫ x : E4, inner ℝ (jets (i :: word) x) (v x) ∂((volume : Measure E4).restrict O)) =
        -(∫ x : E4, inner ℝ (jets word x) (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)))
          ∂((volume : Measure E4).restrict O))

private theorem affine_forward_jets (r : ℕ) (x₀ : E4) (L : E4 ≃L[ℝ] E4)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hVol : Measure.map (fun x => x₀ + L x) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume)
    {O Ohat : Set E4} (hO : IsOpen O) (hPre : (fun x => x₀ + L x) ⁻¹' O = Ohat) (k : ℕ) :
    let F := EuclideanSpace ℝ (Fin r)
    let μ := (volume : Measure E4).restrict O
    let μhat := (volume : Measure E4).restrict Ohat
    ∃ (J : (List (Fin 4) → Lp F 2 μ) → List (Fin 4) → Lp F 2 μhat) (C : ℝ),
      0 < C ∧
      (∀ jets, (fun x : E4 => J jets [] x) =ᵐ[μhat] fun x => jets [] (x₀ + L x)) ∧
      (∀ jets, WeakJets r O k jets → WeakJets r Ohat k (J jets)) ∧
      (∀ jets (m : ℕ) (i : Fin m → Fin 4), m ≤ k →
        ‖J jets (List.ofFn i)‖ ≤ C * ∑ a : Fin m → Fin 4, ‖jets (List.ofFn a)‖) := by
  subst hPre
  have hB :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r x₀ L hJac hVol O hO
  obtain ⟨pull, hPullAE, _, hJNil, _, _, _, hOrder⟩ := hB
  obtain ⟨C, hC, hWeakFwd, _, hBoundFwd, _⟩ := hOrder k
  refine ⟨fun jets word =>
    ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length, (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
        pull (jets (List.ofFn a)),
    C, hC, ?_, ?_, ?_⟩
  · intro jets
    rw [hJNil jets]
    exact hPullAE (jets [])
  · intro jets hj
    exact (hWeakFwd jets).mp hj
  · exact hBoundFwd

private theorem affine_backward_jets (r : ℕ) (x₀ : E4) (L : E4 ≃L[ℝ] E4)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hVol : Measure.map (fun x => x₀ + L x) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume)
    {O Ohat : Set E4} (hO : IsOpen O) (hPre : (fun x => x₀ + L x) ⁻¹' O = Ohat) (k : ℕ) :
    let F := EuclideanSpace ℝ (Fin r)
    let μ := (volume : Measure E4).restrict O
    let μhat := (volume : Measure E4).restrict Ohat
    ∃ (Jback : (List (Fin 4) → Lp F 2 μhat) → List (Fin 4) → Lp F 2 μ) (C : ℝ),
      0 < C ∧
      (∀ jets, (fun x : E4 => Jback jets [] x) =ᵐ[μ] fun x => jets [] (L.symm (x - x₀))) ∧
      (∀ jets, WeakJets r Ohat k jets → WeakJets r O k (Jback jets)) ∧
      (∀ jets (m : ℕ) (i : Fin m → Fin 4), m ≤ k →
        ‖Jback jets (List.ofFn i)‖ ≤ C * ∑ a : Fin m → Fin 4, ‖jets (List.ofFn a)‖) := by
  subst hPre
  have hB :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r x₀ L hJac hVol O hO
  obtain ⟨pull, _, hPullBackAE, _, hJBackNil, _, _, hOrder⟩ := hB
  obtain ⟨C, hC, _, hWeakBack, _, hBoundBack⟩ := hOrder k
  refine ⟨fun jets word =>
    ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length, (L.symm (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
        pull.symm (jets (List.ofFn a)),
    C, hC, ?_, ?_, ?_⟩
  · intro jets
    rw [hJBackNil jets]
    exact hPullBackAE (jets [])
  · intro jets hj
    exact (hWeakBack jets).mp hj
  · exact hBoundBack

private theorem affine_ball_geometry (x₀ : E4) (L : E4 ≃L[ℝ] E4) (U : Set E4)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hSubU : Metric.closedBall (0 : E4) R₀ ⊆ (fun x => x₀ + L x) ⁻¹' U) :
    let e := affineHomeomorph x₀ L
    let a : ℝ := ‖(L : E4 →L[ℝ] E4)‖ + 1
    let b : ℝ := ‖(L.symm : E4 →L[ℝ] E4)‖ + 1
    let R : ℝ := R₀ / b
    let η : ℝ := (2 * a * b)⁻¹
    0 < R ∧ 0 < η ∧ η < 1 ∧ Metric.closedBall x₀ R ⊆ U ∧
    ∀ (radius : ℝ), 0 < radius → radius ≤ R →
      let rNorm := radius / a
      let physOuter := e.symm ⁻¹' Metric.ball (0 : E4) rNorm
      let physInner := e.symm ⁻¹' Metric.ball (0 : E4) (rNorm / 2)
      0 < rNorm ∧ rNorm ≤ R₀ ∧
      IsOpen physOuter ∧ IsOpen physInner ∧
      (fun x => x₀ + L x) ⁻¹' physOuter = Metric.ball (0 : E4) rNorm ∧
      (fun x => x₀ + L x) ⁻¹' physInner = Metric.ball (0 : E4) (rNorm / 2) ∧
      physOuter ⊆ Metric.ball x₀ radius ∧
      Metric.ball x₀ (η * radius) ⊆ physInner := by
  intro e a b R η
  have ha1 : 1 ≤ a := le_add_of_nonneg_left (norm_nonneg _)
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hb1 : 1 ≤ b := le_add_of_nonneg_left (norm_nonneg _)
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hL (x : E4) : ‖L x‖ ≤ a * ‖x‖ :=
    (L.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))
  have hLs (x : E4) : ‖L.symm x‖ ≤ b * ‖x‖ :=
    (L.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))
  have hR : 0 < R := div_pos hR₀ hb
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hη1 : η < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hClosed : Metric.closedBall x₀ R ⊆ U := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hx : L.symm (y - x₀) ∈ Metric.closedBall (0 : E4) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖L.symm (y - x₀)‖ ≤ b * ‖y - x₀‖ := hLs (y - x₀)
        _ ≤ b * (R₀ / b) := mul_le_mul_of_nonneg_left hy hb.le
        _ = R₀ := mul_div_cancel₀ R₀ hb.ne'
    have hIn : x₀ + L (L.symm (y - x₀)) ∈ U := hSubU hx
    have hEq : x₀ + L (L.symm (y - x₀)) = y := by
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      abel
    rwa [hEq] at hIn
  refine ⟨hR, hη, hη1, hClosed, ?_⟩
  intro radius hRad hRadLe rNorm physOuter physInner
  have hrPos : 0 < rNorm := div_pos hRad ha
  have hrLe : rNorm ≤ R₀ := by
    calc
      radius / a ≤ radius := div_le_self hRad.le ha1
      _ ≤ R₀ / b := hRadLe
      _ ≤ R₀ := div_le_self hR₀.le hb1
  have hPre (S : Set E4) : (fun x => x₀ + L x) ⁻¹' (e.symm ⁻¹' S) = S := by
    ext x
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [e.symm_apply_apply]
  have hOutSub : physOuter ⊆ Metric.ball x₀ radius := by
    intro y hy
    change dist (L.symm (y - x₀)) 0 < rNorm at hy
    rw [dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖y - x₀‖ = ‖L (L.symm (y - x₀))‖ := by rw [L.apply_symm_apply]
      _ ≤ a * ‖L.symm (y - x₀)‖ := hL _
      _ < a * (radius / a) := mul_lt_mul_of_pos_left hy ha
      _ = radius := mul_div_cancel₀ radius ha.ne'
  have hInSub : Metric.ball x₀ (η * radius) ⊆ physInner := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    change dist (L.symm (y - x₀)) 0 < rNorm / 2
    rw [dist_zero_right]
    have hEq : b * (η * radius) = rNorm / 2 := by
      dsimp only [η, rNorm]
      field_simp [ha.ne', hb.ne']
    calc
      ‖L.symm (y - x₀)‖ ≤ b * ‖y - x₀‖ := hLs (y - x₀)
      _ < b * (η * radius) := mul_lt_mul_of_pos_left hy hb
      _ = rNorm / 2 := hEq
  exact ⟨hrPos, hrLe,
    Metric.isOpen_ball.preimage e.symm.continuous,
    Metric.isOpen_ball.preimage e.symm.continuous,
    hPre _, hPre _, hOutSub, hInSub⟩

private theorem sum_fin_words_const_le {m n : ℕ} (hmn : m ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (f : (Fin m → Fin 4) → ℝ) (hf : ∀ a, f a ≤ c) :
    (∑ a : Fin m → Fin 4, f a) ≤ (4 : ℝ) ^ n * c := by
  calc
    (∑ a : Fin m → Fin 4, f a) ≤ ∑ _a : Fin m → Fin 4, c :=
      Finset.sum_le_sum fun a _ => hf a
    _ = ((Fintype.card (Fin m → Fin 4) : ℕ) : ℝ) * c := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (4 : ℝ) ^ m * c := by
      simp
    _ ≤ (4 : ℝ) ^ n * c :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hmn) hc

theorem the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball :
  let E := Model 4;
  let A := ASDAdjoint.AdjointModel;
  let EndA := A →L[ℝ] A;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let vol := (volume : Measure E);
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U →
    ∀ (gram : E → Mat) (lower : Fin 4 → E → EndA) (zero : E → EndA)
      (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let phys := (vol.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x));
      let P := fun (f : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
      let r := Module.finrank ℝ A;
      let F := EuclideanSpace ℝ (Fin r);
      let lith := (stdOrthonormalBasis ℝ A).repr;
      let Test := fun (O : Set E) (v : E → F) =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
      let δ := fun (v : E → F) (i : Fin 4) (x : E) => fderiv ℝ v x (d i);
      let W := fun (O : Set E) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k → ∀ v, Test O v →
          (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
            -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂(vol.restrict O));
      ∃ (R η : ℝ), 0 < R ∧ 0 < η ∧ η < 1 ∧ Metric.closedBall x₀ R ⊆ U ∧
        ∀ (radius : ℝ), 0 < radius → radius ≤ R →
          let outer := Metric.ball x₀ radius;
          let innerBall := Metric.ball x₀ (η*radius);
          let outerFlat := vol.restrict outer;
          let innerFlat := vol.restrict innerBall;
          ∀ k : ℕ, ∃ D > (0 : ℝ),
            ∀ (u f : Lp A 2 phys),
              (∀ v : E → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
                (∫ x : E, inner ℝ (u x) (P v x) ∂phys) = ∫ x : E, inner ℝ (f x) (v x) ∂phys) →
              ∀ source : List (Fin 4) → Lp F 2 outerFlat,
                (fun x : E => source [] x) =ᵐ[outerFlat] (fun x => lith (f x)) →
                W outer k source →
                ∃ jets : List (Fin 4) → Lp F 2 innerFlat,
                  (fun x : E => jets [] x) =ᵐ[innerFlat] (fun x => lith (u x)) ∧
                  W innerBall (k+2) jets ∧
                  ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k+2 →
                    ‖jets (List.ofFn i)‖ ≤ D *
                      (‖u‖ + ‖f‖ + ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖) := by
  classical
  intro E A EndA Mat d vol U x₀ hU hx₀ gram lower zero ρ hg hgpos hb hc hρ hρpos
    phys P r F lith Test δ W
  have hNorm :=
    OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall.the_same_normalized_full_axis_weak_pair_gains_two_jet_orders_at_every_smaller_radius
      U x₀ hU hx₀ gram lower zero ρ hg hgpos hb hc hρ hρpos
  obtain ⟨L, _, _, _, _, _, _, _, hRhoHat, hRhoPosHat, hJac, hVol, _, R₀, hR₀, hR₀Sub, hGain⟩ := hNorm
  let e := affineHomeomorph x₀ L
  have hGeom := affine_ball_geometry x₀ L U hR₀ (hR₀Sub.trans inter_subset_left)
  obtain ⟨hRpos, hηpos, hηlt1, hClosedU, hBalls⟩ := hGeom
  refine ⟨R₀ / (‖(L.symm : E →L[ℝ] E)‖ + 1),
    (2 * (‖(L : E →L[ℝ] E)‖ + 1) * (‖(L.symm : E →L[ℝ] E)‖ + 1))⁻¹,
    hRpos, hηpos, hηlt1, hClosedU, ?_⟩
  intro radius hRad hRadLe outer innerBall outerFlat innerFlat k
  obtain ⟨hrPos, hrLe, hPhysOutOpen, hPhysInOpen, hPreOut, hPreIn, hOutSub, hInSub⟩ :=
    hBalls radius hRad hRadLe
  let rNorm : ℝ := radius / (‖(L : E →L[ℝ] E)‖ + 1)
  let normOuter : Set E := Metric.ball (0 : E) rNorm
  let normInner : Set E := Metric.ball (0 : E) (rNorm / 2)
  let physOuter : Set E := e.symm ⁻¹' normOuter
  let physInner : Set E := e.symm ⁻¹' normInner
  let normOuterFlat : Measure E := vol.restrict normOuter
  let normInnerFlat : Measure E := vol.restrict normInner
  let physOuterFlat : Measure E := vol.restrict physOuter
  let physInnerFlat : Measure E := vol.restrict physInner
  obtain ⟨R_out, hRoutNorm, hRoutAE, hRoutW, _⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r outer physOuter Metric.isOpen_ball hPhysOutOpen hOutSub
  obtain ⟨J_out, C_out, hCoutPos, hJoutAE, hJoutW, hJoutBound⟩ :=
    affine_forward_jets r x₀ L hJac hVol hPhysOutOpen hPreOut k
  obtain ⟨_, _, hGainOrder⟩ := hGain rNorm hrPos hrLe
  obtain ⟨C_reg, hCregPos, hSolve⟩ := hGainOrder k
  obtain ⟨Jback_in, C_in, hCinPos, hJinAE, hJinW, hJinBound⟩ :=
    affine_backward_jets r x₀ L hJac hVol hPhysInOpen hPreIn (k + 2)
  obtain ⟨R_in, hRinNorm, hRinAE, hRinW, _⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r physInner innerBall hPhysInOpen Metric.isOpen_ball hInSub
  have hMapOut : Measure.map e normOuterFlat = ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • physOuterFlat :=
    restrict_map_coord x₀ L hVol physOuter normOuter hPreOut
  have hMapIn : Measure.map e normInnerFlat = ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • physInnerFlat :=
    restrict_map_coord x₀ L hVol physInner normInner hPreIn
  have hMapInBack : Measure.map e.symm physInnerFlat =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹)⁻¹ • normInnerFlat :=
    scaled_inverse_map e normInnerFlat physInnerFlat (inv_pos.mpr hJac) hMapIn
  have hNormOutSubUhat : normOuter ⊆ (fun x => x₀ + L x) ⁻¹' U :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrLe)).trans
      (hR₀Sub.trans inter_subset_left)
  have hAcOuter := flat_ac_withDensity Metric.isOpen_ball hNormOutSubUhat hRhoHat hRhoPosHat
  have hNormInSubOut : normInner ⊆ normOuter :=
    Metric.ball_subset_ball (half_le_self hrPos.le)
  let K_src : ℝ := 1 + (4 : ℝ) ^ k * C_out
  have hKsrcOne : 1 ≤ K_src := le_add_of_nonneg_right (by positivity)
  have hKsrcBound : (4 : ℝ) ^ k * C_out ≤ K_src := le_add_of_nonneg_left zero_le_one
  let D : ℝ := C_in * (4 : ℝ) ^ (k + 2) * C_reg * K_src
  have hDpos : 0 < D := by
    dsimp only [D, K_src]
    positivity
  refine ⟨D, hDpos, ?_⟩
  intro u f hWeak source hSource0 hSourceW
  obtain ⟨uB, fB, hURead, hFRead, _, _, _, hFromSource⟩ := hSolve u f hWeak
  let sourceRes : List (Fin 4) → Lp F 2 physOuterFlat := fun w => R_out (source w)
  let sourceNorm : List (Fin 4) → Lp F 2 normOuterFlat := J_out sourceRes
  have hSourceRes0 : (fun x : E => sourceRes [] x) =ᵐ[physOuterFlat] fun x => lith (f x) :=
    (hRoutAE (source [])).trans (ae_mono (Measure.restrict_mono hOutSub le_rfl) hSource0)
  have hSourceNormRead : (fun x : E => sourceNorm [] x) =ᵐ[normOuterFlat] fun x => lith (f (x₀ + L x)) :=
    (hJoutAE sourceRes).trans
      (ae_comp_of_scaled_map e normOuterFlat physOuterFlat (inv_pos.mpr hJac) hMapOut hSourceRes0)
  have hFReadFlat : (fun x : E => fB x) =ᵐ[normOuterFlat] fun x => lith (f (x₀ + L x)) :=
    hAcOuter.ae_eq hFRead
  have hSourceNorm0 : (fun x : E => sourceNorm [] x) =ᵐ[normOuterFlat] fun x => fB x :=
    hSourceNormRead.trans hFReadFlat.symm
  have hSourceNormW : WeakJets r normOuter k sourceNorm :=
    hJoutW sourceRes (hRoutW k source hSourceW)
  obtain ⟨jetsNorm, hJetsNorm0, hJetsNormW, hJetsNormBound⟩ :=
    hFromSource sourceNorm hSourceNorm0 hSourceNormW
  let jetsPhys : List (Fin 4) → Lp F 2 physInnerFlat := Jback_in jetsNorm
  let jets : List (Fin 4) → Lp F 2 innerFlat := fun w => R_in (jetsPhys w)
  have hUReadFlat : (fun x : E => uB x) =ᵐ[normInnerFlat] fun x => lith (u (x₀ + L x)) :=
    ae_mono (Measure.restrict_mono hNormInSubOut le_rfl) (hAcOuter.ae_eq hURead)
  have hJetsNormU : (fun x : E => jetsNorm [] x) =ᵐ[normInnerFlat] fun x => lith (u (x₀ + L x)) :=
    hJetsNorm0.trans hUReadFlat
  have hJetsPhys0 : (fun x : E => jetsPhys [] x) =ᵐ[physInnerFlat] fun x => lith (u x) := by
    have hBack : (fun x : E => jetsNorm [] (e.symm x)) =ᵐ[physInnerFlat]
        fun x => lith (u (x₀ + L (e.symm x))) :=
      ae_comp_of_scaled_map e.symm physInnerFlat normInnerFlat
        (inv_pos.mpr (inv_pos.mpr hJac)) hMapInBack hJetsNormU
    filter_upwards [hJinAE jetsNorm, hBack] with x hx hy
    exact hx.trans (hy.trans (congrArg (fun z => lith (u z)) (e.apply_symm_apply x)))
  have hJets0 : (fun x : E => jets [] x) =ᵐ[innerFlat] fun x => lith (u x) :=
    (hRinAE (jetsPhys [])).trans (ae_mono (Measure.restrict_mono hInSub le_rfl) hJetsPhys0)
  have hJetsW : W innerBall (k + 2) jets :=
    hRinW (k + 2) jetsPhys (hJinW jetsNorm hJetsNormW)
  refine ⟨jets, hJets0, hJetsW, ?_⟩
  intro m i hm
  let S_orig : ℝ := ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖
  let S_norm : ℝ := ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖sourceNorm (List.ofFn a)‖
  have hSorigNonneg : 0 ≤ S_orig :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSnormNonneg : 0 ≤ S_norm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSnormLe : S_norm ≤ ((4 : ℝ) ^ k * C_out) * S_orig := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    let rowOrig : ℝ := ∑ c : Fin j.val → Fin 4, ‖source (List.ofFn c)‖
    have hRowNonneg : 0 ≤ rowOrig := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hEntry (a : Fin j.val → Fin 4) : ‖sourceNorm (List.ofFn a)‖ ≤ C_out * rowOrig := by
      calc
        ‖sourceNorm (List.ofFn a)‖ ≤ C_out * ∑ c : Fin j.val → Fin 4, ‖sourceRes (List.ofFn c)‖ :=
          hJoutBound sourceRes j.val a hj
        _ ≤ C_out * rowOrig :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ => hRoutNorm (source (List.ofFn c))) hCoutPos.le
    calc
      (∑ a : Fin j.val → Fin 4, ‖sourceNorm (List.ofFn a)‖) ≤ (4 : ℝ) ^ k * (C_out * rowOrig) :=
        sum_fin_words_const_le hj (mul_nonneg hCoutPos.le hRowNonneg) _ hEntry
      _ = ((4 : ℝ) ^ k * C_out) * rowOrig := (mul_assoc _ _ _).symm
  have hDataScale : ‖u‖ + ‖f‖ + S_norm ≤ K_src * (‖u‖ + ‖f‖ + S_orig) := by
    have huScale : ‖u‖ ≤ K_src * ‖u‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hKsrcOne (norm_nonneg u)
    have hfScale : ‖f‖ ≤ K_src * ‖f‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hKsrcOne (norm_nonneg f)
    have hSScale : S_norm ≤ K_src * S_orig :=
      hSnormLe.trans (mul_le_mul_of_nonneg_right hKsrcBound hSorigNonneg)
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add huScale hfScale) hSScale
  have hRHSNonneg : 0 ≤ C_reg * (‖u‖ + ‖f‖ + S_norm) :=
    mul_nonneg hCregPos.le (add_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg f)) hSnormNonneg)
  calc
    ‖jets (List.ofFn i)‖ ≤ ‖jetsPhys (List.ofFn i)‖ := hRinNorm (jetsPhys (List.ofFn i))
    _ ≤ C_in * ∑ b : Fin m → Fin 4, ‖jetsNorm (List.ofFn b)‖ := hJinBound jetsNorm m i hm
    _ ≤ C_in * ((4 : ℝ) ^ (k + 2) * (C_reg * (‖u‖ + ‖f‖ + S_norm))) :=
      mul_le_mul_of_nonneg_left
        (sum_fin_words_const_le hm hRHSNonneg _ fun b => hJetsNormBound m b hm) hCinPos.le
    _ ≤ C_in * ((4 : ℝ) ^ (k + 2) * (C_reg * (K_src * (‖u‖ + ‖f‖ + S_orig)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hDataScale hCregPos.le) (by positivity)) hCinPos.le
    _ = D * (‖u‖ + ‖f‖ + S_orig) := by
      dsimp only [D]
      ring

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
