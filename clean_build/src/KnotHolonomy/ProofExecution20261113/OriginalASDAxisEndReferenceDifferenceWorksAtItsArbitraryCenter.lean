import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedConnectionSuppliesTheEntireWeightedHessianPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLowScalarInverseGivesItsExactTransportedReferenceForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDSameTransportedReferenceForcingHasTheCombinedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalHighEndReturnEnergiesSumAgainstTheActualInputJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceSuppliesTheTranslatedStripForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis Module

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter

open private single_const append_single_empty append_pair_empty append_two_singles cons_single cons_empty update_single swap_pair from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors

open private compact_density_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover

universe u

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Field (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Word := List (Fin 4)
private abbrev Flat (O : Set Coord) := (volume : Measure Coord).restrict O
private abbrev Jets (d : ℕ) (O : Set Coord) := Word → Lp (Field d) 2 (Flat O)
private abbrev Box : Set Coord := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}

private def dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

private def deriv {d : ℕ} (v : Coord → Field d) (i : Fin 4) (x : Coord) : Field d :=
  fderiv ℝ v x (dir i)

private def Weak {d : ℕ} (O : Set Coord) (m : ℕ) (jets : Jets d O) : Prop :=
  ∀ (word : Word) (i : Fin 4), word.length < m → ∀ v : Coord → Field d,
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O →
    (∫ x : Coord, inner ℝ (jets (i :: word) x) (v x) ∂(Flat O)) =
      -(∫ x : Coord, inner ℝ (jets word x) (deriv v i x) ∂(Flat O))

private def mass {d : ℕ} {O : Set Coord} (m : ℕ) (jets : Jets d O) : ℝ :=
  ∑ j : Fin (m+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖

private theorem addLeft_ball (x₀ : Coord) (R : ℝ) :
    (fun z : Coord => x₀ + z) ⁻¹' Metric.ball x₀ R = Metric.ball 0 R := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

private theorem addLeft_closedBall (x₀ : Coord) (R : ℝ) :
    (fun z : Coord => x₀ + z) ⁻¹' Metric.closedBall x₀ R = Metric.closedBall 0 R := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]

private theorem translate_restricted_volume (x₀ : Coord) (O : Set Coord) :
    MeasurePreserving (fun z : Coord => x₀ + z)
      (Flat ((fun z : Coord => x₀ + z) ⁻¹' O)) (Flat O) := by
  let e : Coord ≃ₜ Coord := Homeomorph.addLeft x₀
  have hEmb : MeasurableEmbedding (e : Coord → Coord) := e.toMeasurableEquiv.measurableEmbedding
  have hVol : Measure.map (e : Coord → Coord) (volume : Measure Coord) = volume :=
    (measurePreserving_add_left (volume : Measure Coord) x₀).map_eq
  refine ⟨hEmb.measurable, ?_⟩
  change Measure.map (e : Coord → Coord) ((volume : Measure Coord).restrict
    ((e : Coord → Coord) ⁻¹' O)) = _
  rw [← hEmb.restrict_map, hVol]

private theorem translate_ordered_jets (d : ℕ) (x₀ : Coord) (O : Set Coord) (hO : IsOpen O) :
    let τ := fun z : Coord => x₀ + z
    let σ := fun x : Coord => x - x₀
    let O₀ := τ ⁻¹' O
    ∃ pull : Lp (Field d) 2 (Flat O) ≃L[ℝ] Lp (Field d) 2 (Flat O₀),
      (∀ f, (fun z : Coord => pull f z) =ᵐ[Flat O₀] fun z => f (τ z)) ∧
      (∀ f, (fun x : Coord => pull.symm f x) =ᵐ[Flat O] fun x => f (σ x)) ∧
      (∀ f, ‖pull f‖ = ‖f‖) ∧
      (∀ f, ‖pull.symm f‖ = ‖f‖) ∧
      (∀ m (v : Jets d O), Weak O m v → Weak O₀ m (fun word => pull (v word))) ∧
      (∀ m (v : Jets d O₀), Weak O₀ m v → Weak O m (fun word => pull.symm (v word))) := by
  intro τ σ O₀
  let L := ContinuousLinearEquiv.refl ℝ Coord
  have hDet : |LinearMap.det L.toLinearEquiv.toLinearMap| = 1 := by
    change |LinearMap.det (LinearMap.id : Coord →ₗ[ℝ] Coord)| = 1
    simp
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| := hDet.symm ▸ zero_lt_one
  have hVol : Measure.map (fun x : Coord => x₀ + L x) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume := by
    rw [hDet, inv_one, ENNReal.ofReal_one, one_smul]
    exact (measurePreserving_add_left (volume : Measure Coord) x₀).map_eq
  obtain ⟨pull, hPull, hBack, _, _, _, _, hAll⟩ :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      d x₀ L hJac hVol O hO
  have hNorm (f : Lp (Field d) 2 (Flat O)) : ‖pull f‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hPull f)]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (translate_restricted_volume x₀ O))
  have hNormBack (f : Lp (Field d) 2 (Flat O₀)) : ‖pull.symm f‖ = ‖f‖ := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hNorm (pull.symm f)).symm
  have hWord {A : Type} [AddCommMonoid A] [Module ℝ A] (v : Word → A) (word : Word) :
      (∑ a : Fin word.length → Fin 4,
        (∏ j : Fin word.length, (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) • v (List.ofFn a)) =
          v word := by
    classical
    rw [Finset.sum_eq_single word.get]
    · have hOne : (∏ j : Fin word.length, (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (word.get j)) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [L]
      rw [hOne, one_smul, List.ofFn_get]
    · intro a _ hNe
      have hEx : ∃ j : Fin word.length, a j ≠ word.get j := by
        by_contra hAll
        push Not at hAll
        exact hNe (funext hAll)
      obtain ⟨j, hj⟩ := hEx
      have hEntry : (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j) = 0 := by
        change (EuclideanSpace.single (word.get j) (1 : ℝ)).ofLp (a j) = 0
        rw [PiLp.single_apply]
        split_ifs with h
        · exact absurd h hj
        · rfl
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hEntry, zero_smul]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ _))
  refine ⟨pull, hPull, hBack, hNorm, hNormBack, ?_, ?_⟩
  · intro m v hv word i hw test ht
    obtain ⟨_, _, hFwd, _, _, _⟩ := hAll m
    have h := (hFwd v).mp hv word i hw test ht
    dsimp only at h
    rw [hWord (fun w => pull (v w)) (i :: word), hWord (fun w => pull (v w)) word] at h
    exact h
  · intro m v hv word i hw test ht
    obtain ⟨_, _, _, hBwd, _, _⟩ := hAll m
    have h := (hBwd v).mp hv word i hw test ht
    dsimp only at h
    change (∫ x : Coord, inner ℝ
      ((∑ a : Fin (i :: word).length → Fin 4,
        (∏ j : Fin (i :: word).length, (L (EuclideanSpace.single ((i :: word).get j) (1 : ℝ))).ofLp (a j)) •
          pull.symm (v (List.ofFn a))) x) (test x) ∂(Flat O)) =
      -(∫ x : Coord, inner ℝ
        ((∑ a : Fin word.length → Fin 4,
          (∏ j : Fin word.length, (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
            pull.symm (v (List.ofFn a))) x) (deriv test i x) ∂(Flat O)) at h
    rw [hWord (fun w => pull.symm (v w)) (i :: word), hWord (fun w => pull.symm (v w)) word] at h
    exact h

private theorem shift_back_preserves_ball (x₀ : Coord) (r : ℝ) :
    MeasurePreserving (fun x : Coord => x - x₀)
      (Flat (Metric.ball x₀ r)) (Flat (Metric.ball 0 r)) := by
  let e := (Homeomorph.addLeft x₀).toMeasurableEquiv
  have hf := translate_restricted_volume x₀ (Metric.ball x₀ r)
  rw [addLeft_ball] at hf
  have hb := MeasurePreserving.symm e hf
  convert hb using 1
  funext x
  change x - x₀ = -x₀ + x
  abel

private theorem shifted_jet_read_on_inner {d : ℕ} (x₀ : Coord) {R r : ℝ}
    (hr : r ≤ R)
    (pull : Lp (Field d) 2 (Flat (Metric.ball x₀ R)) ≃L[ℝ] Lp (Field d) 2 (Flat (Metric.ball 0 R)))
    (hPull : ∀ f, (fun z : Coord => pull f z) =ᵐ[Flat (Metric.ball 0 R)] fun z => f (x₀+z))
    (f : Lp (Field d) 2 (Flat (Metric.ball x₀ R))) :
    (fun x : Coord => pull f (x-x₀)) =ᵐ[Flat (Metric.ball x₀ r)] fun x => f x := by
  have hle : Flat (Metric.ball (0 : Coord) r) ≤ Flat (Metric.ball 0 R) :=
    Measure.restrict_mono_set _ (Metric.ball_subset_ball hr)
  have hAE := (shift_back_preserves_ball x₀ r).quasiMeasurePreserving.ae_eq_comp
    ((hPull f).filter_mono (ae_mono hle))
  filter_upwards [hAE] with x hx
  change pull f (x-x₀) = f (x₀ + (x-x₀)) at hx
  simpa only [show x₀ + (x-x₀) = x by abel] using hx

private theorem recenter_closed_window (U : Set Coord) (x₀ : Coord) (R : ℝ)
    (hClosed : Metric.closedBall x₀ R ⊆ U) (hBox : Metric.closedBall (0 : Coord) R ⊆ Box) :
    Metric.closedBall (0 : Coord) R ⊆ ((fun z : Coord => x₀+z) ⁻¹' U) ∩ Box := by
  intro x hx
  have h : x ∈ (fun z : Coord => x₀+z) ⁻¹' Metric.closedBall x₀ R := by
    rwa [addLeft_closedBall]
  exact ⟨hClosed h, hBox hx⟩

open private iterEnd splitWord Mmul bracket shift smulM Terms Value from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets

private theorem iterEnd_add_left {d : ℕ} (x₀ : Coord) (word : Word)
    (M : Coord → Field d →L[ℝ] Field d) :
    iterEnd word (M ∘ fun z => x₀ + z) = iterEnd word M ∘ fun z => x₀ + z := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    funext z
    change fderiv ℝ (iterEnd word (M ∘ fun y => x₀ + y)) z (dir i) =
      fderiv ℝ (iterEnd word M) (x₀ + z) (dir i)
    rw [ih]
    exact congrArg (fun L : Coord →L[ℝ] (Field d →L[ℝ] Field d) => L (dir i))
      (fderiv_comp_add_left (f := iterEnd word M) (x := z) x₀)

private theorem hessian_value_add_left {d : ℕ} (x₀ z : Coord)
    (H : Field d →L[ℝ] Field d →L[ℝ] Field d)
    (ginv : Fin 4 → Fin 4 → Coord → ℝ) (Bφ : Fin 4 → Coord → Field d →L[ℝ] Field d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (a a₀ : Fin 4 → Word → Coord → Field d) (u u₀ : Word → Coord → Field d)
    (ha : ∀ i w, a₀ i w z = a i w (x₀ + z)) (hu : ∀ w, u₀ w z = u w (x₀ + z))
    (word : Word) :
    Value H (fun i j => ginv i j ∘ fun y => x₀ + y)
      (fun i => Bφ i ∘ fun y => x₀ + y)
      (fun i j k => Γ i j k ∘ fun y => x₀ + y) a₀ u₀ word z =
    Value H ginv Bφ Γ a u word (x₀ + z) := by
  have hScalar (c : Coord → ℝ) :
      smulM (d := d) (c ∘ fun y => x₀ + y) =
        smulM (d := d) c ∘ fun y => x₀ + y := rfl
  simp only [Value, Terms, Pi.add_apply, Pi.sub_apply, Mmul, bracket, shift,
    hScalar, iterEnd_add_left, Function.comp_apply, ha, hu]

/-- The Fourier estimate applies on the centered window. The physical weak slots,
their measures, and every ordered coefficient formula are then carried back. -/
private theorem recentered_hessian_product
    (d : ℕ) (U : Set Coord) (x₀ : Coord) (R r₁ r₂ : ℝ)
    (hU : IsOpen U) (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hr₁R : r₁ < R)
    (hClosed : Metric.closedBall x₀ R ⊆ U) (hBox : Metric.closedBall (0 : Coord) R ⊆ Box)
    (ginv : Fin 4 → Fin 4 → Coord → ℝ) (Bφ : Fin 4 → Coord → Field d →L[ℝ] Field d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (ginv i j) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (Bφ i) U) (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U)
    (H : Field d →L[ℝ] Field d →L[ℝ] Field d) (s m : ℕ)
    (hs : 4 ≤ s) (hm : m + 1 ≤ s) :
    let outer := Metric.ball x₀ R
    let innerBall := Metric.ball x₀ r₂
    ∃ D > (0 : ℝ), ∀ (a : Fin 4 → Jets d outer) (u : Jets d outer),
      (∀ i, Weak outer s (a i)) → Weak outer (m + 1) u →
      ∃ out : Jets d innerBall,
        Weak innerBall m out ∧
        (∀ word, word.length ≤ m → (fun x : Coord => out word x) =ᵐ[Flat innerBall]
          Value H ginv Bφ Γ (fun i w x => a i w x) (fun w x => u w x) word) ∧
        ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
          let massA := ∑ j : Fin 4, mass s (a j)
          ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) * mass (m + 1) u := by
  intro outer innerBall
  let τ := fun z : Coord => x₀ + z
  let U₀ := τ ⁻¹' U
  let outer₀ := Metric.ball (0 : Coord) R
  let inner₀ := Metric.ball (0 : Coord) r₂
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add contDiff_id
  have hU₀ : IsOpen U₀ := hU.preimage hτ.continuous
  have hComp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Coord → F} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (f ∘ τ) U₀ :=
    hf.comp hτ.contDiffOn fun _ hz => hz
  have hO := translate_ordered_jets d x₀ outer Metric.isOpen_ball
  have hI := translate_ordered_jets d x₀ innerBall Metric.isOpen_ball
  dsimp only at hO hI
  rw [addLeft_ball x₀ R] at hO
  rw [addLeft_ball x₀ r₂] at hI
  obtain ⟨pull, hPull, _, hNorm, _, hWeak, _⟩ := hO
  obtain ⟨put, _, hPut, _, hPutNorm, _, hWeakBack⟩ := hI
  obtain ⟨D, hD, build⟩ :=
    OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets.the_same_two_first_order_and_all_lower_connection_terms_have_their_ordered_weak_jets
      d U₀ 0 R r₁ r₂ hU₀ hr₂ hr₂₁ hr₁R (recenter_closed_window U x₀ R hClosed hBox)
      (fun i j => ginv i j ∘ τ) (fun i => Bφ i ∘ τ) (fun i j l => Γ i j l ∘ τ)
      (fun i j => hComp (hG i j)) (fun i => hComp (hB i)) (fun i j l => hComp (hΓ i j l))
      H s m hs hm
  refine ⟨D, hD, ?_⟩
  intro a u ha hu
  let ac : Fin 4 → Jets d outer₀ := fun i w => pull (a i w)
  let uc : Jets d outer₀ := fun w => pull (u w)
  obtain ⟨out₀, hOut, hOutRead, hOutNorm⟩ :=
    build ac uc (fun i => hWeak s (a i) (ha i)) (hWeak (m + 1) u hu)
  let out : Jets d innerBall := fun w => put.symm (out₀ w)
  refine ⟨out, hWeakBack m out₀ hOut, ?_, ?_⟩
  · have hr : r₂ ≤ R := hr₂₁.le.trans hr₁R.le
    have hA : ∀ᵐ x ∂(Flat innerBall), ∀ (i : Fin 4) (w : Word), ac i w (x - x₀) = a i w x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun w =>
        shifted_jet_read_on_inner (d := d) x₀ hr pull hPull (a i w)
    have hU : ∀ᵐ x ∂(Flat innerBall), ∀ w : Word, uc w (x - x₀) = u w x :=
      ae_all_iff.mpr fun w => shifted_jet_read_on_inner (d := d) x₀ hr pull hPull (u w)
    intro word hw
    have hCenteredRead : (fun z : Coord => out₀ word z) =ᵐ[Flat inner₀]
        Value H (fun i j => ginv i j ∘ τ) (fun i => Bφ i ∘ τ) (fun i j k => Γ i j k ∘ τ)
          (fun i w z => ac i w z) (fun w z => uc w z) word :=
      hOutRead word hw
    have hRead := (shift_back_preserves_ball x₀ r₂).quasiMeasurePreserving.ae_eq_comp
      hCenteredRead
    filter_upwards [hPut (out₀ word), hRead, hA, hU] with x hx hy hax hux
    refine hx.trans (hy.trans ?_)
    have hTranslate : x₀ + (x - x₀) = x := by abel
    have hax' (i : Fin 4) (w : Word) : ac i w (x - x₀) = a i w (x₀ + (x - x₀)) := by
      rw [hTranslate]
      exact hax i w
    have hux' (w : Word) : uc w (x - x₀) = u w (x₀ + (x - x₀)) := by
      rw [hTranslate]
      exact hux w
    have hValue := hessian_value_add_left x₀ (x - x₀) H ginv Bφ Γ
      (fun i w z => a i w z) (fun i w z => ac i w z) (fun w z => u w z)
      (fun w z => uc w z) hax' hux' word
    rw [hTranslate] at hValue
    exact hValue
  · intro k i hk
    have hb := hOutNorm k i hk
    change ‖put.symm (out₀ (List.ofFn i))‖ ≤ _
    rw [hPutNorm]
    simpa only [ac, uc, hNorm, mass] using hb


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"AXIS_ARBITRARY_CENTER:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush


run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem smooth_physical_hessian_difference_trace :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  ∀ (a : Tensor 1), CovariantSobolev.SmoothTensor ad a →
    let A := ASDAdjoint.addToConnection E Aref a;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A),
      ∀ (u : Tensor 0), CovariantSobolev.SmoothTensor ad u →
        ∃ H : Tensor 2,
          (∀ (q : P) (x y : Tan q),
            H q ![x,y] =
              Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) +
              Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![y]) +
              Br q (a q ![y]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![x]) +
              Br q (a q ![x]) (Br q (a q ![y]) (u q 0))) ∧
          (∀ (q : P) (x y : Tan q),
            CovariantSobolev.jetAt ad g DA.val u 2 q ![x,y] -
              CovariantSobolev.jetAt ad g Dref.val u 2 q ![x,y] = H q ![x,y]) ∧
          scalarNativeDeltaCore E J g A DA u - scalarNativeDeltaCore E J g Aref Dref u =
            originalScalarMetricTrace E g H
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Tan Tensor Br a ha A DA u hu
  have bracket :=
    OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule.the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule
      S hGeom
  let a₁ : Tensor 2 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1
  let u₁ : Tensor 1 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref u hu 1
  have ha₁ : CovariantSobolev.SmoothTensor ad a₁ :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha 1
  have hu₁ : CovariantSobolev.SmoothTensor ad u₁ :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref u hu 1
  obtain ⟨b,hb,_,hbAppend,hbRule⟩ := bracket 1 0 a u ha hu
  obtain ⟨U,_,_,hUAppend,_⟩ := bracket 2 0 a₁ u ha₁ hu
  obtain ⟨V,_,_,hVAppend,_⟩ := bracket 1 1 a u₁ ha hu₁
  obtain ⟨W,_,_,hWAppend,_⟩ := bracket 1 1 a b ha hb
  have hbVal (q : P) (x : Tan q) : b q ![x] = Br q (a q ![x]) (u q 0) := by
    simpa only [append_single_empty] using hbAppend q ![x] 0
  have hUVal (q : P) (x y : Tan q) :
      U q ![x,y] = Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) := by
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref a ha 1 q)
      (![x,y] : Fin 2 → Tan q)
    change a₁ q ![x,y] = _ at he
    calc
      _ = Br q (a₁ q ![x,y]) (u q 0) := by
        simpa only [append_pair_empty] using hUAppend q ![x,y] 0
      _ = _ := congrArg (fun t : ASDAdjoint.Fiber E q => Br q t (u q 0)) he
  have hVVal (q : P) (x y : Tan q) :
      V q ![x,y] = Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![y]) := by
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref u hu 1 q)
      (![y] : Fin 1 → Tan q)
    change u₁ q ![y] = _ at he
    calc
      _ = Br q (a q ![x]) (u₁ q ![y]) := by
        simpa only [append_two_singles] using hVAppend q ![x] ![y]
      _ = _ := congrArg (Br q (a q ![x])) he
  have hWVal (q : P) (x y : Tan q) : W q ![x,y] = Br q (a q ![x]) (b q ![y]) := by
    simpa only [append_two_singles] using hWAppend q ![x] ![y]
  have hbJet (q : P) (x y : Tan q) :
      CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] = U q ![x,y] + V q ![y,x] := by
    rw [hUVal, hVVal]
    have hPair : (Fin.cons x ![y] : Fin 2 → Tan q) = ![x,y] := by
      funext i
      fin_cases i <;> rfl
    have hSingle : (Fin.cons x (0 : Fin 0 → Tan q) : Fin 1 → Tan q) = ![x] := by
      funext i
      fin_cases i
      rfl
    have he := hbRule q x ![y] 0
    simp only [append_single_empty] at he
    change CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons x ![y]) =
      Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q (Fin.cons x ![y])) (u q 0) +
      Br q (a q ![y]) (CovariantSobolev.jetAt ad g Dref.val u 1 q
        (Fin.cons x (0 : Fin 0 → Tan q))) at he
    have hLeft (T : Tensor 1) : CovariantSobolev.jetAt ad g Dref.val T 1 q (Fin.cons x ![y]) =
        CovariantSobolev.jetAt ad g Dref.val T 1 q ![x,y] :=
      congrArg (fun t : Fin 2 → Tan q => CovariantSobolev.jetAt ad g Dref.val T 1 q t) hPair
    have hRight : CovariantSobolev.jetAt ad g Dref.val u 1 q (Fin.cons x (0 : Fin 0 → Tan q)) =
        CovariantSobolev.jetAt ad g Dref.val u 1 q ![x] :=
      congrArg (fun t : Fin 1 → Tan q => CovariantSobolev.jetAt ad g Dref.val u 1 q t) hSingle
    exact ((hLeft b).symm.trans he).trans (congrArg₂ (· + ·)
      (congrArg (fun t => Br q t (u q 0)) (hLeft a))
      (congrArg (Br q (a q ![y])) hRight))
  run_tac liftM (recordBoundary "EXACT_FOUR_BRACKET_TENSORS_AND_FIRST_BRACKET_JET")
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let Vswap : Tensor 2 := fun q => (V q).domDomCongr τ
  have hVswap (q : P) (x y : Tan q) : Vswap q ![x,y] = V q ![y,x] :=
    congrArg (V q) (swap_pair x y)
  let H : Tensor 2 := fun q => U q + V q + Vswap q + W q
  have hH (q : P) (x y : Tan q) :
      CovariantSobolev.jetAt ad g DA.val u 2 q ![x,y] -
      CovariantSobolev.jetAt ad g Dref.val u 2 q ![x,y] = H q ![x,y] := by
    obtain ⟨X,hX,hx⟩ := original_global_smooth_vector_field_with_value q x
    obtain ⟨Y,hY,hy⟩ := original_global_smooth_vector_field_with_value q y
    let field := CovariantSobolev.VectorField (n := 4) (M := P)
    let L : Fin 2 → field := Fin.cons X (fun _ : Fin 1 => Y)
    have hL (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun z => (⟨z,L i z⟩ : TangentBundle (𝓡 4) P)) q := by
      fin_cases i
      · exact hX.contMDiffAt.mdifferentiableAt (by simp)
      · exact hY.contMDiffAt.mdifferentiableAt (by simp)
    have hLval : (fun i => L i q) = ![x,y] := by
      funext i
      fin_cases i
      · exact hx
      · exact hy
    let bY : ASDAdjoint.Section E := fun z => b z ![Y z]
    let lc := CovariantSobolev.leviCivitaFormula g Y X q
    have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g Dref.val b hb q L hL
    have hFirst := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val b hb q)
      (![x,y] : Fin 2 → Tan q)
    have hbStep : Dref.val bY q (X q) - b q ![lc] =
        CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] := by
      rw [hLval, hFirst] at hStep
      simp only [CovariantSobolev.covariantStep, L, Fin.cons_zero, Fin.cons_succ] at hStep
      have hSection : (fun z : P => b z (fun _ : Fin 1 => Y z)) = bY := by
        funext z
        exact congrArg (b z) (single_const (Y z))
      have hCorrection : b q (fun _ : Fin 1 => lc) = b q ![lc] :=
        congrArg (b q) (single_const lc)
      have hSum :
          (∑ i : Fin 1, b q (fun j =>
            (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
              b q (fun _ : Fin 1 => lc) := by
        rw [Fin.sum_univ_one, update_single]
      rw [hSection] at hStep
      change Dref.val bY q (X q) -
          (∑ i : Fin 1, b q (fun j =>
            (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
          CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] at hStep
      rw [hSum, hCorrection] at hStep
      exact hStep
    have hEvalA (z : P) (v : Tan z) : a z (fun _ : Fin 1 => v) = a z ![v] :=
      congrArg (a z) (single_const v)
    have hYRead : (fun z : P => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) = bY := by
      funext z
      rw [hEvalA]
      exact (hbVal z (Y z)).symm
    have huRead : CovariantSobolev.jetAt ad g Dref.val u 1 q ![y] =
        Dref.val (fun z => u z 0) q y :=
      actual_scalar_first_jet_is_native_derivative E J g Aref Dref u q ![y]
    have hDiff := original_actual_scalar_second_native_jet_connection_difference_value E J g
      Aref Dref a DA u hu X Y hX hY q
    change _ = Dref.val (fun z => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) q (X q) +
      Br q (a q (fun _ : Fin 1 => X q)) (Dref.val (fun z => u z 0) q (Y q)) +
      Br q (a q (fun _ : Fin 1 => X q))
        (Br q (a q (fun _ : Fin 1 => Y q)) (u q 0)) -
      Br q (a q (fun _ : Fin 1 => lc)) (u q 0) at hDiff
    rw [hYRead] at hDiff
    simp only [hEvalA,hx,hy] at hDiff
    rw [← huRead, ← hVVal q x y, ← hbVal q y, ← hWVal q x y, ← hbVal q lc] at hDiff
    rw [hDiff]
    calc
      _ = (Dref.val bY q x - b q ![lc]) + V q ![x,y] + W q ![x,y] := by abel
      _ = H q ![x,y] := by
        rw [← hx, hbStep, hbJet, hx]
        simp only [H, add_apply, hVswap]
        abel
  run_tac liftM (recordBoundary "NATIVE_HESSIAN_DIFFERENCE_WITH_SAME_LEVI_CIVITA_CORRECTION")
  have hForm (q : P) (x y : Tan q) : H q ![x,y] =
      Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) +
      Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![y]) +
      Br q (a q ![y]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![x]) +
      Br q (a q ![x]) (Br q (a q ![y]) (u q 0)) := by
    change U q ![x,y] + V q ![x,y] + Vswap q ![x,y] + W q ![x,y] = _
    rw [hVswap,hUVal,hVVal,hVVal,hWVal,hbVal]
  refine ⟨H,hForm,hH,?_⟩
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  let m (i : Fin 4) := CovariantSobolev.metricFrame g q i
  let e (i : Fin 4) := CovariantSobolev.tangentFrame q i
  let R (i j : Fin 4) := (CovariantSobolev.metricGram g q)⁻¹ i j
  change -(∑ i : Fin 4, ∑ j : Fin 4,
      R i j • CovariantSobolev.jetAt ad g DA.val u 2 q ![e i,e j]) -
    -(∑ i : Fin 4, ∑ j : Fin 4,
      R i j • CovariantSobolev.jetAt ad g Dref.val u 2 q ![e i,e j]) =
      -(∑ i : Fin 4, H q ![m i,m i])
  rw [← original_scalar_second_jet_trace E J g A DA u hu q,
      ← original_scalar_second_jet_trace E J g Aref Dref u hu q]
  change -(∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val u 2 q ![m i,m i]) -
    -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val u 2 q ![m i,m i]) = _
  have hSum : (∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val u 2 q ![m i,m i]) -
      (∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val u 2 q ![m i,m i]) =
        ∑ i : Fin 4, H q ![m i,m i] := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hH q (m i) (m i)
  rw [← hSum]
  abel

private theorem actual_end_coefficient_preserves_bracket
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : ∀ r : P, NormedAddCommGroup (E.Fiber r) :=
      fun r => ASDSectors.FramedSU2Bundle.normedFiber E r;
    letI : ∀ r : P, InnerProductSpace ℂ (E.Fiber r) :=
      fun r => ASDSectors.FramedSU2Bundle.hermitianFiber E r;
    letI : ∀ r : P, NormedSpace ℝ (E.Fiber r) :=
      fun r => ASDSectors.FramedSU2Bundle.realNormedFiber E r;
    letI : ∀ r : P, IsScalarTower ℝ ℂ (E.Fiber r) :=
      fun r => ASDSectors.FramedSU2Bundle.scalarTower E r;
    letI : ∀ r : P, FiniteDimensional ℂ (E.Fiber r) :=
      fun r => ASDAdjoint.fiberFiniteDimensional E r;
    letI : ∀ r : P, CompleteSpace (E.Fiber r) :=
      fun r => ASDAdjoint.fiberCompleteSpace E r;
    ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G e z hz;
      ∀ v w : ASDAdjoint.Fiber E q,
        originalActualAdjointEndCoefficientLinear E e q (originalAdjointCommutator (E.Fiber q) v w) =
          originalAdjointCommutator SU2Model (originalActualAdjointEndCoefficientLinear E e q v)
            (originalActualAdjointEndCoefficientLinear E e q w) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ r : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber r) :=
    fun r => ASDSectors.FramedSU2Bundle.normedFiber E r
  letI : ∀ r : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber r) :=
    fun r => ASDSectors.FramedSU2Bundle.hermitianFiber E r
  letI : ∀ r : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber r) :=
    fun r => ASDSectors.FramedSU2Bundle.realNormedFiber E r
  letI : ∀ r : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber r) :=
    fun r => ASDSectors.FramedSU2Bundle.scalarTower E r
  letI : ∀ r : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber r) :=
    fun r => ASDAdjoint.fiberFiniteDimensional E r
  letI : ∀ r : ASDGeometry.Complement G, CompleteSpace (E.Fiber r) :=
    fun r => ASDAdjoint.fiberCompleteSpace E r
  intro e z hz q v w
  have hbase : q.val ∈ (if e then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (z.1,Completion.positiveTimeToEndTime z.2)
    cases e
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E e z hz
  let coef := originalActualAdjointEndCoefficientLinear E e q
  let act := OriginalAdjointUnitaryConjugation.adjointConjugation E q U
  have hEnd (T : ASDAdjoint.Fiber E q) : coef T = act T := by
    rw [show coef T = originalActualAdjointEndCoefficient E e q T from
      original_actual_adjoint_end_coefficient_linear_full_value E e q T]
    unfold originalActualAdjointEndCoefficient
    have hVal : ASDAdjoint.AdjointFiber.toEnd SU2Model (act T) =
        originalActualEndomorphismCoefficient E e q T := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := U.surjective x
      change U.toLinearEquiv.toEquiv (ASDAdjoint.AdjointFiber.toEnd _ T (U.toLinearEquiv.toEquiv.symm (U.toLinearEquiv.toEquiv y))) = _
      rw [Equiv.symm_apply_apply]
      calc
        _ = ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ T y) := hU _
        _ = originalActualEndomorphismCoefficient E e q T (ASDReference.endCoefficient E e q y) := by
          rw [original_actual_endomorphism_coefficient_full_value E e q hbase T,
            original_actual_end_framing_inverse_value E e q hbase y]
        _ = _ := congrArg (fun v => originalActualEndomorphismCoefficient E e q T v) (hU y).symm
    rw [← hVal]
    exact original_model_adjoint_coefficient_retraction_full_value _
  change coef (originalAdjointCommutator (E.Fiber q) v w) =
    originalAdjointCommutator SU2Model (coef v) (coef w)
  simp only [hEnd]
  exact original_actual_unitary_adjoint_conjugation_preserves_commutator E q U v w

set_option linter.style.haveILetI false in
private theorem smooth_physical_hessian_difference_transport :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  ∀ (e : Bool) (region : Set P),
    IsOpen region →
    (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
      f.source = region → Set.MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ v w : Tan q,
        g.tensor q v w = g.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G e z hz) =
          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
      ∀ (A₀ A₁ : Tensor 1),
        CovariantSobolev.SmoothTensor ad A₀ →
        CovariantSobolev.SmoothTensor ad A₁ →
        let C₀ := ASDAdjoint.addToConnection E Aref A₀;
        let C₁ := ASDAdjoint.addToConnection E Aref A₁;
        ∀ (DA₀ : ASDAdjoint.NativeAdjointConnection E J C₀)
          (DA₁ : ASDAdjoint.NativeAdjointConnection E J C₁) (u₀ u₁ : Tensor 0),
          CovariantSobolev.SmoothTensor ad u₀ →
          CovariantSobolev.SmoothTensor ad u₁ →
          ∀ q ∈ region,
            (∀ᶠ r in 𝓝 q, A₀ r = originalActualAdjointTensorPullback E J e f A₁ r) →
            (∀ᶠ r in 𝓝 q, u₀ r = originalActualAdjointTensorPullback E J e f u₁ r) →
            let Δ₀ := scalarNativeDeltaCore E J g C₀ DA₀;
            let Δ₁ := scalarNativeDeltaCore E J g C₁ DA₁;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            originalActualAdjointEndCoefficient E e q (Δ₀ u₀ q 0 - Δref u₀ q 0) =
              originalActualAdjointEndCoefficient E e (f q) (Δ₁ u₁ (f q) 0 - Δref u₁ (f q) 0)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P

  intro E J g Aref Dref ad hGeom Tan Tensor Br e region hOpen hRegion
    a ha f hSource hMaps hF hInv hMetric hForward A₀ A₁ hA₀ hA₁ C₀ C₁
    DA₀ DA₁ u₀ u₁ hu₀ hu₁ q hq hGermA hGermU Δ₀ Δ₁ Δref
  let coef (z : P) := originalActualAdjointEndCoefficientLinear E e z
  have hLie (r : P) (hr : r ∈ region) (v w : ASDAdjoint.Fiber E r) :
      coef r (Br r v w) = originalAdjointCommutator SU2Model (coef r v) (coef r w) := by
    obtain ⟨z,hz,_,rfl⟩ := (hRegion r).mp hr
    exact actual_end_coefficient_preserves_bracket E e z hz v w
  have hqInv : (coef q).IsInvertible := by
    obtain ⟨z,hz,_,rfl⟩ := (hRegion q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
  let D : Tan q →L[ℝ] Tan (f q) := mfderiv (𝓡 4) (𝓡 4) f q
  have coeff_pull {p : ℕ} (T₀ T₁ : Tensor p)
      (hT : T₀ q = originalActualAdjointTensorPullback E J e f T₁ q)
      (v : Fin p → Tan q) (v' : Fin p → Tan (f q)) (hV : ∀ i, D (v i) = v' i) :
      coef (f q) (T₁ (f q) v') = coef q (T₀ q v) := by
    simpa only [coef,original_actual_adjoint_end_coefficient_linear_full_value] using
      original_actual_tensor_pullback_coefficient_at_vectors E J e f T₀ T₁ q hqInv hT v v' (fun i => (hV i).symm)
  have coeff_first {p : ℕ} (T₀ T₁ : Tensor p)
      (hT₀ : CovariantSobolev.SmoothTensor ad T₀) (hT₁ : CovariantSobolev.SmoothTensor ad T₁)
      (hT : ∀ᶠ r in 𝓝 q, T₀ r = originalActualAdjointTensorPullback E J e f T₁ r)
      (v : Fin (CovariantSobolev.tensorRank p 1) → Tan q)
      (v' : Fin (CovariantSobolev.tensorRank p 1) → Tan (f q)) (hV : ∀ i, D (v i) = v' i) :
      coef (f q) (CovariantSobolev.jetAt ad g Dref.val T₁ 1 (f q) v') =
        coef q (CovariantSobolev.jetAt ad g Dref.val T₀ 1 q v) := by
    have hJ := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
      E J S.boundary S.reference hGeom.ends Dref g e region hOpen hRegion
      a ha f hSource hF hInv hMetric hForward T₀ T₁ hT₀ hT₁ q hq hT 1
    have h := coeff_pull _ _ hJ.self_of_nhds v v' hV
    rw [AdjointHigherCovariantJets.smoothJetTensor_full_value,
      AdjointHigherCovariantJets.smoothJetTensor_full_value] at h
    exact h
  have hA (x : Tan q) : coef (f q) (A₁ (f q) ![D x]) = coef q (A₀ q ![x]) :=
    coeff_pull A₀ A₁ hGermA.self_of_nhds ![x] ![D x] (fun i => by fin_cases i; rfl)
  have hU : coef (f q) (u₁ (f q) 0) = coef q (u₀ q 0) :=
    coeff_pull u₀ u₁ hGermU.self_of_nhds 0 0 (fun i => Fin.elim0 i)
  have hDA (x : Tan q) :
      coef (f q) (CovariantSobolev.jetAt ad g Dref.val A₁ 1 (f q) ![D x,D x]) =
        coef q (CovariantSobolev.jetAt ad g Dref.val A₀ 1 q ![x,x]) :=
    coeff_first A₀ A₁ hA₀ hA₁ hGermA ![x,x] ![D x,D x] (fun i => by fin_cases i <;> rfl)
  have hDU (x : Tan q) :
      coef (f q) (CovariantSobolev.jetAt ad g Dref.val u₁ 1 (f q) ![D x]) =
        coef q (CovariantSobolev.jetAt ad g Dref.val u₀ 1 q ![x]) :=
    coeff_first u₀ u₁ hu₀ hu₁ hGermU ![x] ![D x] (fun i => by fin_cases i; rfl)
  let terms (A : Tensor 1) (u : Tensor 0) (r : P) (x : Tan r) :=
    Br r (CovariantSobolev.jetAt ad g Dref.val A 1 r ![x,x]) (u r 0) +
      Br r (A r ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 r ![x]) +
      Br r (A r ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 r ![x]) +
      Br r (A r ![x]) (Br r (A r ![x]) (u r 0))
  have hTrace (A : Tensor 1) (hA : CovariantSobolev.SmoothTensor ad A)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref A))
      (u : Tensor 0) (hu : CovariantSobolev.SmoothTensor ad u) :
      ∃ H : Tensor 2, (∀ r x, H r ![x,x] = terms A u r x) ∧
        scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A) DA u - Δref u =
          originalScalarMetricTrace E g H := by
    obtain ⟨H, hH, _, hΔ⟩ := smooth_physical_hessian_difference_trace S hGeom A hA DA u hu
    exact ⟨H, fun r x => hH r x x, hΔ⟩
  obtain ⟨H₀, hH₀, hDelta₀⟩ := hTrace A₀ hA₀ DA₀ u₀ hu₀
  obtain ⟨H₁, hH₁, hDelta₁⟩ := hTrace A₁ hA₁ DA₁ u₁ hu₁
  have hCompare (x : Tan q) : coef q (H₀ q ![x,x]) = coef (f q) (H₁ (f q) ![D x,D x]) := by
    rw [hH₀ q x,hH₁ (f q) (D x)]
    dsimp only [terms]
    simp only [map_add,hLie q hq,hLie (f q) (hMaps hq),hDA,hDU,hA,hU]
  let frame := CovariantSobolev.metricFrame g
  let forward := fun i : Fin 4 => D (frame q i)
  have hONB (i j : Fin 4) : g.tensor (f q) (forward i) (forward j) = if i=j then 1 else 0 := by
    have hqsrc : q ∈ f.source := hSource.symm ▸ hq
    rw [show g.tensor (f q) (forward i) (forward j) = g.tensor q (frame q i) (frame q j) from
      (hMetric q hqsrc (frame q i) (frame q j)).symm]
    have hon := orthonormal_iff_ite.mp (CFCMetricReadout.originalMetricONB g q).orthonormal i j
    have heV (l : Fin 4) : (CFCMetricReadout.originalMetricONB g q l).val = frame q l := by
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) l]
      rfl
    change g.tensor q (CFCMetricReadout.originalMetricONB g q i).val
      (CFCMetricReadout.originalMetricONB g q j).val = _ at hon
    rwa [heV i,heV j] at hon
  have hTr := original_metric_trace_equals_actual_orthonormal_frame g (f q) (H₁ (f q)) forward hONB
  have hDel : coef q (originalScalarMetricTrace E g H₀ q 0) =
      coef (f q) (originalScalarMetricTrace E g H₁ (f q) 0) := by
    change coef q (-(∑ i : Fin 4, H₀ q ![frame q i,frame q i])) =
      coef (f q) (-(∑ i : Fin 4, H₁ (f q) ![frame (f q) i,frame (f q) i]))
    rw [hTr,map_neg,map_sum,map_neg,map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hCompare (frame q i))
  have hEq₀ := congrArg (fun T : Tensor 0 => T q 0) hDelta₀
  have hEq₁ := congrArg (fun T : Tensor 0 => T (f q) 0) hDelta₁
  change Δ₀ u₀ q 0 - Δref u₀ q 0 = _ at hEq₀
  change Δ₁ u₁ (f q) 0 - Δref u₁ (f q) 0 = _ at hEq₁
  rw [hEq₀,hEq₁]
  simpa only [coef,original_actual_adjoint_end_coefficient_linear_full_value] using hDel

run_cmd recordBoundary "SMOOTH_TRANSPORT_READY"





/-- Localize the actual time pullback within the regular physical manifold before using its germ. -/
private theorem localized_smooth_time_pullback :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  ∀ (e : Bool) (region : Set P), IsOpen region →
    (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (f : OpenPartialHomeomorph P P), f.source = region → MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      ∀ (p : ℕ) (v : Tensor p), CovariantSobolev.SmoothTensor ad v →
        ∀ q ∈ region, ∃ (R : Tensor p) (L : Set P),
          IsCompact L ∧ L ⊆ region ∧ CovariantSobolev.SmoothTensor ad R ∧
          (∀ r, r ∉ L → R r = 0) ∧
          (∀ᶠ r in 𝓝 q, R r = originalActualAdjointTensorPullback E J e f v r)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P

  intro E J ad Tensor endMap e region hOpen hRegion f hSource hMap hf hInv p v hv q hq
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  obtain ⟨L,hL,hInt,hSub⟩ := exists_compact_subset hOpen hq
  obtain ⟨χ,hOne,hZero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 4) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := q))
    (singleton_subset_iff.mpr hInt)
  have hSupp : tsupport (fun r => χ r) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro r hr
    by_contra hn
    exact hr (hZero r hn)
  let R : Tensor p := fun r => χ r • originalActualAdjointTensorPullback E J e f v r
  have hR : CovariantSobolev.SmoothTensor ad R :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth E J e region
      hOpen hRegion f hSource hMap hf hInv χ χ.contMDiff (hSupp.trans hSub) v hv
  refine ⟨R,L,hL,hSub,hR,?_,?_⟩
  · intro r hr
    simp [R,hZero r hr]
  · filter_upwards [hOne.filter_mono (nhds_le_nhdsSet (mem_singleton q))] with r hr
    change χ r = 1 at hr
    change χ r • originalActualAdjointTensorPullback E J e f v r = _
    rw [hr,one_smul]

run_cmd recordBoundary "ACTUAL_SMOOTH_TIME_GERM_READY"


section FirstJet

private abbrev AxisCoords := Model 4
private abbrev LiteralFiber (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev axisVolume : Measure AxisCoords := volume
private abbrev coordinateDirection (i : Fin 4) : AxisCoords :=
  EuclideanSpace.single i (1 : ℝ)
private abbrev coordinateWeakJet (r : ℕ) (W : Set AxisCoords) (k : ℕ)
    (jets : List (Fin 4) → Lp (LiteralFiber r) 2 (axisVolume.restrict W)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : AxisCoords → LiteralFiber r, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ z : AxisCoords, inner ℝ (jets (i :: word) z) (v z) ∂(axisVolume.restrict W)) =
        -(∫ z : AxisCoords, inner ℝ (jets word z) (fderiv ℝ v z (coordinateDirection i))
          ∂(axisVolume.restrict W))

/-- A smooth regular germ identifies the actual first entries of the measured weak array. -/
private theorem same_first_slots_of_smooth_read (r k : ℕ)
    (W Wreg : Set AxisCoords) (hW : IsOpen W) (hReg : IsOpen Wreg) (hSub : Wreg ⊆ W)
    (a : List (Fin 4) → Lp (LiteralFiber r) 2 (axisVolume.restrict W))
    (hWeak : coordinateWeakJet r W k a) (hk : 1 ≤ k)
    (f : AxisCoords → LiteralFiber r) (hf : ContDiffOn ℝ ∞ f Wreg)
    (hZero : (fun z : AxisCoords => a [] z) =ᵐ[axisVolume.restrict Wreg] f) :
    ∀ i : Fin 4, (fun z : AxisCoords => a [i] z) =ᵐ[axisVolume.restrict Wreg]
      fun z => fderiv ℝ f z (coordinateDirection i) := by
  have h :=
    OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives.the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part
      r W Wreg hW hReg hSub k a (fun word i hi v hv => hWeak word i hi v hv.1 hv.2.1 hv.2.2)
      f hf hZero
  intro i
  exact h.1 [i] hk

/-- The actual first reads of an arbitrary completed input satisfy the weak tests across the axis. -/
private theorem first_reads_cross_axis (r : ℕ) {W : Set AxisCoords} (hW : IsOpen W)
    (z : Lp (LiteralFiber r) 2 (axisVolume.restrict W))
    (d : Fin 4 → Lp (LiteralFiber r) 2 (axisVolume.restrict W))
    (hReg : ∀ (i : Fin 4) (v : AxisCoords → LiteralFiber r), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ W \ {x | ASDGeometry.normalProjection x = 0} →
      (∫ x : AxisCoords, inner ℝ (d i x) (v x) ∂(axisVolume.restrict W)) =
        -(∫ x : AxisCoords, inner ℝ (z x) (fderiv ℝ v x (coordinateDirection i))
          ∂(axisVolume.restrict W))) :
    coordinateWeakJet r W 1 (fun word => match word with | [] => z | i :: _ => d i) := by
  intro word i hword v hv hc hs
  have hNil : word = [] := List.length_eq_zero_iff.mp (by omega)
  subst word
  have hAxis :=
    OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{0}
  exact ((hAxis.2 (LiteralFiber r) W hW).2 z (fun j => d j) (Lp.memLp z)
    (fun j => Lp.memLp (d j)) (fun j ψ hψ => hReg j ψ hψ.1 hψ.2.1 hψ.2.2)
    i v ⟨hv,hc,hs⟩).2.2



private theorem cone_off_axis_ae_bridge {W A : Set AxisCoords}
    (hW : MeasurableSet W) (hA : MeasurableSet A)
    (hCover : ∀ᵐ z ∂axisVolume.restrict W, z ∈ A)
    (ρ : AxisCoords → ℝ) (hρ : Measurable ρ) (hρpos : ∀ z ∈ W, 0 < ρ z) :
    let inc : A → AxisCoords := Subtype.val;
    let flat := axisVolume.restrict W;
    let mZ := ((axisVolume.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict
      (inc ⁻¹' W);
    Measure.QuasiMeasurePreserving inc mZ flat ∧
      ∀ p : AxisCoords → Prop, (∀ᵐ z : A ∂mZ, p z.val) ↔ (∀ᵐ z ∂flat, p z) := by
  intro inc flat mZ
  let ν := flat.comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hA
  have hν : MeasurePreserving inc ν flat := by
    refine ⟨hEmb.measurable,?_⟩
    change Measure.map (Subtype.val : A → AxisCoords) (flat.comap Subtype.val) = flat
    rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem hCover]
  have hDensity : mZ = ν.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    dsimp only [mZ,ν,flat]
    rw [restrict_withDensity (hW.preimage hEmb.measurable),← hEmb.comap_restrict]
  have hD : mZ ≪ ν := hDensity.symm ▸ withDensity_absolutelyContinuous _ _
  have hFlat : ν ≪ mZ := by
    rw [hDensity]
    apply withDensity_absolutelyContinuous' ((hρ.comp hEmb.measurable).ennreal_ofReal.aemeasurable)
    filter_upwards [hν.quasiMeasurePreserving.ae (ae_restrict_mem hW)] with z hz
    exact (ENNReal.ofReal_pos.mpr (hρpos z.val hz)).ne'
  refine ⟨hν.quasiMeasurePreserving.mono_left hD,?_⟩
  intro p
  have hMap : (∀ᵐ z : A ∂ν, p z.val) ↔ ∀ᵐ z ∂flat, p z := by
    rw [← hν.map_eq]
    exact hEmb.ae_map_iff.symm
  exact ⟨fun h => hMap.mp (hFlat.ae_le h), fun h => hD.ae_le (hMap.mpr h)⟩

private theorem smooth_multilinear_evaluation {p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin p → AxisCoords) :
    ContDiff ℝ ∞ (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin p => AxisCoords) F => T v) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin p => AxisCoords) F →ₗ[ℝ] F :=
    { toFun := fun T => T v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.mkContinuous (∏ i, ‖v i‖) (fun T => by
    change ‖T v‖ ≤ (∏ i, ‖v i‖) * ‖T‖
    exact (T.le_opNorm v).trans_eq (mul_comm _ _))).contDiff

private theorem same_weak_read_of_equal_zeroth (r : ℕ) {W : Set AxisCoords} (hW : IsOpen W)
    {m n : ℕ} (a b : List (Fin 4) → Lp (LiteralFiber r) 2 (axisVolume.restrict W))
    (ha : coordinateWeakJet r W m a) (hb : coordinateWeakJet r W n b) (hZero : a [] = b []) :
    ∀ word, word.length ≤ m → word.length ≤ n → a word = b word := by
  obtain ⟨R,_,hRead,_,hUniq⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r W W hW hW (fun _ hz => hz)
  have hR (x : Lp (LiteralFiber r) 2 (axisVolume.restrict W)) : R x = x :=
    Lp.ext (hRead x)
  intro word hm hn
  simpa only [hR] using hUniq m n a b
    (fun word i h v hv => ha word i h v hv.1 hv.2.1 hv.2.2)
    (fun word i h v hv => hb word i h v hv.1 hv.2.1 hv.2.2)
    ((hR (a [])).trans hZero) word hm hn

private theorem weak_coordinate_pair_toL2 {r : ℕ} {μ : Measure AxisCoords}
    (u : Lp (LiteralFiber r) 2 μ) (v : AxisCoords → LiteralFiber r) (hv : MemLp v 2 μ) :
    (∫ x : AxisCoords, inner ℝ (u x) (v x) ∂μ) = inner ℝ u (hv.toLp v) := by
  rw [L2.inner_def]
  exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun x hx => congrArg (inner ℝ (u x)) hx)

/-- Uniqueness of the first weak slots makes the actual bounded first reads linear. -/
private theorem bounded_first_reads_linear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℕ) {W : Set AxisCoords} (hW : IsOpen W)
    (R₀ : X →L[ℝ] Lp (LiteralFiber r) 2 (axisVolume.restrict W)) (K : ℝ)
    (given : ∀ x : X, ∃ q : List (Fin 4) → Lp (LiteralFiber r) 2 (axisVolume.restrict W),
      q [] = R₀ x ∧ coordinateWeakJet r W 1 q ∧ ∀ i : Fin 4, ‖q [i]‖ ≤ K * ‖x‖) :
    ∃ R₁ : Fin 4 → X →L[ℝ] Lp (LiteralFiber r) 2 (axisVolume.restrict W),
      (∀ x : X, coordinateWeakJet r W 1 (fun word =>
        match word with | [] => R₀ x | i :: _ => R₁ i x)) ∧
      ∀ (x : X) (i : Fin 4), ‖R₁ i x‖ ≤ K * ‖x‖ := by
  classical
  choose q hz hw hnorm using given
  have hAdd (x y : X) : coordinateWeakJet r W 1 (fun word => q x word + q y word) := by
    intro word j hword v hv hc hs
    have hV := hv.continuous.memLp_of_hasCompactSupport (p := 2) (μ := axisVolume.restrict W) hc
    let dv := fun z : AxisCoords => fderiv ℝ v z (coordinateDirection j)
    have hD : Continuous dv :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDV := hD.memLp_of_hasCompactSupport (p := 2) (μ := axisVolume.restrict W)
      (hc.fderiv_apply ℝ (coordinateDirection j))
    have hp (u : Lp (LiteralFiber r) 2 (axisVolume.restrict W)) :
        (∫ z : AxisCoords, inner ℝ (u z) (fderiv ℝ v z (coordinateDirection j))
          ∂(axisVolume.restrict W)) = inner ℝ u (hDV.toLp dv) := weak_coordinate_pair_toL2 _ dv hDV
    have hx := hw x word j hword v hv hc hs
    have hy := hw y word j hword v hv hc hs
    simp only [weak_coordinate_pair_toL2 _ v hV, hp, inner_add_left] at hx hy ⊢
    linarith
  have hSmul (c : ℝ) (x : X) : coordinateWeakJet r W 1 (fun word => c • q x word) := by
    intro word j hword v hv hc hs
    have hV := hv.continuous.memLp_of_hasCompactSupport (p := 2) (μ := axisVolume.restrict W) hc
    let dv := fun z : AxisCoords => fderiv ℝ v z (coordinateDirection j)
    have hD : Continuous dv :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDV := hD.memLp_of_hasCompactSupport (p := 2) (μ := axisVolume.restrict W)
      (hc.fderiv_apply ℝ (coordinateDirection j))
    have hp (u : Lp (LiteralFiber r) 2 (axisVolume.restrict W)) :
        (∫ z : AxisCoords, inner ℝ (u z) (fderiv ℝ v z (coordinateDirection j))
          ∂(axisVolume.restrict W)) = inner ℝ u (hDV.toLp dv) := weak_coordinate_pair_toL2 _ dv hDV
    have hx := hw x word j hword v hv hc hs
    simp only [weak_coordinate_pair_toL2 _ v hV, hp, real_inner_smul_left] at hx ⊢
    rw [hx, mul_neg]
  let R (i : Fin 4) : X →ₗ[ℝ] Lp (LiteralFiber r) 2 (axisVolume.restrict W) :=
    { toFun := fun x => q x [i]
      map_add' := fun x y =>
        same_weak_read_of_equal_zeroth r hW _ _ (hw (x+y)) (hAdd x y)
          (by simp only [hz, map_add]) [i] (by simp) (by simp)
      map_smul' := fun c x =>
        same_weak_read_of_equal_zeroth r hW _ _ (hw (c • x)) (hSmul c x)
          (by simp only [hz, map_smul]) [i] (by simp) (by simp) }
  let R₁ := fun i => (R i).mkContinuous K (fun x => hnorm x i)
  refine ⟨R₁,?_,fun x i => hnorm x i⟩
  intro x word j hword v hv hc hs
  have hNil : word = [] := List.length_eq_zero_iff.mp (by omega)
  subst word
  change (∫ z : AxisCoords, inner ℝ (q x [j] z) (v z) ∂(axisVolume.restrict W)) =
      -(∫ z : AxisCoords, inner ℝ (R₀ x z) (fderiv ℝ v z (coordinateDirection j))
        ∂(axisVolume.restrict W))
  rw [← hz x]
  exact hw x [] j hword v hv hc hs

end FirstJet

section LiteralDifference

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise linear action of the seven physical terms on the value and four first slots. -/
private def literal_difference_linear
    (H : F →L[ℝ] F →L[ℝ] F) (gInv : Fin 4 → Fin 4 → ℝ)
    (Bφ : Fin 4 → F →L[ℝ] F) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F) :
    (Option (Fin 4) → F) →ₗ[ℝ] F :=
  let z : (Option (Fin 4) → F) →ₗ[ℝ] F := LinearMap.proj none
  let d (i : Fin 4) : (Option (Fin 4) → F) →ₗ[ℝ] F := LinearMap.proj (some i)
  let b (x : F) : F →ₗ[ℝ] F := (H x).toLinearMap
  Neg.neg (∑ i : Fin 4, ∑ j : Fin 4, gInv i j •
    ((b (a i)).comp (d j) + (b (a j)).comp (d i) + (b (da i j)).comp z +
      (Bφ i).toLinearMap.comp ((b (a j)).comp z) +
      (b (a i)).comp ((Bφ j).toLinearMap.comp z) +
      (b (a i)).comp ((b (a j)).comp z) -
      ∑ k : Fin 4, Γ i j k • (b (a k)).comp z))

private theorem literal_difference_linear_apply
    (H : F →L[ℝ] F →L[ℝ] F) (gInv : Fin 4 → Fin 4 → ℝ)
    (Bφ : Fin 4 → F →L[ℝ] F) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F) (u : Option (Fin 4) → F) :
    literal_difference_linear H gInv Bφ Γ a da u =
      -(∑ i : Fin 4, ∑ j : Fin 4, gInv i j •
        (H (a i) (u (some j)) + H (a j) (u (some i)) + H (da i j) (u none) +
          Bφ i (H (a j) (u none)) + H (a i) (Bφ j (u none)) +
          H (a i) (H (a j) (u none)) - ∑ k : Fin 4, Γ i j k • H (a k) (u none))) := by
  simp only [literal_difference_linear, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, ContinuousLinearMap.coe_coe]


/-- Both measured product applications use the same zeroth-word specialization. -/
private theorem literal_difference_on_the_empty_word {V : Type*}
    (H : F →L[ℝ] F →L[ℝ] F)
    (gInv : Fin 4 → Fin 4 → V → ℝ)
    (Bφ : Fin 4 → V → F →L[ℝ] F) (Γ : Fin 4 → Fin 4 → Fin 4 → V → ℝ)
    (a : Fin 4 → List (Fin 4) → V → F) (u : List (Fin 4) → V → F)
    (iter : List (Fin 4) → (V → F →L[ℝ] F) → (V → F →L[ℝ] F))
    (iter_empty : ∀ M, iter [] M = M) :
    let splits := fun (word : List (Fin 4)) =>
      word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
        (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
    let bracket := fun (f h : List (Fin 4) → V → F) (word : List (Fin 4)) (x : V) =>
      ((splits word).map (fun p => H (f p.1 x) (h p.2 x))).sum;
    let Mmul := fun (M : V → F →L[ℝ] F) (f : List (Fin 4) → V → F) (word : List (Fin 4)) (x : V) =>
      ((splits word).map (fun p => iter p.1 M x (f p.2 x))).sum;
    let shift := fun (i : Fin 4) (f : List (Fin 4) → V → F) (word : List (Fin 4)) => f (word ++ [i]);
    let smulM := fun (c : V → ℝ) (x : V) => c x • ContinuousLinearMap.id ℝ F;
    let terms := fun (i j : Fin 4) (word : List (Fin 4)) (x : V) =>
      bracket (a i) (shift j u) word x + bracket (a j) (shift i u) word x +
      bracket (shift i (a j)) u word x +
      Mmul (Bφ i) (bracket (a j) u) word x +
      bracket (a i) (Mmul (Bφ j) u) word x +
      bracket (a i) (bracket (a j) u) word x -
      ∑ k : Fin 4, Mmul (smulM (Γ i j k)) (bracket (a k) u) word x;
    let val := fun (word : List (Fin 4)) (x : V) =>
      -(∑ i : Fin 4, ∑ j : Fin 4, Mmul (smulM (gInv i j)) (terms i j) word x);
    ∀ z : V, val [] z =
      literal_difference_linear H (fun i j => gInv i j z) (fun i => Bφ i z)
        (fun i j k => Γ i j k z) (fun i => a i [] z) (fun i j => a j [i] z)
        (fun j => j.elim (u [] z) (fun i => u [i] z)) := by
  intro splits bracket Mmul shift smulM terms val z
  simp only [val, terms, bracket, Mmul, smulM, splits, shift, List.foldr_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append, add_zero,
    iter_empty, smul_apply, ContinuousLinearMap.id_apply, literal_difference_linear_apply,
    Option.elim]

end LiteralDifference

section BoundedDifference

variable {X F A B C I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {ν : Measure B} {ξ : Measure C}

/-- The bounded zeroth action is determined by its fixed-coefficient pointwise formula. -/
private theorem bounded_literal_zero_action [Countable I]
    (q : B → A) (hq : Measure.QuasiMeasurePreserving q ν μ)
    (R : I → X →L[ℝ] Lp F 2 μ) (T : B → (I → F) →ₗ[ℝ] F) (D : ℝ)
    (h : ∀ x : X, ∃ v : Lp F 2 ν,
      ((v : B → F) =ᵐ[ν] fun z => T z (fun i => R i x (q z))) ∧ ‖v‖ ≤ D * ‖x‖) :
    ∃ P : X →L[ℝ] Lp F 2 ν, ∀ x : X,
      (((P x : Lp F 2 ν) : B → F) =ᵐ[ν] fun z => T z (fun i => R i x (q z))) ∧
      ‖P x‖ ≤ D * ‖x‖ := by
  classical
  choose out hOut hBound using h
  let map : X →ₗ[ℝ] Lp F 2 ν :=
    { toFun := out
      map_add' := by
        intro x y
        have hEach (i : I) : (fun z => R i (x + y) (q z)) =ᵐ[ν]
            fun z => R i x (q z) + R i y (q z) := by
          rw [(R i).map_add]
          exact hq.ae (Lp.coeFn_add (R i x) (R i y))
        apply Lp.ext
        filter_upwards [hOut (x + y), hOut x, hOut y, Lp.coeFn_add (out x) (out y),
          ae_all_iff.mpr hEach] with z hSum hx hy hAdd hR
        change out (x + y) z = (out x + out y) z
        rw [hSum, hAdd]
        change T z (fun i => R i (x + y) (q z)) = out x z + out y z
        rw [hx, hy, ← (T z).map_add]
        exact congrArg (T z) (funext hR)
      map_smul' := by
        intro c x
        have hEach (i : I) : (fun z => R i (c • x) (q z)) =ᵐ[ν]
            fun z => c • R i x (q z) := by
          rw [(R i).map_smul]
          exact hq.ae (Lp.coeFn_smul c (R i x))
        apply Lp.ext
        filter_upwards [hOut (c • x), hOut x, Lp.coeFn_smul c (out x),
          ae_all_iff.mpr hEach] with z hScale hx hSmul hR
        change out (c • x) z = (c • out x) z
        rw [hScale, hSmul]
        change T z (fun i => R i (c • x) (q z)) = c • out x z
        rw [hx, ← (T z).map_smul]
        exact congrArg (T z) (funext hR) }
  exact ⟨map.mkContinuous D hBound, fun x => ⟨hOut x, hBound x⟩⟩

/-- Equality on the genuine native core passes to both of its measured local reads. -/
private theorem dense_core_ae_identity {J E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (inc : J → X) (hd : DenseRange inc)
    {p : C → A} {q : C → B}
    (hp : Measure.QuasiMeasurePreserving p ξ μ)
    (hq : Measure.QuasiMeasurePreserving q ξ ν)
    (lift : E' →L[ℝ] F) (L : X →L[ℝ] Lp E' 2 μ) (R : X →L[ℝ] Lp F 2 ν)
    (hCore : ∀ v : J, (fun z => lift (L (inc v) (p z))) =ᵐ[ξ]
      fun z => R (inc v) (q z)) (x : X) :
    (fun z => lift (L x (p z))) =ᵐ[ξ] fun z => R x (q z) := by
  classical
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose v hv using hseq
  have hseqEq : (fun n : ℕ => inc (v n)) = seq := funext hv
  have hlim' : Tendsto (fun n : ℕ => inc (v n)) atTop (𝓝 x) := hseqEq.symm ▸ hlim
  have hL := (L.continuous.tendsto x).comp hlim'
  have hR := (R.continuous.tendsto x).comp hlim'
  obtain ⟨r, hr, hrAE⟩ := (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
  obtain ⟨s, hs, hsAE⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hL.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hp.ae hsAE, hq.ae hrAE, ae_all_iff.mpr fun n => hCore (v n)]
    with z hzL hzR hz
  have hLeft : Tendsto (fun i : ℕ => lift (L (inc (v (r (s i)))) (p z)))
      atTop (𝓝 (lift (L x (p z)))) :=
    (lift.continuous.tendsto _).comp hzL
  have hRight : Tendsto (fun i : ℕ => R (inc (v (r (s i)))) (q z))
      atTop (𝓝 (R x (q z))) := hzR.comp hs.tendsto_atTop
  exact tendsto_nhds_unique hLeft (hRight.congr fun i => (hz (r (s i))).symm)

end BoundedDifference

run_cmd recordBoundary "BOUNDED_DIFFERENCE_EXTENSION_READY"



set_option maxHeartbeats 22000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option linter.unusedTactic false in
theorem the_same_actual_axis_end_hessian_difference_has_its_ordered_weak_jets_at_the_original_center :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → 4 ≤ S.order →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let V := Model 4;
      let rank := Module.finrank ℝ ad;
      let F := EuclideanSpace ℝ (Fin rank);
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let lith := (stdOrthonormalBasis ℝ ad).repr;
      let Weak := fun (W : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict W)) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
            (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict W)) =
              -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict W));
      ∀ (e : Bool) (s : Completion.Surface disk),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let inc : Off → V := Subtype.val;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Mat := Matrix (Fin 4) (Fin 4) ℝ;
        let I := ContinuousLinearMap.id ℝ ad;
        ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V),
          ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
          (∀ z : Off, ∀ v w : V,
            gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
            g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
              (ASDAdjoint.coverTangent ν C.chart z w)) ∧
          let gram := fun x : V => (fun i j : Fin 4 =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) : Mat);
          let Γ := fun (i j k : Fin 4) (x : V) =>
            (originalCoverChristoffelLinear gc x (d i) (d j)).ofLp k;
          (ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x))) ∧
          ∀ (x₀ : V) (R r₁ r₂ : ℝ),
            0 < r₂ → r₂ < r₁ → r₁ < R → Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ openBox →
            let W := Metric.ball x₀ R;
            let Wsmall := Metric.ball x₀ r₂;
            (∀ z : Off, z.val ∈ W → pc z ∈ region e) →
            ∀ w : V → ℝ, ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
              (∀ z : Off, w z.val = S.weight (pc z)) →
              let flat := vol.restrict W;
              let flatsmall := vol.restrict Wsmall;
              let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
              let k := S.order;
              let δw := fun (i : Fin 4) (h : V → ℝ) (z : V) => fderiv ℝ h z (d i);
              let deriv := fun (word : List (Fin 4)) => word.foldr δw w;
              let splits := fun (word : List (Fin 4)) =>
                word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
                  (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
              let Bφ := fun (i : Fin 4) (x : V) =>
                B x (d i) + ((w x)⁻¹ * fderiv ℝ w x (d i)) • I;
              let ginv := fun (i j : Fin 4) (x : V) => (@Inv.inv Mat Matrix.inv (gram x)) i j;
              let BF := fun (i : Fin 4) (x : V) =>
                lith.toContinuousLinearMap.comp ((Bφ i x).comp lith.symm.toContinuousLinearMap);
              let End := F →L[ℝ] F;
              let Fields := List (Fin 4) → V → F;
              let dEnd := fun (i : Fin 4) (f : V → End) (x : V) => fderiv ℝ f x (d i);
              let iter := fun (word : List (Fin 4)) (f : V → End) => word.foldr dEnd f;
              let Mmul := fun (M : V → End) (f : Fields) (word : List (Fin 4)) (x : V) =>
                ((splits word).map (fun p => iter p.1 M x (f p.2 x))).sum;
              let shift := fun (i : Fin 4) (f : Fields) (word : List (Fin 4)) => f (word ++ [i]);
              let smulM := fun (c : V → ℝ) (x : V) => c x • ContinuousLinearMap.id ℝ F;
              let mass := fun (O : Set V) (n : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
                ∑ j : Fin (n + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖;
              (∀ i j, ContDiffOn ℝ ∞ (ginv i j) U) ∧
              (∀ i j m, ContDiffOn ℝ ∞ (Γ i j m) U) ∧
              (∀ i, ContDiffOn ℝ ∞ (BF i) U) ∧
              ∃ H : F →L[ℝ] F →L[ℝ] F,
                (∀ a b : ad, H (lith a) (lith b) = lith (originalModelCommutatorBilinear a b)) ∧
                let bracket := fun (f h : Fields) (word : List (Fin 4)) (x : V) =>
                  ((splits word).map (fun p => H (f p.1 x) (h p.2 x))).sum;
                let Z := CovariantSobolev.JetValue (n := 4)
                  (r := ASDDomains.coefficientDimension) 0 0;
                let Z1 := CovariantSobolev.JetValue (n := 4)
                  (r := ASDDomains.coefficientDimension) 0 1;
                let T0 := ASDAdjoint.CovariantTensor E 0;
                let T1 := ASDAdjoint.CovariantTensor E 1;
                let JR := fun p n => ASDDomains.JetSpace μ p n;
                let Native := fun p n => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n;
                let Sob := fun p n => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p n;
                let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
                let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
                let coeff := fun T : T0 => fun q : P =>
                  (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
                    ad g q ASDDomains.coefficientBasis (T q) : Z);
                let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
                let mSmall := mZ.restrict (inc ⁻¹' Wsmall);
                ∀ (m : ℕ), m + 1 ≤ k →
                  ∃ D > (0 : ℝ),
                    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
                      f.source = region e →
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
                      (∀ q ∈ f.source, ∀ v v' : TangentSpace (𝓡 4) q,
                        g.tensor q v v' = g.tensor (f q)
                          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
                      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                        f (ASDGeometry.endPoint G e z hz) =
                          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                      let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
                      let factor := Real.exp (κ * a);
                      ∀ (A : T1) (aH : Sob 1 k)
                        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref A))
                        (model : ASDAdjoint.ModelIdentification),
                        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k S.weight aH A →
                        CovariantSobolev.SmoothTensor ad A →
                        ∀ (X : Submodule ℝ (JR 0 2)) (Y : Submodule ℝ (JR 0 0)),
                          (X : Set (JR 0 2)) = Native 0 2 → (Y : Set (JR 0 0)) = Native 0 0 →
                        ∀ (L₀ Nref : X →L[ℝ] Y) (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys)
                          (R₀ : Off → Z →L[ℝ] ad) (R₁ : Off → Fin 4 → Z1 →L[ℝ] ad),
                          let AX : Set V := {z | ASDGeometry.normalProjection z = 0};
                          (∀ z : Off, z.val ∈ W → Isometry (R₀ z)) →
                          (∀ b : Lp Z 2 μ, (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => R₀ z (b (f (pc z)))) →
                          (∃ Cread > (0 : ℝ), ∀ x : X,
                            let uG := G₀ (x.val.ofLp 0);
                            MemLp (fun z : V => uG z) 2 flat ∧
                            ∃ du : Fin 4 → Lp ad 2 flat,
                              (∀ i, (fun z : Off => du i z.val) =ᵐ[mZ] fun z =>
                                R₁ z i (x.val.ofLp 1 (f (pc z))) - B z.val (d i) (uG z.val)) ∧
                              (∀ i (v : V → ad), ContDiff ℝ ∞ v → HasCompactSupport v →
                                tsupport v ⊆ W \ AX →
                                (∫ z : V, inner ℝ (du i z) (v z) ∂flat) =
                                  -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (d i)) ∂flat)) ∧
                              ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ Cread * ‖x‖ ^ 2) →
                          (∀ (T : T0) (b : Lp Z 2 μ), (fun q => b q) =ᵐ[μ] coeff T →
                            (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => C.fiberIsometry z
                              (originalActualAdjointTensorPullback E J e f T (pc z) 0)) →
                          (∀ (u : Core2) (x : X), x.val = jet2 u →
                            let U := fun q : P => S.weight q • u.val.val q;
                            let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A) DA U;
                            let ref := scalarNativeDeltaCore E J g Aref Dref U;
                            (fun q : P => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                              coeff (fun q => (S.weight q)⁻¹ • (actual q - ref q))) →
                          ∀ (ajet : Fin 4 → List (Fin 4) → Lp F 2 flat),
                            (∀ i, Weak W k (ajet i)) →
                            (∀ i, (fun z : Off => ajet i [] z.val) =ᵐ[mZ] fun z =>
                              ((S.weight (f (pc z)))⁻¹) • lith (C.fiberIsometry z
                                (originalActualAdjointTensorPullback E J e f A (pc z)
                                  (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i))))) →
                            ∃ actual : Fin 4 → List (Fin 4) → Lp F 2 flat,
                              (∀ i, Weak W k (actual i)) ∧
                              (∀ i, (fun z : Off => actual i [] z.val) =ᵐ[mZ] fun z =>
                                lith (C.fiberIsometry z (originalActualAdjointTensorPullback E J e f A (pc z)
                                  (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i))))) ∧
                              ∀ (x : X) (u : List (Fin 4) → Lp F 2 flat),
                                Weak W (m+1) u →
                                ((fun z : Off => u [] z.val) =ᵐ[mZ] fun z => lith (G₀ (x.val.ofLp 0) z.val)) →
                            let af := fun (i : Fin 4) (word : List (Fin 4)) (x : V) => actual i word x;
                            let uf := fun (word : List (Fin 4)) (x : V) => u word x;
                            let terms := fun (i j : Fin 4) (word : List (Fin 4)) (x : V) =>
                              bracket (af i) (shift j uf) word x + bracket (af j) (shift i uf) word x +
                              bracket (shift i (af j)) uf word x +
                              Mmul (BF i) (bracket (af j) uf) word x +
                              bracket (af i) (Mmul (BF j) uf) word x +
                              bracket (af i) (bracket (af j) uf) word x -
                              ∑ k : Fin 4, Mmul (smulM (Γ i j k)) (bracket (af k) uf) word x;
                            let val := fun (word : List (Fin 4)) (x : V) =>
                              -(∑ i : Fin 4, ∑ j : Fin 4, Mmul (smulM (ginv i j)) (terms i j) word x);
                            ∃ out : List (Fin 4) → Lp F 2 flatsmall,
                              Weak Wsmall m out ∧
                              (∀ word, word.length ≤ m → (fun x : V => out word x) =ᵐ[flatsmall] val word) ∧
                              ((fun z : Off => out [] z.val) =ᵐ[mSmall]
                                fun z => lith (G₀ (((L₀ - Nref) x).val.ofLp 0) z.val)) ∧
                              ∀ (j : ℕ) (i : Fin j → Fin 4), j ≤ m →
                                let massA := ∑ j : Fin 4, mass W k (actual j);
                                ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) * mass W (m + 1) u
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad endMap hGeom hWeight hk reducible hRegular region readTime hRegion hTime
    V rank F d vol lith Weak e s C U Off inc pc ρ openBox Mat I
  obtain ⟨B,gc,hB,hMetric,hCoeff⟩ :=
    OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients.the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients
      S hGeom hWeight s
  refine ⟨B,gc,hB,hMetric,?_⟩
  intro gram Γ
  refine ⟨hCoeff.1,?_⟩
  intro x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hBox W Wsmall hSupport
    w hw hwPos hwRead flat flatsmall mZ k δw deriv splits Bφ ginv BF End Fields
    dEnd iter Mmul shift smulM mass
  obtain ⟨hg,hΓ,hBF,H,hH,hLiteral⟩ := hCoeff.2 w hw hwPos hwRead
  refine ⟨hg,hΓ,hBF,H,hH,?_⟩
  intro bracket Z Z1 T0 T1 JR Native Sob Core2 jet2 coeff phys mSmall m hm
  have hU : IsOpen U := C.uniformizing_open
  have hR : 0 < R := hr₂.trans (hr₂₁.trans hr₁R)
  obtain ⟨_,_,hWeightArrays⟩ :=
    OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays.the_same_translated_connection_has_its_literal_weighted_four_weak_coefficient_arrays
      S hGeom reducible hRegular region readTime hRegion hTime e s x₀ R hU hR hClosed
      hSupport w hw hwRead
  obtain ⟨D,hD,hProduct⟩ :=
    recentered_hessian_product rank U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hClosed hBox
      ginv BF Γ hg hBF hΓ H k m hk hm
  refine ⟨D,hD,?_⟩
  intro a ha f hSource hSmoothF hSmoothInv hIso hForward κ factor
    A aH DA model hAReal hASmooth X Y hX hY L₀ Nref G₀ R₀ R₁ AX
    hR₀ hG₀ hNativeRead hG₀Core hCore ajet hAjetWeak hAjetRead
  obtain ⟨actual,hActualWeak,hActualZero,_,_⟩ :=
    hWeightArrays a ha f hForward A ajet hAjetWeak hAjetRead
  refine ⟨actual,hActualWeak,hActualZero,?_⟩
  have hW : IsOpen W := Metric.isOpen_ball
  have hSmall : IsOpen Wsmall := Metric.isOpen_ball
  have hWU : W ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hSW : Wsmall ⊆ W := Metric.ball_subset_ball (hr₂₁.le.trans hr₁R.le)
  have hOff : IsOpen Off := C.offAxis_open
  have hOffEq : Off = U \ AX := original_off_axis_source_eq ν C.chart
  have hWreg : IsOpen (W \ AX) := by
    have h : W \ AX = W ∩ Off := by
      rw [hOffEq]
      ext z
      constructor
      · exact fun hz => ⟨hz.1,hWU hz.1,hz.2⟩
      · exact fun hz => ⟨hz.1,hz.2.2⟩
    rw [h]
    exact hW.inter hOff
  have hConull : ∀ᵐ z ∂flat, z ∈ Off := by
    filter_upwards [ae_restrict_mem hW.measurableSet, ae_restrict_of_ae
      (μ := vol) (s := W) original_normal_axis_ae_nonzero] with z hz hOffAxis
    rw [hOffEq]
    exact ⟨hWU hz,hOffAxis⟩
  have hConullSmall : ∀ᵐ z ∂flatsmall, z ∈ Off :=
    ae_mono (Measure.restrict_mono hSW le_rfl) hConull
  have hρCont := original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)
  obtain ⟨c,hc,hρLow⟩ := original_cone_volume_density_compact_lower_bound
    C.positive_order (S.metricData.surfaceMetrics s) (Metric.closedBall x₀ R) (isCompact_closedBall _ _)
  have hρPos : ∀ z ∈ W, 0 < ρ z :=
    fun z hz => hc.trans_le (hρLow z (Metric.ball_subset_closedBall hz))
  obtain ⟨hIncQ,hReadEq⟩ := cone_off_axis_ae_bridge hW.measurableSet hOff.measurableSet
    hConull ρ hρCont.measurable hρPos
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hSmallMeasure : mSmall = ((vol.comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' Wsmall) := by
    change (Measure.restrict _ (inc ⁻¹' W)).restrict (inc ⁻¹' Wsmall) = _
    exact Measure.restrict_restrict_of_subset (preimage_mono hSW)
  have hIncSmallQ : Measure.QuasiMeasurePreserving inc mSmall flatsmall := by
    rw [hSmallMeasure]
    exact (cone_off_axis_ae_bridge hSmall.measurableSet hOff.measurableSet hConullSmall
      ρ hρCont.measurable (fun z hz => hρPos z (hSW hz))).1
  have hIncPhysQ : Measure.QuasiMeasurePreserving inc mSmall phys := by
    have hDom : mSmall ≪ mZ := Measure.restrict_le_self.absolutelyContinuous
    have hPhysAC : flat ≪ phys := by
      apply withDensity_absolutelyContinuous' hρCont.measurable.ennreal_ofReal.aemeasurable
      filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
      exact (ENNReal.ofReal_pos.mpr (hρPos z hz)).ne'
    exact (hIncQ.mono_left hDom).mono_right hPhysAC
  have hWae : ∀ᵐ z : Off ∂mZ, z.val ∈ W := ae_restrict_mem (hW.measurableSet.preimage hInc.measurable)
  have hSae : ∀ᵐ z : Off ∂mSmall, z.val ∈ Wsmall := ae_restrict_mem (hSmall.measurableSet.preimage hInc.measurable)
  have hLiftAE {Q : V → Prop} (h : ∀ᵐ z : Off ∂mZ, Q z.val) : ∀ᵐ z ∂flat, Q z :=
    (hReadEq Q).mp h
  have hRegQ : Measure.QuasiMeasurePreserving inc mZ (vol.restrict (W \ AX)) := by
    have hRegW : W \ AX ⊆ W := sdiff_subset
    have hEq : vol.restrict (W \ AX) = flat := by
      have hh : ∀ᵐ z ∂flat, z ∈ W \ AX := by
        filter_upwards [ae_restrict_mem hW.measurableSet,hConull] with z hz ho
        rw [hOffEq] at ho
        exact ⟨hz,ho.2⟩
      rw [← Measure.restrict_restrict_of_subset hRegW,Measure.restrict_eq_self_of_ae_mem hh]
    rwa [hEq]
  have hRegionOpen : IsOpen (region e) := hSource ▸ f.open_source
  obtain ⟨hFactor,_,hEnd,_⟩ :=
    OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection.the_same_original_end_shift_rescales_the_actual_pulled_back_normalized_connection
      S hGeom reducible hRegular region readTime hRegion hTime e a ha f hForward
  have hMaps : MapsTo f (region e) (region e) := fun q hq => (hEnd q hq).1
  have hRatio : ∀ q ∈ region e, S.weight (f q) = factor * S.weight q :=
    fun q hq => (hEnd q hq).2.2.1
  run_tac liftM (recordBoundary "NATIVE_OPERATOR_ACTUAL_MEASURES_AND_END_WEIGHT")
  let Ox : X →L[ℝ] Lp Z 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).comp X.subtypeL
  let Oy : Y →L[ℝ] Lp Z 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).comp Y.subtypeL
  have hLe : flat ≤ (ENNReal.ofReal c)⁻¹ • phys :=
    compact_density_comparison hW.measurableSet ρ hρCont.measurable c hc
      (fun z hz => hρLow z (Metric.ball_subset_closedBall hz))
  have hCfinite : (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  let restrict : Lp ad 2 phys →L[ℝ] Lp ad 2 flat :=
    Lp.LpToLpOfMeasureLeSMul hCfinite hLe
  have hRestrict (v : Lp ad 2 phys) : (fun z : V => restrict v z) =ᵐ[flat] fun z => v z :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hCfinite hLe v
  let basisRead : Lp ad 2 flat →L[ℝ] Lp F 2 flat :=
    lith.toContinuousLinearMap.compLpL (2 : ℝ≥0∞) flat
  have hBasis (v : Lp ad 2 flat) : (fun z : V => basisRead v z) =ᵐ[flat] fun z => lith (v z) :=
    ContinuousLinearMap.coeFn_compLpL lith.toContinuousLinearMap v
  have hBasisNorm (f : Lp ad 2 flat) : ‖basisRead f‖ = ‖f‖ := by
    simp only [Lp.norm_def]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (basisRead f)) (Lp.aestronglyMeasurable f)
      ((hBasis f).mono fun z h =>
      (congrArg norm h).trans (lith.norm_map _))
  let zeroth := basisRead.comp (restrict.comp (G₀.comp Ox))
  have hZeroth (x : X) :
      (fun z : V => zeroth x z) =ᵐ[flat] fun z => lith (G₀ (Ox x) z) := by
    exact (hBasis (restrict (G₀ (Ox x)))).trans ((hRestrict (G₀ (Ox x))).mono
      fun z hz => congrArg lith hz)
  obtain ⟨Cread,hCread,hEvery⟩ := hNativeRead
  have hFull (x : X) : ∃ jet : List (Fin 4) → Lp F 2 flat,
      jet [] = zeroth x ∧ Weak W 1 jet ∧
      ∀ i : Fin 4, ‖jet [i]‖ ≤ (Real.sqrt Cread) * ‖x‖ := by
    as_aux_lemma =>
      obtain ⟨_,du,_,hReg,hEnergy⟩ := hEvery x
      let jet : List (Fin 4) → Lp F 2 flat :=
        fun word => match word with | [] => zeroth x | i :: _ => basisRead (du i)
      refine ⟨jet,rfl,first_reads_cross_axis rank hW _ _ ?_,?_⟩
      · intro i v hv hvK hvs
        let test := lith.symm ∘ v
        have ht : ContDiff ℝ ∞ test := lith.symm.toContinuousLinearMap.contDiff.comp hv
        have htK : HasCompactSupport test := hvK.comp_left lith.symm.map_zero
        have hts : tsupport test ⊆ W \ AX := (tsupport_comp_subset lith.symm.map_zero _).trans hvs
        have hInfo := hReg i test ht htK hts
        have hInner (a : ad) (b : F) : inner ℝ (lith a) b = inner ℝ a (lith.symm b) := by
          calc
            _ = inner ℝ (lith a) (lith (lith.symm b)) :=
              congrArg (inner ℝ (lith a)) (lith.apply_symm_apply b).symm
            _ = _ := lith.inner_map_map _ _
        have hTestD (z : V) : fderiv ℝ test z (d i) = lith.symm (fderiv ℝ v z (d i)) := by
          exact DFunLike.congr_fun
            (lith.symm.toContinuousLinearMap.hasFDerivAt.comp z
              (hv.differentiable (by simp) z).hasFDerivAt).fderiv _
        calc
          _ = ∫ z : V, inner ℝ (du i z) (test z) ∂flat := by
            apply integral_congr_ae
            filter_upwards [hBasis (du i)] with z hz
            rw [hz,hInner]
            rfl
          _ = -(∫ z : V, inner ℝ (G₀ (Ox x) z) (fderiv ℝ test z (d i)) ∂flat) := hInfo
          _ = _ := by
            congr 1
            apply integral_congr_ae
            filter_upwards [hZeroth x] with z hz
            rw [hz,hInner,hTestD]
      · intro i
        have hPart : ‖du i‖^2 ≤ ∑ j : Fin 4, ‖du j‖^2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖du j‖) (Finset.mem_univ i)
        have hu : ‖du i‖ ≤ Real.sqrt Cread * ‖x‖ := by
          have hNonneg : 0 ≤ Real.sqrt Cread * ‖x‖ :=
            mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
          refine (sq_le_sq₀ (norm_nonneg (du i)) hNonneg).mp ?_
          rw [mul_pow,Real.sq_sqrt hCread.le]
          exact (hPart.trans (le_add_of_nonneg_left (sq_nonneg ‖G₀ (Ox x)‖))).trans hEnergy
        change ‖basisRead (du i)‖ ≤ _
        rw [hBasisNorm]
        exact hu
  obtain ⟨first,hFirstWeak,hFirstBound⟩ :=
    bounded_first_reads_linear rank hW zeroth (Real.sqrt Cread) hFull
  let jet (x : X) : List (Fin 4) → Lp F 2 flat :=
    fun word => match word with | [] => zeroth x | i :: _ => first i x
  let reads : Option (Fin 4) → X →L[ℝ] Lp F 2 flat := fun i => i.elim zeroth first
  have hJetZero (x : X) :
      (fun z : Off => jet x [] z.val) =ᵐ[mZ] fun z => lith (G₀ (Ox x) z.val) :=
    hIncQ.ae (hZeroth x)
  let incCore (v : Core2) : X :=
    ⟨jet2 v, by
      change jet2 v ∈ (X : Set (JR 0 2))
      rw [hX]
      exact subset_closure (mem_range_self v)⟩
  have hDense : DenseRange incCore := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : x.val ∈ closure (Set.range jet2) := by
      change x.val ∈ Native 0 2
      rw [← hX]
      exact x.property
    obtain ⟨z,⟨v,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨incCore v,mem_range_self _,hz⟩
  run_tac liftM (recordBoundary "BOUNDED_FIRST_READ_ON_THE_ORIGINAL_DENSE_NATIVE_CORE")
  let Tensor := ASDAdjoint.CovariantTensor E
  let Pull (p : ℕ) (T : Tensor p) : Tensor p := originalActualAdjointTensorPullback E J e f T
  let coverEval (p : ℕ) (T : Tensor p) (v : Fin p → V) (z : V) : F :=
    lith (originalActualOffAxisCoverTensor E J C p T z v)
  have hCoverEval (p : ℕ) (T : Tensor p) (v : Fin p → V) (z : Off) :
      coverEval p T v z.val =
        lith (C.fiberIsometry z (T (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) := by
    exact congrArg lith (original_actual_off_axis_cover_tensor_full_value E J C p T z v)
  have hPc : Continuous pc := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : z.val ∈ U \ AX := (Set.ext_iff.mp hOffEq z.val).mp z.property
    exact (ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart z.property.1 hz.2).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hCoverGerm (p : ℕ) (M N : Tensor p) (v : Fin p → V) (z : Off)
      (hNear : ∀ᶠ q in 𝓝 (pc z), M q = N q) :
      coverEval p M v =ᶠ[𝓝 z.val] coverEval p N v := by
    rw [← hOff.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    change ∀ᶠ y : Off in 𝓝 z, coverEval p M v y.val = coverEval p N v y.val
    filter_upwards [hPc.continuousAt.eventually hNear] with y hy
    rw [hCoverEval,hCoverEval,hy]
  have hLiftSmooth (p : ℕ) (M : Tensor p) (hM : CovariantSobolev.SmoothTensor ad M)
      (v : Fin p → V) (z : Off) : ContDiffAt ℝ ∞ (coverEval p M v) z.val := by
    have h := (original_actual_off_axis_cover_tensor_is_smooth E J (ne_of_gt C.positive_order)
      C p M hM).contDiffAt (hOff.mem_nhds z.property)
    exact ContDiff.comp_contDiffAt z.val lith.toContinuousLinearMap.contDiff
      (ContDiff.comp_contDiffAt z.val (smooth_multilinear_evaluation v) h)
  have hPullSmooth (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T)
      (v : Fin p → V) : ContDiffOn ℝ ∞ (coverEval p (Pull p T) v) (W \ AX) := by
    intro y hy
    have hOffy : y ∈ Off := (Set.ext_iff.mp hOffEq y).mpr ⟨hWU hy.1,hy.2⟩
    let z : Off := ⟨y,hOffy⟩
    obtain ⟨T₀,_,_,_,hT₀,_,hNear⟩ :=
      localized_smooth_time_pullback S e (region e) hRegionOpen (hRegion e) f
        hSource hMaps hSmoothF hSmoothInv p T hT (pc z) (hSupport z hy.1)
    exact ((hLiftSmooth p T₀ hT₀ v z).congr_of_eventuallyEq
      (hCoverGerm p T₀ (Pull p T) v z hNear).symm).contDiffWithinAt
  let aSmooth (i : Fin 4) := coverEval 1 (Pull 1 A) (fun _ => d i)
  have hAZero (i : Fin 4) : (fun z : V => actual i [] z) =ᵐ[vol.restrict (W \ AX)] aSmooth i := by
    apply ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
    apply hLiftAE
    filter_upwards [hActualZero i] with z hz
    exact hz.trans (hCoverEval 1 (Pull 1 A) (fun _ => d i) z).symm
  have hAFirstOff : ∀ i j : Fin 4, (fun z : Off => actual j [i] z.val) =ᵐ[mZ]
      fun z => fderiv ℝ (aSmooth j) z.val (d i) := by
    intro i j
    exact hRegQ.ae (same_first_slots_of_smooth_read rank k W (W \ AX) hW hWreg sdiff_subset
      (actual j) (hActualWeak j) (by omega) (aSmooth j)
      (hPullSmooth 1 A hASmooth (fun _ => d j)) (hAZero j) i)
  have hZeroCoeff (T : T0) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q =
        coeff T q := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ad g Dref.val T 0 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [one_mul]
    apply congrArg (fun x : ASDAdjoint.Fiber E q =>
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q x i.2)
    change T q _ = T q _
    exact congrArg (T q) (Subsingleton.elim _ _)
  let literal (z : V) : (Option (Fin 4) → F) →ₗ[ℝ] F :=
    literal_difference_linear H (fun i j => ginv i j z) (fun i => BF i z)
      (fun i j l => Γ i j l z) (fun i => actual i [] z) (fun i j => actual j [i] z)
  have hCoreValue (v : Core2) :
      (fun z : Off => lith (G₀ (Oy ((L₀ - Nref) (incCore v))) z.val)) =ᵐ[mSmall]
        fun z => literal z.val (fun i => reads i (incCore v) z.val) := by
    let T : T0 := v.val.val
    let tSmooth := coverEval 0 (Pull 0 T) 0
    have hTS : CovariantSobolev.SmoothTensor ad T := v.val.property.1
    have hVT : (fun q : P => Ox (incCore v) q) =ᵐ[μ] coeff T := by
      refine (v.val.property.2 (0 : Fin 3)).coeFn_toLp.trans ?_
      exact Eventually.of_forall (hZeroCoeff T)
    have hTZero (z : Off) :
        tSmooth z.val = lith (C.fiberIsometry z (Pull 0 T (pc z) 0)) := by
      exact (hCoverEval 0 (Pull 0 T) 0 z).trans (congrArg
        (fun e' => lith (C.fiberIsometry z (Pull 0 T (pc z) e'))) (Subsingleton.elim _ _))
    have hTRead : (fun z : Off => zeroth (incCore v) z.val) =ᵐ[mZ]
        fun z => tSmooth z.val := by
      filter_upwards [hJetZero (incCore v), hG₀Core T (Ox (incCore v)) hVT] with z h₁ h₂
      change zeroth (incCore v) z.val = _ at h₁
      rw [h₁,h₂,hTZero]
    have hTFirst : ∀ i : Fin 4, (fun z : Off => first i (incCore v) z.val) =ᵐ[mZ]
        fun z => fderiv ℝ tSmooth z.val (d i) := by
      intro i
      exact hRegQ.ae (same_first_slots_of_smooth_read rank 1 W (W \ AX) hW hWreg sdiff_subset
        (jet (incCore v)) (hFirstWeak (incCore v)) le_rfl tSmooth
        (hPullSmooth 0 T hTS 0)
        (ae_mono (Measure.restrict_mono sdiff_subset le_rfl) (hLiftAE hTRead)) i)
    let physT : T0 := fun q => S.weight q • T q
    let Δa := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A) DA
    let Δr := scalarNativeDeltaCore E J g Aref Dref
    let N : T0 := fun q => (S.weight q)⁻¹ • (Δa physT q - Δr physT q)
    have hN : (fun z : Off => G₀ (Oy ((L₀-Nref) (incCore v))) z.val) =ᵐ[mZ]
        fun z => C.fiberIsometry z (Pull 0 N (pc z) 0) :=
      hG₀Core N _ (hCore v (incCore v) rfl)
    have hM : mSmall ≤ mZ := Measure.restrict_le_self
    filter_upwards [hSae,ae_mono hM hN,ae_mono hM hTRead,
      ae_mono hM (ae_all_iff.mpr hTFirst),ae_mono hM (ae_all_iff.mpr hActualZero),
      ae_mono hM (ae_all_iff.mpr fun i => ae_all_iff.mpr (hAFirstOff i))]
      with z hz hNval hTval htD haVal haD
    as_aux_lemma =>
      have hzW := hSW hz
      let q := pc z
      have hq : q ∈ region e := hSupport z hzW
      obtain ⟨A₀,_,_,_,hA₀,_,hAGerm⟩ :=
        localized_smooth_time_pullback S e (region e) hRegionOpen (hRegion e) f
          hSource hMaps hSmoothF hSmoothInv 1 A hASmooth q hq
      obtain ⟨T₀,L,hL,_,hT₀,hT₀Zero,hTGerm⟩ :=
        localized_smooth_time_pullback S e (region e) hRegionOpen (hRegion e) f
          hSource hMaps hSmoothF hSmoothInv 0 T hTS q hq
      obtain ⟨_,_,⟨DA₀⟩⟩ :=
        OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
          S A₀ hA₀
      let localT : T0 := fun y => factor • T₀ y
      have hLocalT : CovariantSobolev.SmoothTensor ad localT :=
        original_smooth_scalar_mul_tensor E J (fun _ => factor) contMDiff_const 0 T₀ hT₀
      have hLocalTZero : ∀ y, y ∉ L → localT y = 0 := by
        intro y hy
        have hZero : factor • (0 : ContinuousMultilinearMap ℝ
            (fun _ : Fin 0 => TangentSpace (𝓡 4) y) (ASDAdjoint.Fiber E y)) = 0 := by
          apply ContinuousMultilinearMap.ext
          intro u
          change factor • (0 : ASDAdjoint.Fiber E y) = 0
          exact smul_zero factor
        exact (congrArg (fun u : _ => factor • u) (hT₀Zero y hy)).trans hZero
      have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 localT := by
        intro t
        apply actual_original_native_tensor_orbifold_smooth_from_compact_raw_read
          E (S.atlas.charts t) 0 localT L hL hLocalTZero
        exact original_actual_off_axis_cover_tensor_is_smooth E J
          (ne_of_gt (S.atlas.charts t).positive_order) (S.atlas.charts t) 0 localT hLocalT
      obtain ⟨θₘ,hθₘ,hθₘval,_⟩ := hOrb s
      let θ : V → ad := fun z => θₘ z 0
      have hθ : ContDiffOn ℝ ∞ θ U := (smooth_multilinear_evaluation (0 : Fin 0 → V)).comp_contDiffOn hθₘ
      have hθCoord (y : Off) : θ y.val = C.fiberIsometry y (localT (pc y) 0) := by
        exact (hθₘval y 0).trans
          (congrArg (C.fiberIsometry y) (congrArg (localT (pc y)) (Subsingleton.elim _ _)))
      let physLocal : T0 := fun y => S.weight y • localT y
      have hPL : CovariantSobolev.SmoothTensor ad physLocal :=
        original_smooth_scalar_mul_tensor E J S.weight hWeight 0 localT hLocalT
      have hPT : CovariantSobolev.SmoothTensor ad physT :=
        original_smooth_scalar_mul_tensor E J S.weight hWeight 0 T hTS
      have hWGerm : ∀ᶠ y in 𝓝 q, physLocal y = Pull 0 physT y := by
        filter_upwards [hTGerm,hRegionOpen.mem_nhds hq] with y hy hyr
        apply ContinuousMultilinearMap.ext
        intro v'
        have hy' : T₀ y = Pull 0 T y := hy
        change (S.weight y • (factor • T₀ y)) v' = _
        rw [hy']
        simp only [physT,Pull,originalActualAdjointTensorPullback,smul_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply, map_smul]
        rw [hRatio y hyr, smul_smul, mul_comm factor]
        rfl
      let Δ₀ := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A₀) DA₀
      let value₀ := Δ₀ physLocal q 0 - Δr physLocal q 0
      let value₁ := Δa physT (f q) 0 - Δr physT (f q) 0
      have hCov := smooth_physical_hessian_difference_transport S hGeom e (region e) hRegionOpen
        (hRegion e) a ha f hSource hMaps hSmoothF hSmoothInv hIso hForward
        A₀ A hA₀ hASmooth DA₀ DA physLocal physT hPL hPT q hq hAGerm hWGerm
      let Cq := originalActualAdjointEndCoefficientLinear E e q
      let Cf := originalActualAdjointEndCoefficientLinear E e (f q)
      have hInvertible : Cq.IsInvertible := by
        obtain ⟨pt,hpt,_,hEq⟩ := (hRegion e q).mp hq
        change (originalActualAdjointEndCoefficientLinear E e q).IsInvertible
        rw [←hEq]
        exact original_actual_adjoint_end_coefficient_linear_isInvertible E e pt hpt
      have hCov' : Cq value₀ = Cf value₁ := by
        simpa only [value₀,value₁,Cq,Cf,Δ₀,Δa,Δr,original_actual_adjoint_end_coefficient_linear_full_value] using hCov
      have hNcoef : Cq (Pull 0 N q 0) = (S.weight (f q))⁻¹ • Cf value₁ := by
        have h :=
          original_actual_tensor_pullback_coefficient_at_vectors E J e f (Pull 0 N) N q hInvertible
            rfl 0 0 (fun i => Fin.elim0 i)
        have heq : Cf (N (f q) 0) = Cq (Pull 0 N q 0) := by
          simpa only [Cf,Cq,original_actual_adjoint_end_coefficient_linear_full_value] using h
        rw [← heq]
        change Cf ((S.weight (f q))⁻¹ • value₁) = _
        exact map_smul Cf _ _
      have hNAt : Pull 0 N q 0 = factor⁻¹ • ((S.weight q)⁻¹ • value₀) := by
        apply hInvertible.injective
        rw [hNcoef, ← hCov', hRatio q hq]
        simp only [map_smul, smul_smul, mul_inv_rev]
        rw [mul_comm]
      obtain ⟨α,hα,hαval,hPoint⟩ := hLiteral A₀ DA₀ model
      have hP := hPoint localT hLocalT θ hθ hθCoord z
      have hAlphaG (i : Fin 4) : (fun y => lith (α i y)) =ᶠ[𝓝 z.val] aSmooth i := by
        rw [← hOff.isOpenEmbedding_subtypeVal.map_nhds_eq z]
        change ∀ᶠ y : Off in 𝓝 z, lith (α i y.val) = aSmooth i y.val
        filter_upwards [hPc.continuousAt.eventually hAGerm] with y hy
        calc
          _ = lith (C.fiberIsometry y (A₀ (pc y)
              (fun _ => ASDAdjoint.coverTangent ν C.chart y (d i)))) := congrArg lith (hαval i y)
          _ = lith (C.fiberIsometry y (Pull 1 A (pc y)
              (fun _ => ASDAdjoint.coverTangent ν C.chart y (d i)))) :=
            congrArg (fun a => lith (C.fiberIsometry y
              (a (fun _ => ASDAdjoint.coverTangent ν C.chart y (d i))))) hy
          _ = _ := (hCoverEval 1 (Pull 1 A) (fun _ => d i) y).symm
      have hThetaG : (fun y => lith (θ y)) =ᶠ[𝓝 z.val] fun y => factor • tSmooth y := by
        rw [← hOff.isOpenEmbedding_subtypeVal.map_nhds_eq z]
        change ∀ᶠ y : Off in 𝓝 z, lith (θ y.val) = factor • tSmooth y.val
        filter_upwards [hPc.continuousAt.eventually hTGerm] with y hy
        have hy' : T₀ (pc y) = Pull 0 T (pc y) := hy
        rw [hθCoord,hTZero]
        simp only [localT,smul_apply,hy',map_smul]
      let input : Option (Fin 4) → F := fun i => reads i (incCore v) z.val
      have hSlotZero : lith (θ z.val) = factor • input none := hThetaG.self_of_nhds.trans (congrArg _ hTval.symm)
      have hForwardU (i : Fin 4) :
          fderiv ℝ (fun y => lith (θ y)) z.val (d i) = factor • input (some i) := by
        rw [hThetaG.fderiv_eq]
        have htDiff : DifferentiableAt ℝ tSmooth z.val :=
          ((hPullSmooth 0 T hTS 0).contDiffAt (hWreg.mem_nhds
            ⟨hzW,((Set.ext_iff.mp hOffEq z.val).mp z.property).2⟩)).differentiableAt (by simp)
        rw [fderiv_fun_const_smul htDiff, smul_apply]
        exact congrArg _ (htD i).symm
      have hAlphaAt (i : Fin 4) : lith (α i z.val) = actual i [] z.val := by
        exact (hAlphaG i).self_of_nhds.trans
          ((hCoverEval 1 (Pull 1 A) (fun _ => d i) z).trans (haVal i).symm)
      have hAlphaD (i j : Fin 4) :
          fderiv ℝ (fun y => lith (α j y)) z.val (d i) = actual j [i] z.val := by
        rw [(hAlphaG j).fderiv_eq]
        exact (haD i j).symm
      have hCompPoint : lith (C.fiberIsometry z ((S.weight q)⁻¹ • value₀)) =
          literal z.val (factor • input) := by
        change _ = literal_difference_linear H (fun i j => ginv i j z.val)
          (fun i => BF i z.val) (fun i j l => Γ i j l z.val)
          (fun i => actual i [] z.val) (fun i j => actual j [i] z.val) (factor • input)
        rw [literal_difference_linear_apply]
        have hLiteralPoint :
            lith (C.fiberIsometry z ((S.weight q)⁻¹ • value₀)) =
              -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j z.val) •
                (H (lith (α i z.val)) (fderiv ℝ (fun y => lith (θ y)) z.val (d j)) +
                  H (lith (α j z.val)) (fderiv ℝ (fun y => lith (θ y)) z.val (d i)) +
                  H (fderiv ℝ (fun y => lith (α j y)) z.val (d i)) (lith (θ z.val)) +
                  BF i z.val (H (lith (α j z.val)) (lith (θ z.val))) +
                  H (lith (α i z.val)) (BF j z.val (lith (θ z.val))) +
                  H (lith (α i z.val)) (H (lith (α j z.val)) (lith (θ z.val))) -
                  ∑ k : Fin 4, Γ i j k z.val • H (lith (α k z.val)) (lith (θ z.val)))) := hP
        simpa only [hSlotZero, hForwardU, hAlphaAt, hAlphaD, Pi.smul_apply] using hLiteralPoint
      rw [hNval,hNAt,map_smul,map_smul,hCompPoint,map_smul, smul_smul,
        inv_mul_cancel₀ hFactor.ne',one_smul]
  run_tac liftM (recordBoundary "SMOOTH_CORE_IS_THE_ACTUAL_TRANSPORTED_SEVEN_TERMS")
  obtain ⟨Dzero,hDzero,hProductZero⟩ :=
    recentered_hessian_product rank U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hClosed hBox
      ginv BF Γ hg hBF hΓ H k 0 hk (by omega)
  let Cslot := max ‖zeroth‖ (Real.sqrt Cread)
  let Cmass := ∑ j : Fin 2, ∑ _i : Fin j.val → Fin 4, Cslot
  have hMass (x : X) : mass W (0+1) (jet x) ≤ Cmass * ‖x‖ := by
    have hSlot (word : List (Fin 4)) : ‖jet x word‖ ≤ Cslot * ‖x‖ := by
      cases word with
      | nil => exact (zeroth.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      | cons i t => exact (hFirstBound x i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    dsimp only [mass,Cmass]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hSlot (List.ofFn i)
  let massA := ∑ i : Fin 4, mass W k (actual i)
  have hMassA : 0 ≤ massA := by dsimp only [massA,mass]; positivity
  let bound := Dzero * (massA + massA^2) * Cmass
  have hZeroExists (x : X) : ∃ v : Lp F 2 flatsmall,
      ((fun z : V => v z) =ᵐ[flatsmall] fun z => literal z (fun i => reads i x z)) ∧
      ‖v‖ ≤ bound * ‖x‖ := by
    as_aux_lemma =>
      obtain ⟨v,hWv,hVal,hNorm⟩ := hProductZero actual (jet x)
        (fun i word j hLen test ht => hActualWeak i word j hLen test ht.1 ht.2.1 ht.2.2)
        (fun word j hLen test ht => hFirstWeak x word j hLen test ht.1 ht.2.1 ht.2.2)
      refine ⟨v [], ?_,?_⟩
      · have hv := hVal [] (by simp)
        have hf := literal_difference_on_the_empty_word H ginv BF Γ
          (fun i word z => actual i word z) (fun word z => jet x word z) iter (fun _ => rfl)
        refine hv.trans (Eventually.of_forall fun z => (hf z).trans ?_)
        apply congrArg (literal z)
        funext slot
        cases slot <;> rfl
      · have hn := hNorm 0 Fin.elim0 (by simp)
        rw [show (List.ofFn (Fin.elim0 : Fin 0 → Fin 4)) = [] by rfl] at hn
        refine hn.trans ?_
        change Dzero * (massA + massA^2) * mass W (0+1) (jet x) ≤ _
        rw [show bound * ‖x‖ = Dzero * (massA + massA^2) * (Cmass * ‖x‖) by dsimp [bound]; ring]
        exact mul_le_mul_of_nonneg_left (hMass x) (by positivity)
  have hFlatRestrict : Measure.QuasiMeasurePreserving (id : V → V) flatsmall flat :=
    (Measure.QuasiMeasurePreserving.id flat).mono_left (Measure.restrict_mono hSW le_rfl).absolutelyContinuous
  obtain ⟨Pzero,hPzero⟩ := bounded_literal_zero_action (id : V → V) hFlatRestrict reads literal bound
    hZeroExists
  let nativeDiff : X →L[ℝ] Lp ad 2 phys := G₀.comp (Oy.comp (L₀-Nref))
  have hCompare (x : X) :
      (fun z : Off => lith (nativeDiff x z.val)) =ᵐ[mSmall] fun z => Pzero x z.val := by
    apply dense_core_ae_identity incCore hDense hIncPhysQ hIncSmallQ lith.toContinuousLinearMap nativeDiff Pzero
    intro v
    have hp : (fun z : Off => Pzero (incCore v) z.val) =ᵐ[mSmall]
        fun z => literal z.val (fun i => reads i (incCore v) z.val) :=
      hIncSmallQ.ae (hPzero (incCore v)).1
    exact (hCoreValue v).trans hp.symm
  run_tac liftM (recordBoundary "SAME_CLOSED_NATIVE_DIFFERENCE_AT_ALL_H2_INPUTS")
  intro x u hu hUZero af uf terms val
  obtain ⟨out,hWeak,hValues,hNorm⟩ := hProduct actual u
    (fun i word j hLen test ht => hActualWeak i word j hLen test ht.1 ht.2.1 ht.2.2)
    (fun word j hLen test ht => hu word j hLen test ht.1 ht.2.1 ht.2.2)
  have hZeroEq : u [] = jet x [] := by
    apply Lp.ext
    exact hLiftAE (hUZero.trans (hJetZero x).symm)
  have hEqSlots (i : Fin 4) : u [i] = jet x [i] :=
    same_weak_read_of_equal_zeroth rank hW u (jet x) hu (hFirstWeak x) hZeroEq
      [i] (by simp) (by simp)
  refine ⟨out,(fun word i h v hv hc hs => hWeak word i h v ⟨hv,hc,hs⟩),
    hValues,?_,hNorm⟩
  have hLiteralZero : (fun z : V => out [] z) =ᵐ[flatsmall]
      fun z => literal z (fun i => reads i x z) := by
    have hVal := hValues [] (Nat.zero_le _)
    have hf := literal_difference_on_the_empty_word H ginv BF Γ
      (fun i word z => actual i word z) (fun word z => u word z) iter (fun _ => rfl)
    refine hVal.trans (Eventually.of_forall fun z => (hf z).trans ?_)
    apply congrArg (literal z)
    funext slot
    cases slot with
    | none => exact congrArg (fun v : Lp F 2 flat => v z) hZeroEq
    | some i => exact congrArg (fun v : Lp F 2 flat => v z) (hEqSlots i)
  have hp : (fun z : Off => Pzero x z.val) =ᵐ[mSmall]
      fun z => literal z.val (fun i => reads i x z.val) := hIncSmallQ.ae (hPzero x).1
  have ho : (fun z : Off => out [] z.val) =ᵐ[mSmall]
      fun z => literal z.val (fun i => reads i x z.val) := hIncSmallQ.ae hLiteralZero
  exact ho.trans (hp.symm.trans (hCompare x).symm)


run_cmd recordBoundary "SOURCE_EOF"


end KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter
