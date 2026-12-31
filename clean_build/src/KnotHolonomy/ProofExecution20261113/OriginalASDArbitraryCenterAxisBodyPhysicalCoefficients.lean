import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients
universe u

private def recordWindowBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn ("B1530:" ++ stage ++ ":NOT_PASS")
  stderr.flush

run_cmd recordWindowBoundary "BEGIN"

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

run_cmd recordWindowBoundary "ACTUAL_TRANSLATION_OF_ORDERED_JETS"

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

private theorem recentered_hessian_product
    (d : ℕ) (U : Set Coord) (x₀ : Coord) (R r₁ r₂ : ℝ)
    (hU : IsOpen U) (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hr₁R : r₁ < R)
    (hClosed : Metric.closedBall x₀ R ⊆ U) (hBox : Metric.closedBall (0 : Coord) R ⊆ Box)
    (ginv : Fin 4 → Fin 4 → Coord → ℝ) (Bφ : Fin 4 → Coord → Field d →L[ℝ] Field d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (ginv i j) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (Bφ i) U) (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U)
    (H : Field d →L[ℝ] Field d →L[ℝ] Field d) (s m : ℕ)
    (hs : 4 ≤ s) (hm : m+1 ≤ s) :
    let outer := Metric.ball x₀ R
    let innerBall := Metric.ball x₀ r₂
    ∃ D > (0 : ℝ), ∀ (a : Fin 4 → Jets d outer) (u : Jets d outer),
      (∀ i, Weak outer s (a i)) → Weak outer (m+1) u →
      ∃ out : Jets d innerBall,
        Weak innerBall m out ∧
        (fun x : Coord => out [] x) =ᵐ[Flat innerBall] (fun x =>
          -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
            (H (a i [] x) (u [j] x) + H (a j [] x) (u [i] x) + H (a j [i] x) (u [] x) +
             Bφ i x (H (a j [] x) (u [] x)) +
             H (a i [] x) (Bφ j x (u [] x)) +
             H (a i [] x) (H (a j [] x) (u [] x)) -
             ∑ l : Fin 4, Γ i j l x • H (a l [] x) (u [] x)))) ∧
        ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
          let massA := ∑ j : Fin 4, mass s (a j)
          ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) * mass (m+1) u := by
  intro outer innerBall
  let τ := fun z : Coord => x₀+z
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
    build ac uc (fun i => hWeak s (a i) (ha i)) (hWeak (m+1) u hu)
  let out : Jets d innerBall := fun w => put.symm (out₀ w)
  refine ⟨out, hWeakBack m out₀ hOut, ?_, ?_⟩
  · have hRead := (shift_back_preserves_ball x₀ r₂).quasiMeasurePreserving.ae_eq_comp
      (hOutRead [] (Nat.zero_le _))
    have hA : ∀ᵐ x ∂(Flat innerBall), ∀ i : Fin 4, ac i [] (x-x₀) = a i [] x :=
      ae_all_iff.mpr fun i => shifted_jet_read_on_inner (d := d) x₀
        (hr₂₁.le.trans hr₁R.le) pull hPull (a i [])
    have hAd : ∀ᵐ x ∂(Flat innerBall), ∀ i j : Fin 4, ac j [i] (x-x₀) = a j [i] x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => shifted_jet_read_on_inner (d := d) x₀
        (hr₂₁.le.trans hr₁R.le) pull hPull (a j [i])
    have hU := shifted_jet_read_on_inner (d := d) x₀ (hr₂₁.le.trans hr₁R.le) pull hPull (u [])
    have hUd : ∀ᵐ x ∂(Flat innerBall), ∀ i : Fin 4, uc [i] (x-x₀) = u [i] x :=
      ae_all_iff.mpr fun i => shifted_jet_read_on_inner (d := d) x₀
        (hr₂₁.le.trans hr₁R.le) pull hPull (u [i])
    filter_upwards [hPut (out₀ []), hRead, hA, hAd, hU, hUd] with x hx hy hax hdx hux hdux
    refine hx.trans ?_
    change uc [] (x-x₀) = u [] x at hux
    have hTranslate : τ (x-x₀) = x := by dsimp [τ]; abel
    simpa only [List.foldr_nil, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_apply, ContinuousLinearMap.id_apply,
      Function.comp_apply, hTranslate, hax, hdx, hux, hdux] using hy
  · intro k i hk
    have hb := hOutNorm k i hk
    change ‖put.symm (out₀ (List.ofFn i))‖ ≤ _
    rw [hPutNorm]
    simpa only [ac, uc, hNorm, mass] using hb

run_cmd recordWindowBoundary "CENTERED_HESSIAN_PRODUCTS"
private theorem recentered_cartan_product
    (d : ℕ) (U : Set Coord) (x₀ : Coord) (R r₁ r₂ : ℝ)
    (hU : IsOpen U) (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hr₁R : r₁ < R)
    (hClosed : Metric.closedBall x₀ R ⊆ U) (hBox : Metric.closedBall (0 : Coord) R ⊆ Box)
    (ginv : Fin 4 → Fin 4 → Coord → ℝ) (Bφ : Fin 4 → Coord → Field d →L[ℝ] Field d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ) (w : Coord → ℝ) (b : Fin 4 → Coord → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (ginv i j) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (Bφ i) U) (hΓ : ∀ i j l, ContDiffOn ℝ ∞ (Γ i j l) U)
    (hw : ContDiffOn ℝ ∞ w U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (H : Field d →L[ℝ] Field d →L[ℝ] Field d) (v : Coord → Field d)
    (hv : ContDiffOn ℝ ∞ v U) (s m : ℕ) (hs : 4 ≤ s) (hm : m+1 ≤ s) :
    let outer := Metric.ball x₀ R
    let innerBall := Metric.ball x₀ r₂
    ∀ u : Jets d outer, Weak outer (m+1) u →
      (fun x : Coord => u [] x) =ᵐ[Flat outer] v →
      (∀ i, (fun x : Coord => u [i] x) =ᵐ[Flat outer] deriv v i) →
      ∃ D > (0 : ℝ), ∀ a : Fin 4 → Jets d outer, (∀ i, Weak outer s (a i)) →
        ∃ out : Jets d innerBall,
          Weak innerBall m out ∧
          (fun x : Coord => out [] x) =ᵐ[Flat innerBall] (fun x =>
            -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
              (H (a i [] x) (deriv v j x) + H (a j [] x) (deriv v i x) + H (a j [i] x) (v x) +
                (b i x) • H (a j [] x) (v x) + Bφ i x (H (a j [] x) (v x)) +
                H (a i [] x) (Bφ j x (v x)) + (w x) • H (a i [] x) (H (a j [] x) (v x)) -
                ∑ l : Fin 4, (Γ i j l x) • H (a l [] x) (v x)))) ∧
          ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
            let massA := ∑ j : Fin 4, mass s (a j)
            ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) := by
  intro outer innerBall u hu hu0 hu1
  let τ := fun z : Coord => x₀+z
  let U₀ := τ ⁻¹' U
  let outer₀ := Metric.ball (0 : Coord) R
  let inner₀ := Metric.ball (0 : Coord) r₂
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add contDiff_id
  have hU₀ : IsOpen U₀ := hU.preimage hτ.continuous
  have hComp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Coord → F} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (f ∘ τ) U₀ :=
    hf.comp hτ.contDiffOn fun _ hz => hz
  have hClosed₀ := recenter_closed_window U x₀ R hClosed hBox
  have hOuter₀ : outer₀ ⊆ U₀ := Metric.ball_subset_closedBall.trans (hClosed₀.trans inter_subset_left)
  have hDeriv (i : Fin 4) (z : Coord) (hz : z ∈ U₀) :
      deriv (v ∘ τ) i z = deriv v i (τ z) := by
    have hD := (hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hShift : HasFDerivAt τ (ContinuousLinearMap.id ℝ Coord) z :=
      (hasFDerivAt_id z).const_add x₀
    have h := hD.hasFDerivAt.comp z hShift
    have hd : fderiv ℝ (v ∘ τ) z = fderiv ℝ v (τ z) := by
      simpa only [ContinuousLinearMap.comp_id] using h.fderiv
    exact congrArg (fun A : Coord →L[ℝ] Field d => A (dir i)) hd
  have hO := translate_ordered_jets d x₀ outer Metric.isOpen_ball
  have hI := translate_ordered_jets d x₀ innerBall Metric.isOpen_ball
  dsimp only at hO hI
  rw [addLeft_ball x₀ R] at hO
  rw [addLeft_ball x₀ r₂] at hI
  obtain ⟨pull, hPull, _, hNorm, _, hWeak, _⟩ := hO
  obtain ⟨put, _, hPut, _, hPutNorm, _, hWeakBack⟩ := hI
  let uc : Jets d outer₀ := fun j => pull (u j)
  have hMp := translate_restricted_volume x₀ outer
  change MeasurePreserving τ (Flat (τ ⁻¹' Metric.ball x₀ R)) (Flat outer) at hMp
  rw [show τ ⁻¹' Metric.ball x₀ R = outer₀ from addLeft_ball x₀ R] at hMp
  have hU0 : (fun z : Coord => uc [] z) =ᵐ[Flat outer₀] v ∘ τ :=
    (hPull (u [])).trans (hMp.quasiMeasurePreserving.ae_eq_comp hu0)
  have hU1 (i : Fin 4) : (fun z : Coord => uc [i] z) =ᵐ[Flat outer₀] deriv (v ∘ τ) i := by
    filter_upwards [hPull (u [i]), hMp.quasiMeasurePreserving.ae_eq_comp (hu1 i),
      ae_restrict_mem (μ := (volume : Measure Coord)) Metric.isOpen_ball.measurableSet]
      with z hRead hDer hz
    exact hRead.trans (hDer.trans (hDeriv i z (hOuter₀ hz)).symm)
  obtain ⟨D, hD, build⟩ :=
    OriginalASDNormalizedCartanCorrectionHasAllItsSameWeakJets.the_weight_cancelled_cartan_correction_has_the_actual_ordered_weak_jets
      d U₀ 0 R r₁ r₂ hU₀ hr₂ hr₂₁ hr₁R hClosed₀
      (fun i j => ginv i j ∘ τ) (fun i => Bφ i ∘ τ) (fun i j l => Γ i j l ∘ τ)
      (w ∘ τ) (fun i => b i ∘ τ) (fun i j => hComp (hG i j))
      (fun i => hComp (hB i)) (fun i j l => hComp (hΓ i j l))
      (hComp hw) (fun i => hComp (hb i)) H (v ∘ τ) (hComp hv) s m hs hm
      uc (hWeak (m+1) u hu) hU0 hU1
  refine ⟨D, hD, ?_⟩
  intro a ha
  let ac : Fin 4 → Jets d outer₀ := fun i j => pull (a i j)
  obtain ⟨out₀, hOut, hOutRead, hOutNorm⟩ := build ac (fun i => hWeak s (a i) (ha i))
  let out : Jets d innerBall := fun j => put.symm (out₀ j)
  refine ⟨out, hWeakBack m out₀ hOut, ?_, ?_⟩
  · have hBack := shift_back_preserves_ball x₀ r₂
    have hRead := hBack.quasiMeasurePreserving.ae_eq_comp hOutRead
    have hInnerAE := hBack.quasiMeasurePreserving.ae
      (ae_restrict_mem (μ := (volume : Measure Coord)) (s := inner₀) Metric.isOpen_ball.measurableSet)
    have hA : ∀ᵐ x ∂(Flat innerBall), ∀ i : Fin 4, ac i [] (x-x₀) = a i [] x :=
      ae_all_iff.mpr fun i => shifted_jet_read_on_inner (d := d) x₀
        (hr₂₁.le.trans hr₁R.le) pull hPull (a i [])
    have hAd : ∀ᵐ x ∂(Flat innerBall), ∀ i j : Fin 4, ac j [i] (x-x₀) = a j [i] x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => shifted_jet_read_on_inner (d := d) x₀
        (hr₂₁.le.trans hr₁R.le) pull hPull (a j [i])
    filter_upwards [hPut (out₀ []), hRead, hInnerAE, hA, hAd] with x hx hy hInner hax hdx
    refine hx.trans ?_
    have hTranslate : τ (x-x₀) = x := by dsimp [τ]; abel
    have hD (i : Fin 4) : deriv (v ∘ τ) i (x-x₀) = deriv v i x := by
      rw [hDeriv i _ (hOuter₀ (Metric.ball_subset_ball (hr₂₁.le.trans hr₁R.le) hInner)), hTranslate]
    have hDerivative (i : Fin 4) :
        fderiv ℝ (v ∘ τ) (x-x₀) (EuclideanSpace.single i 1) = deriv v i x := hD i
    simpa only [Function.comp_apply, hTranslate, hDerivative, hax, hdx] using hy
  · intro k i hk
    have hb := hOutNorm k i hk
    change ‖put.symm (out₀ (List.ofFn i))‖ ≤ _
    rw [hPutNorm]
    simpa only [ac, hNorm, mass] using hb

run_cmd recordWindowBoundary "CENTERED_CARTAN_PRODUCTS"

/-! The ordinary full-axis regularity stages use the published physical
coefficient and weak-read proofs. Only the two periodic product calls and the
size control are changed to use the box centered at the origin. -/

namespace ClosedPhysicalDifference

open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1530_ClosedPhysicalDifference:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f63b92b0c3c0_B1443_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev Word := List (Fin 4)
private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev der {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (direction i)
private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Set E4) (v : E4 → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B
private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : Set E4) (k : ℕ) (jets : Word → Lp F 2 (volume.restrict B)) :=
  ∀ (w : Word) (i : Fin 4), w.length < k → ∀ v, Test B v →
    (∫ x, inner ℝ (jets (i :: w) x) (v x) ∂volume.restrict B) =
      -(∫ x, inner ℝ (jets w x) (der i v x) ∂volume.restrict B)

private theorem reindex_weak {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [InnerProductSpace ℝ A] [InnerProductSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] F) {B : Set E4} {k : ℕ} {jets : Word → Lp A 2 (volume.restrict B)}
    (hWeak : Weak B k jets) :
    Weak B k (fun w => e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) := by
  intro w i hw v hv
  let v' : E4 → A := e.symm ∘ v
  have hs : tsupport v' ⊆ tsupport v := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by
      change e.symm (v x) = 0
      rw [image_eq_zero_of_notMem_tsupport hn,map_zero])
  have hv' : Test B v' :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩
  have hδ : ∀ x, der i v' x = e.symm (der i v x) := by
    intro x
    change fderiv ℝ (e.symm.toLinearIsometry.toContinuousLinearMap ∘ v) x (direction i) = _
    rw [fderiv_comp x e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
      (hv.1.differentiable (by simp) x),e.symm.toLinearIsometry.toContinuousLinearMap.fderiv]
    rfl
  have hLeft :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets (i :: w) x) (v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets (i :: w))] with x hx
    exact (congrArg (fun a : F => inner ℝ a (v x)) hx).trans (e.inner_map_eq_flip _ _)
  have hRight :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets w x) (der i v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets w)] with x hx
    exact (congrArg (fun a : F => inner ℝ a (der i v x)) hx).trans
      ((e.inner_map_eq_flip _ _).trans (congrArg (inner ℝ (jets w x)) (hδ x).symm))
  change (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) =
      -(∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B)
  rw [hLeft,hRight]
  exact hWeak w i hw v' hv'

private theorem reindex_bound {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F)
    {μ : Measure E4} (u : Lp A 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp u‖ ≤ ‖u‖ := by
  have he : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    refine e.toLinearIsometry.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => ?_
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [e.norm_map,one_mul]
  exact (e.toLinearIsometry.toContinuousLinearMap.norm_compLp_le u).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u))

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

run_cmd recordBoundary "SAME_L2_REINDEXED_TESTS_AND_OFF_AXIS_MEASURE"

private abbrev RankZeroIndex (d : ℕ) := TensorHSReadout.Index 4 d 0
private abbrev RankZeroColor (d : ℕ) := EuclideanSpace ℝ (RankZeroIndex d)
private abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def rankZeroIso (d : ℕ) : RankZeroColor d ≃ₗᵢ[ℝ] Coordinates d := by
  letI : Unique (Fin 0 → Fin 4) := ⟨⟨0⟩,fun g => funext fun i => Fin.elim0 i⟩
  exact LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin d) (Fin 0 → Fin 4))

private theorem rankZeroIso_coeff (d : ℕ) (f : Fin d → ℝ) :
    rankZeroIso d (WithLp.toLp 2 (fun i : RankZeroIndex d => f i.2)) = WithLp.toLp 2 f := by
  apply PiLp.ext
  intro i
  rfl

private theorem ordered_iso {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F) (w : Word) (f : E4 → A) :
    w.foldr der (e ∘ f) = e ∘ w.foldr der f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change der i (w.foldr der (e ∘ f)) = e ∘ der i (w.foldr der f)
    rw [ih]
    funext x
    exact DFunLike.congr_fun (LinearIsometryEquiv.comp_fderiv e) (direction i)

private theorem lp_comp_read {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] {μ : Measure E4} (e : A ≃ₗᵢ[ℝ] F) (v : Lp A 2 μ) :
    (fun x => (e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ v) x) =ᵐ[μ] fun x => e (v x) :=
  e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL v

run_cmd recordBoundary "RANK_ZERO_TENSOR_COORDINATES_AND_EXACT_ORDERED_ISOMETRY"

private theorem dense_original_core {A B : Type*} [TopologicalSpace B]
    {S : Set B} (lift : A → S) (embed : A → B) (h : ∀ a, (lift a).val = embed a)
    (hS : S = closure (range embed)) : DenseRange lift := by
  intro x
  rw [closure_subtype]
  have hRange : Subtype.val '' range lift = range embed := by
    ext b
    constructor
    · rintro ⟨p,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(h a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨lift a,⟨a,rfl⟩,h a⟩
  rw [hRange,← hS]
  exact x.property
private def lowerLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ginv : Fin 4 → Fin 4 → ℝ) (Bφ : Fin 4 → F →L[ℝ] F) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : F →L[ℝ] F →L[ℝ] F) (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F) :
    (F × (Fin 4 → F)) →ₗ[ℝ] F :=
  let p0 := LinearMap.fst ℝ F (Fin 4 → F)
  let p1 (i : Fin 4) : (F × (Fin 4 → F)) →ₗ[ℝ] F :=
    (LinearMap.proj i).comp (LinearMap.snd ℝ F (Fin 4 → F))
  let entry (i j : Fin 4) : (F × (Fin 4 → F)) →ₗ[ℝ] F :=
    (H (a i)).toLinearMap.comp (p1 j) + (H (a j)).toLinearMap.comp (p1 i) +
    (H (da i j)).toLinearMap.comp p0 +
    (Bφ i).toLinearMap.comp ((H (a j)).toLinearMap.comp p0) +
    (H (a i)).toLinearMap.comp ((Bφ j).toLinearMap.comp p0) +
    (H (a i)).toLinearMap.comp ((H (a j)).toLinearMap.comp p0) -
    (∑ k : Fin 4, Γ i j k • ((H (a k)).toLinearMap.comp p0))
  Neg.neg (∑ i : Fin 4, ∑ j : Fin 4, ginv i j • entry i j)

private theorem lowerLinear_value {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ginv : Fin 4 → Fin 4 → ℝ) (Bφ : Fin 4 → F →L[ℝ] F) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : F →L[ℝ] F →L[ℝ] F) (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F)
    (v : F × (Fin 4 → F)) :
    lowerLinear ginv Bφ Γ H a da v =
      -(∑ i : Fin 4, ∑ j : Fin 4, ginv i j •
        (H (a i) (v.2 j) + H (a j) (v.2 i) + H (da i j) v.1 +
          Bφ i (H (a j) v.1) + H (a i) (Bφ j v.1) + H (a i) (H (a j) v.1) -
          ∑ k : Fin 4, Γ i j k • H (a k) v.1)) := by
  simp only [lowerLinear,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,LinearMap.fst_apply,LinearMap.snd_apply,LinearMap.proj_apply]

private theorem bounded_lower {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure E4} (hν : ν ≤ μ) (R : Word → X →L[ℝ] Lp F 2 μ)
    (lower : E4 → (F × (Fin 4 → F)) →ₗ[ℝ] F) (C : ℝ)
    (h : ∀ x, ∃ y : Lp F 2 ν, ((fun p => y p) =ᵐ[ν]
      (fun p => lower p (R [] x p,fun i => R [i] x p))) ∧ ‖y‖ ≤ C * ‖x‖) :
    ∃ P : X →L[ℝ] Lp F 2 ν, ∀ x, (fun p => P x p) =ᵐ[ν]
      fun p => lower p (R [] x p,fun i => R [i] x p) := by
  classical
  choose y hRead hNorm using h
  have hAdd (x z : X) (w : Word) : ∀ᵐ p ∂ν,
      R w (x+z) p = R w x p + R w z p := by
    rw [map_add]
    exact (Lp.coeFn_add (R w x) (R w z)).filter_mono (ae_mono hν)
  have hSmul (c : ℝ) (x : X) (w : Word) : ∀ᵐ p ∂ν,
      R w (c • x) p = c • R w x p := by
    rw [map_smul]
    exact (Lp.coeFn_smul c (R w x)).filter_mono (ae_mono hν)
  let L : X →ₗ[ℝ] Lp F 2 ν :=
    { toFun := y
      map_add' := by
        intro x z
        apply Lp.ext
        filter_upwards [hRead (x+z),hRead x,hRead z,Lp.coeFn_add (y x) (y z),
          hAdd x z [],ae_all_iff.2 (fun i : Fin 4 => hAdd x z [i])] with p hsum hx hz hval h0 h1
        change y (x+z) p = (y x + y z) p
        have he : (R [] (x+z) p,fun i => R [i] (x+z) p) =
            (R [] x p,fun i => R [i] x p) + (R [] z p,fun i => R [i] z p) := by
          ext i
          · exact h0
          · exact h1 i
        exact hsum.trans ((congrArg (lower p) he).trans
          ((map_add _ _ _).trans (hval.trans (congrArg₂ (· + ·) hx hz)).symm))
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [hRead (c • x),hRead x,Lp.coeFn_smul c (y x),
          hSmul c x [],ae_all_iff.2 (fun i : Fin 4 => hSmul c x [i])] with p hc hx hval h0 h1
        change y (c • x) p = (c • y x) p
        have he : (R [] (c • x) p,fun i => R [i] (c • x) p) =
            c • (R [] x p,fun i => R [i] x p) := by
          ext i
          · exact h0
          · exact h1 i
        exact hc.trans ((congrArg (lower p) he).trans
          ((map_smul _ _ _).trans (hval.trans (congrArg (c • ·) hx)).symm)) }
  exact ⟨L.mkContinuous C hNorm,hRead⟩

run_cmd recordBoundary "SAME_POINTWISE_LINEAR_LOWER_EXPRESSION_CLOSES_IN_L2"
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_actual_closed_weighted_connection_difference_has_the_same_local_higher_jets :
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
  let μ := S.measure;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let d := Module.finrank ℝ ad;
    let F := EuclideanSpace ℝ (Fin d);
    let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
    let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
    let vol := (volume : Measure V);
    let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let Test := fun (B : Set V) (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
    let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
      ∀ v, Test B v →
        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
          -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
      let ec := originalComplementAdaptedChart G C.chart q₀;
      Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ openBox →
      (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
      let outer := Metric.ball x₀ R;
      let inner := Metric.ball x₀ r₂;
      let outerFlat := vol.restrict outer;
      let innerFlat := vol.restrict inner;
      let innerOff := (vol.comap (Subtype.val : Off → V)).restrict (Subtype.val ⁻¹' inner);
      let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
      let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
      let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Jet := fun p k => ASDDomains.JetSpace μ p k;
      let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
      ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
        let Ac := ASDAdjoint.addToConnection E Aref aRef;
        ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
        ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
        let ΔA := scalarNativeDeltaCore E J g Ac DA;
        let Δref := scalarNativeDeltaCore E J g Aref Dref;
        ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
          (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
        ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
          (L₀ Nref : X →L[ℝ] Y) (readY : Y → Tensor 0),
          (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
          (∀ y, Phys 0 0 (encY y) (readY y)) →
          let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
          let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
          (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
          (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
          ∃ (RX : List (Fin 4) → X →L[ℝ] Lp F 2 outerFlat)
            (RY : Y →L[ℝ] Lp F 2 innerFlat),
            (∀ x, Weak outer 2 (fun word => RX word x)) ∧
            (∀ (a : Core2) (θ : V → ad), ContDiffOn ℝ ∞ θ U →
              (∀ z : Off, θ z.val = C.fiberIsometry z (a.val.val (pc z) 0)) →
              ∀ word, word.length ≤ 2 →
                (fun x : V => RX word (coreIn a) x) =ᵐ[outerFlat] iter word (e ∘ θ)) ∧
            (∀ y : Y, (fun z : Off => RY y z.val) =ᵐ[innerOff]
              fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY y (pc z) 0))) ∧
            ∀ m : ℕ, m + 1 ≤ S.order → ∃ D > (0 : ℝ),
              ∀ (x : X) (u : List (Fin 4) → Lp F 2 outerFlat),
                Weak outer (m + 1) u → u [] = RX [] x →
                ∃ out : List (Fin 4) → Lp F 2 innerFlat,
                  Weak inner m out ∧ out [] = RY ((L₀-Nref) x) ∧
                  ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
                  ‖out (List.ofFn i)‖ ≤ D * (‖aH.val‖ + ‖aH.val‖^2) *
                    ∑ j : Fin (m + 2), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖ := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeightSmooth hWeightPos s C V U Off pc d F e dir δ iter
    vol openBox Test₀ Weak₀ w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hClosed hBox hTarget
    outer inner outerFlat innerFlat innerOff Tensor Sob Native Jet Phys Core2 A1 hA1 aH aRef hPhysA
    Ac Aactual hActual DA model ΔA Δref X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY
    coreIn physical hLCore hNCore
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have ho : IsOpen outer := Metric.isOpen_ball
  have hi : IsOpen inner := Metric.isOpen_ball
  have hr₂R : r₂ < R := hr₂₁.trans hr₁R
  have hio : inner ⊆ outer := Metric.ball_subset_ball hr₂R.le
  have hνμ : innerFlat ≤ outerFlat := Measure.restrict_mono hio le_rfl
  have hOuterClosed : closure outer ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hInnerClosed : closure inner ⊆ Metric.closedBall x₀ R :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂R.le)
  have hOuterCompact : IsCompact (closure outer) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hOuterClosed
  have hInnerCompact : IsCompact (closure inner) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hInnerClosed
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed

  obtain ⟨CX,hCX,RXraw,hRXBound,hRXCore,hRXWeak,_hRXZero,_hRXPhys⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 0 2 outer ho hOuterCompact (hOuterClosed.trans hClosedU)
      (fun z hz => hTarget z (hOuterClosed hz)) X hX
  obtain ⟨_CY,_hCY,RYraw,_hRYBound,_hRYCore,_hRYWeak,hRYZero,_hRYPhys⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 0 0 inner hi hInnerCompact (hInnerClosed.trans hClosedU)
      (fun z hz => hTarget z (hInnerClosed hz)) Y hY
  let iso := rankZeroIso d
  let coord : RankZeroColor d →L[ℝ] F := iso.toLinearIsometry.toContinuousLinearMap
  let RX (word : Word) : X →L[ℝ] Lp F 2 outerFlat := (coord.compLpL 2 outerFlat).comp (RXraw word)
  let RY : Y →L[ℝ] Lp F 2 innerFlat := (coord.compLpL 2 innerFlat).comp (RYraw [])
  have hWeakRX (x : X) : Weak₀ outer 2 (fun word => RX word x) := by
    have hWraw : Weak outer 2 (fun word => RXraw word x) := by
      intro word i hword v hv
      exact hRXWeak x word i hword v hv.1 hv.2.1 hv.2.2
    exact reindex_weak iso hWraw
  have hBoundRX (word : Word) (hw : word.length ≤ 2) (x : X) :
      ‖RX word x‖ ≤ CX * ‖x‖ :=
    (reindex_bound iso (RXraw word x)).trans (hRXBound word hw x)
  run_tac liftM (recordBoundary "ACTUAL_B1426_RANK_ZERO_CLM_READS")

  let curry : (V [×0]→L[ℝ] ad) ≃ₗᵢ[ℝ] ad := continuousMultilinearCurryFin0 ℝ V ad
  have hCoreVal (a : Core2) :
      (coreIn a).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a := by
    have h := hEncX (coreIn a)
    have he : encX (coreIn a) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a :=
      encX.apply_symm_apply _
    rw [he] at h
    exact h.symm
  have hCoreRX (a : Core2) (θ : V → ad) (ht : ContDiffOn ℝ ∞ θ U)
      (hLift : ∀ z : Off, θ z.val = C.fiberIsometry z (a.val.val (pc z) 0))
      (word : Word) (hw : word.length ≤ 2) :
      (fun x : V => RX word (coreIn a) x) =ᵐ[outerFlat] iter word (e ∘ θ) := by
    let uncurry : ad → (V [×0]→L[ℝ] ad) := fun a => curry.symm a
    let ψ : V → (V [×0]→L[ℝ] ad) := uncurry ∘ θ
    have hUncurry : IsBoundedLinearMap ℝ uncurry := by
      refine ⟨⟨?_,?_⟩,⟨1,zero_lt_one,?_⟩⟩
      · intro a b
        exact map_add curry.symm a b
      · intro c a
        exact map_smul curry.symm c a
      · intro a
        rw [one_mul]
        exact (curry.symm.norm_map a).le
    have hUncurrySmooth : ContDiff ℝ ∞ uncurry :=
      IsBoundedLinearMap.contDiff (n := ∞) hUncurry
    have hψ : ContDiffOn ℝ ∞ ψ U := hUncurrySmooth.comp_contDiffOn ht
    have hψval (x : V) (v : Fin 0 → V) : ψ x v = θ x :=
      continuousMultilinearCurryFin0_symm_apply_apply (θ x) v
    have hRead (z : Off) (v : Fin 0 → V) :
        ψ z.val v = C.fiberIsometry z
          (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
      rw [hψval,hLift z]
      congr 1
      exact congrArg (a.val.val (pc z)) (Subsingleton.elim _ _)
    let rawCoeff (y : V) : RankZeroColor d :=
      WithLp.toLp 2 (fun i : RankZeroIndex d => (e (ψ y (fun j => dir (i.1 j)))).ofLp i.2)
    have hRaw : (fun x : V => RXraw word (coreIn a) x) =ᵐ[outerFlat] word.foldr der rawCoeff :=
      hRXCore a (coreIn a) (hCoreVal a) ψ hψ hRead word hw
    have hCoeff : iso ∘ rawCoeff = e ∘ θ := by
      funext z
      change iso (WithLp.toLp 2 (fun i : RankZeroIndex d => (e (ψ z (fun j => dir (i.1 j)))).ofLp i.2)) =
        e (θ z)
      simp only [hψval]
      exact rankZeroIso_coeff d (fun i => (e (θ z)).ofLp i)
    have hJet : iso ∘ word.foldr der rawCoeff = iter word (e ∘ θ) := by
      rw [← ordered_iso, hCoeff]
    have hReindexed :
        (fun z : V => iso (RXraw word (coreIn a) z)) =ᵐ[outerFlat] iter word (e ∘ θ) := by
      filter_upwards [hRaw] with z hz
      exact (congrArg (fun v : RankZeroColor d => iso v) hz).trans (congrFun hJet z)
    exact (lp_comp_read iso (RXraw word (coreIn a))).trans hReindexed
  run_tac liftM (recordBoundary "SAME_ORIGINAL_CORE_RX_AND_ITS_LITERAL_COLOR_READ")

  let inc : Off → V := Subtype.val
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hOffInner : ∀ᵐ z ∂innerFlat, z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hi.measurableSet,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hClosedU (Metric.ball_subset_closedBall (hio hz)),hn⟩
  let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let physOff := ((vol.comap inc).withDensity
    (fun z : Off => ENNReal.ofReal (rho z.val))).restrict (inc ⁻¹' inner)
  have hDensity :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨hMapRaw,hACRaw⟩ := off_measure hOff.measurableSet hi.measurableSet hOffInner rho
    hDensity.1.continuous hDensity.2.1
  have hInnerOff : innerOff = innerFlat.comap inc := by
    change (vol.comap inc).restrict (inc ⁻¹' inner) = (vol.restrict inner).comap inc
    rw [hInc.comap_restrict]
  have hMap : MeasurePreserving inc innerOff innerFlat := hInnerOff ▸ hMapRaw
  have hAC : innerOff ≪ physOff := hInnerOff ▸ hACRaw
  let ChartPush (C' : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let Off' := ASDAdjoint.OffAxisSource (G := G) ν C'
    let inc' : Off' → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν C')
      ((vol.comap inc').withDensity (fun z : Off' => ENNReal.ofReal (rho z.val)))
      (μ.restrict (originalComplementAdaptedChart G C' q₀).target)
  obtain ⟨_,hMPmetric,_⟩ :=
    OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀
  have hMPm : ChartPush (S.metricData.normalCharts s) := hMPmetric
  have hMPc : ChartPush C.chart := (hGeom.atlasReduction.1 s).symm ▸ hMPm
  have hPQ : Measure.QuasiMeasurePreserving pc innerOff μ := by
    have hP : Measure.QuasiMeasurePreserving pc physOff (μ.restrict ec.target) :=
      hMPc.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous
    exact (hP.mono_left hAC).mono_right
      (Measure.restrict_le_self : μ.restrict ec.target ≤ μ).absolutelyContinuous
  have hRY (y : Y) : (fun z : Off => RY y z.val) =ᵐ[innerOff]
      fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY y (pc z) 0)) := by
    let T0 : Tensor 0 := fun q => (S.weight q)⁻¹ • readY y q
    let cRead (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 0) ad g q ASDDomains.coefficientBasis
    have hPhys := hPhysY y
    change
      (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) (readY y) q) =ᵐ[μ]
        (fun q => S.weight q • (encY y).val.ofLp 0 q) at hPhys
    have hRead : (fun q => cRead q (T0 q)) =ᵐ[μ] fun q => y.val.ofLp 0 q := by
      filter_upwards [hPhys] with q hq
      let v : RankZeroColor d := y.val.ofLp 0 q
      have hCP : cRead q (readY y q) =
          CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
            (fun _ => 1) (readY y) q := by
        dsimp only [cRead]
        rw [CFCMetricReadout.originalTensorReadout_full_value]
        simp [CovariantWeakSobolev.weightedTensor]
      have hv : (encY y).val.ofLp 0 q = v := by rw [hEncY y]
      have hc : cRead q (readY y q) = S.weight q • v := hCP.trans (hq.trans (congrArg (S.weight q • ·) hv))
      change cRead q ((S.weight q)⁻¹ • readY y q) = v
      rw [map_smul,hc]
      have hvCancel : (S.weight q)⁻¹ • (S.weight q • v) = v := by
        rw [smul_smul,inv_mul_cancel₀ (hWeightPos q).ne',one_smul]
      exact hvCancel
    let pull (z : Off) : RankZeroColor d := WithLp.toLp 2 fun i : RankZeroIndex d =>
      (e (C.fiberIsometry z (T0 (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2
    have hPull : (fun z : Off => RYraw [] y z.val) =ᵐ[physOff] pull :=
      hRYZero y T0 hRead
    have hLp := hMap.quasiMeasurePreserving.ae (lp_comp_read iso (RYraw [] y))
    filter_upwards [hLp,hAC.ae_eq hPull] with z hz hPhysical
    change RY y z.val = _
    have hz₀ : RY y z.val = iso (RYraw [] y z.val) := hz
    rw [hz₀,hPhysical]
    have hpull : pull z = WithLp.toLp 2 (fun l => (e (C.fiberIsometry z (T0 (pc z) 0))).ofLp l.2) := by
      apply PiLp.ext
      intro i
      change (e (C.fiberIsometry z (T0 (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2 = _
      rw [show (fun j : Fin 0 => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))) = 0 from
        Subsingleton.elim _ _]
    rw [hpull,rankZeroIso_coeff]
    change e (C.fiberIsometry z ((S.weight (pc z))⁻¹ • readY y (pc z) 0)) = _
    rw [hwRead z,map_smul]
  run_tac liftM (recordBoundary "SAME_RY_PHYSICAL_READ_AND_ORIGINAL_CORE_MEASURE_TRANSFER")
  obtain ⟨Bconn,gc,hCover,hMetric,hCoef⟩ :=
    OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients.the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients
      S hGeom hWeightSmooth s
  let gram (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
  let Γ (i j k : Fin 4) (x : V) := (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k
  let Ginv (i j : Fin 4) (x : V) := (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j
  let BF (i : Fin 4) (x : V) : F →L[ℝ] F :=
    e.toContinuousLinearMap.comp ((Bconn x (dir i) +
      ((w x)⁻¹ * fderiv ℝ w x (dir i)) • ContinuousLinearMap.id ℝ ad).comp e.symm.toContinuousLinearMap)
  obtain ⟨hG,hΓ,hBF,H,_hH,hAlpha⟩ := hCoef.2 w hw hwPos hwRead
  obtain ⟨α,hα,hαRead,hNativeLower⟩ := hAlpha aRef DA model
  obtain ⟨CA,hCA,applyA⟩ :=
    OriginalASDPhysicalConnectionIncrementsHaveTheSameFullAxisWeakJets.the_actual_four_physical_connection_increments_have_all_their_same_full_axis_weak_jets
      S hν hGeom hWeightPos s w hw hwRead q₀ x₀ R (hr₂.trans hr₂R) hClosedU hTarget
      S.order A1 hA1
  obtain ⟨aJets,hAWeak,hARead,hABound⟩ := applyA aH aRef hPhysA α hα hαRead
  run_tac liftM (recordBoundary "SAME_B1440_COEFFICIENTS_AND_B1439_CONNECTION_JETS")

  let αF (j : Fin 4) (p : V) : F := e (α j p)
  let low (p : V) : (F × (Fin 4 → F)) →ₗ[ℝ] F :=
    lowerLinear (fun i j => Ginv i j p) (fun i => BF i p) (fun i j k => Γ i j k p) H
      (fun i => αF i p) (fun i j => δ i (αF j) p)
  let mass (l : ℕ) (v : Word → Lp F 2 outerFlat) : ℝ :=
    ∑ k : Fin (l + 1), ∑ i : Fin k.val → Fin 4, ‖v (List.ofFn i)‖
  let aMass : ℝ := ∑ j : Fin 4, mass S.order (aJets j)
  let aBudget : ℝ := ∑ j : Fin 4, ∑ k : Fin (S.order + 1), ∑ _i : Fin k.val → Fin 4, CA
  have haMass : 0 ≤ aMass :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have haBudget : 0 ≤ aBudget :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCA.le
  have haLe : aMass ≤ aBudget * ‖aH.val‖ := by
    dsimp only [aMass,aBudget,mass]
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ =>
      hABound j n.val i (Nat.le_of_lt_succ n.isLt)
  have haQuad : aMass + aMass ^ 2 ≤
      (1 + aBudget + aBudget ^ 2) * (‖aH.val‖ + ‖aH.val‖ ^ 2) := by
    have h₂ := pow_le_pow_left₀ haMass haLe 2
    rw [mul_pow] at h₂
    have hM := add_le_add haLe h₂
    have h₁ : aBudget ≤ 1 + aBudget + aBudget ^ 2 := by nlinarith [sq_nonneg aBudget]
    have h₂' : aBudget ^ 2 ≤ 1 + aBudget + aBudget ^ 2 := by linarith
    exact hM.trans (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₂' (sq_nonneg _)))
  have hA0 (j : Fin 4) : (fun p : V => aJets j [] p) =ᵐ[innerFlat] αF j :=
    ((hARead j [] (Nat.zero_le _)).1).filter_mono (ae_mono hνμ)
  have hA1 (i j : Fin 4) : (fun p : V => aJets j [i] p) =ᵐ[innerFlat] δ i (αF j) :=
    ((hARead j [i] (by simpa only [List.length_singleton] using (show 1 ≤ S.order by omega))).1)
      |>.filter_mono (ae_mono hνμ)
  have hAllA0 : ∀ᵐ p ∂innerFlat, ∀ j, aJets j [] p = αF j p := ae_all_iff.2 hA0
  have hAllA1 : ∀ᵐ p ∂innerFlat, ∀ i j, aJets j [i] p = δ i (αF j) p :=
    ae_all_iff.2 fun i => ae_all_iff.2 (hA1 i)

  have hProduct (m : ℕ) (hm : m + 1 ≤ S.order) :
      ∃ Dm > (0 : ℝ), ∀ v : Word → Lp F 2 outerFlat, Weak₀ outer (m + 1) v →
        ∃ out : Word → Lp F 2 innerFlat, Weak₀ inner m out ∧
          ((fun p : V => out [] p) =ᵐ[innerFlat] fun p => low p (v [] p,fun i => v [i] p)) ∧
          ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
            ‖out (List.ofFn i)‖ ≤ Dm * (aMass + aMass ^ 2) * mass (m + 1) v := by
    obtain ⟨Dm,hDm,hMake⟩ :=
      recentered_hessian_product
        d U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hClosed hBox Ginv BF Γ hG hBF hΓ H S.order m hOrder hm
    refine ⟨Dm,hDm,?_⟩
    intro v hv
    obtain ⟨out,hOut,hRead,hBound⟩ := hMake aJets v hAWeak hv
    refine ⟨out,hOut,?_,hBound⟩
    have hZero : (fun p : V => out [] p) =ᵐ[innerFlat]
        fun p => lowerLinear (fun i j => Ginv i j p) (fun i => BF i p) (fun i j k => Γ i j k p) H
          (fun i => aJets i [] p) (fun i j => aJets j [i] p) (v [] p,fun i => v [i] p) := by
      simpa only [lowerLinear_value] using hRead
    refine hZero.trans ?_
    filter_upwards [hAllA0,hAllA1] with p hp hd
    change lowerLinear _ _ _ H (fun i => aJets i [] p) (fun i j => aJets j [i] p)
        (v [] p,fun i => v [i] p) = low p (v [] p,fun i => v [i] p)
    rw [show (fun i => aJets i [] p) = fun i => αF i p from funext hp,
        show (fun i j => aJets j [i] p) = fun i j => δ i (αF j) p from funext fun i => funext (hd i)]

  obtain ⟨D0,hD0,product0⟩ := hProduct 0 (by omega)
  let baseBudget : ℝ := ∑ k : Fin 2, ∑ _i : Fin k.val → Fin 4, CX
  have hBudget (x : X) : mass 1 (fun word => RX word x) ≤ baseBudget * ‖x‖ := by
    dsimp only [mass,baseBudget]
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      hBoundRX (List.ofFn i) (List.length_ofFn.trans_le (by omega)) x
  have hZeroCandidate (x : X) :
      ∃ y : Lp F 2 innerFlat, ((fun p => y p) =ᵐ[innerFlat]
        fun p => low p (RX [] x p,fun i => RX [i] x p)) ∧
        ‖y‖ ≤ (D0 * (aMass + aMass ^ 2) * baseBudget) * ‖x‖ := by
    have hv : Weak₀ outer 1 (fun word => RX word x) := by
      intro word i hw v hV
      exact hWeakRX x word i (by omega) v hV
    obtain ⟨out,_hW,hZero,hNorm⟩ := product0 (fun word => RX word x) hv
    refine ⟨out [],hZero,?_⟩
    have h0 : ‖out []‖ ≤ D0 * (aMass + aMass ^ 2) * mass 1 (fun word => RX word x) := by
      simpa only [List.ofFn_zero] using hNorm 0 (fun i => Fin.elim0 i) le_rfl
    have hcoef : 0 ≤ D0 * (aMass + aMass ^ 2) := mul_nonneg hD0.le (add_nonneg haMass (sq_nonneg _))
    exact h0.trans ((mul_le_mul_of_nonneg_left (hBudget x) hcoef).trans_eq (by ring))
  obtain ⟨P0,hP0⟩ := bounded_lower hνμ RX low _ hZeroCandidate
  run_tac liftM (recordBoundary "ACTUAL_ZERO_ORDER_EXPRESSION_IS_BOUNDED_LINEAR_ON_NATIVE_X")
  let closed : X →L[ℝ] Lp F 2 innerFlat := RY.comp (L₀ - Nref)
  have hOnCore (a : Core2) : P0 (coreIn a) = closed (coreIn a) := by
    obtain ⟨lift,hLift,hLiftVal,_⟩ := a.property s
    let θ : V → ad := curry ∘ lift
    have hθ : ContDiffOn ℝ ∞ θ U :=
      curry.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hLift
    have hθVal (z : Off) : θ z.val = C.fiberIsometry z (a.val.val (pc z) 0) := by
      change lift z.val 0 = _
      rw [hLiftVal z 0]
      congr 1
      exact congrArg (a.val.val (pc z)) (Subsingleton.elim _ _)
    have h0 : (fun p : V => RX [] (coreIn a) p) =ᵐ[innerFlat] e ∘ θ :=
      (hCoreRX a θ hθ hθVal [] (by decide)).filter_mono (ae_mono hνμ)
    have h1 (i : Fin 4) : (fun p : V => RX [i] (coreIn a) p) =ᵐ[innerFlat] δ i (e ∘ θ) :=
      (hCoreRX a θ hθ hθVal [i] (by simp)).filter_mono (ae_mono hνμ)
    have hAll : ∀ᵐ p ∂innerFlat, ∀ i, RX [i] (coreIn a) p = δ i (e ∘ θ) p := ae_all_iff.2 h1
    have hOut : closed (coreIn a) = RY (L₀ (coreIn a)) - RY (Nref (coreIn a)) := by
      change RY ((L₀ - Nref) (coreIn a)) = _
      rw [sub_apply,map_sub]
    apply Lp.ext
    apply (congrArg (fun m : Measure V =>
      (fun p => P0 (coreIn a) p) =ᵐ[m] (fun p => closed (coreIn a) p)) hMap.map_eq).mp
    apply hInc.ae_map_iff.mpr
    filter_upwards [hMap.quasiMeasurePreserving.ae (hP0 (coreIn a)),
      hMap.quasiMeasurePreserving.ae h0, hMap.quasiMeasurePreserving.ae hAll,
      hRY (L₀ (coreIn a)), hRY (Nref (coreIn a)),
      hPQ.ae (hLCore a), hPQ.ae (hNCore a),
      hMap.quasiMeasurePreserving.ae (Lp.coeFn_sub (RY (L₀ (coreIn a))) (RY (Nref (coreIn a))))] with
      z hLower hRead0 hRead1 hYl hYr hLl hLr hSub
    change P0 (coreIn a) z.val = closed (coreIn a) z.val
    have hYvalue : closed (coreIn a) z.val =
        e (C.fiberIsometry z ((S.weight (pc z))⁻¹ •
          (ΔA (physical a) (pc z) 0 - Δref (physical a) (pc z) 0))) := by
      rw [hOut]
      change (RY (L₀ (coreIn a)) - RY (Nref (coreIn a))) z.val = _
      have hSubAt : (RY (L₀ (coreIn a)) - RY (Nref (coreIn a))) z.val =
          RY (L₀ (coreIn a)) z.val - RY (Nref (coreIn a)) z.val := hSub
      calc
        _ = RY (L₀ (coreIn a)) z.val - RY (Nref (coreIn a)) z.val := hSubAt
        _ = e ((w z.val)⁻¹ • C.fiberIsometry z (readY (L₀ (coreIn a)) (pc z) 0)) -
            e ((w z.val)⁻¹ • C.fiberIsometry z (readY (Nref (coreIn a)) (pc z) 0)) :=
          congrArg₂ (· - ·) hYl hYr
        _ = _ := by
          rw [hLl,hLr,hwRead z]
          simp only [smul_sub,map_sub,map_smul]
    have hExactValue : e (C.fiberIsometry z ((S.weight (pc z))⁻¹ •
        (ΔA (physical a) (pc z) 0 - Δref (physical a) (pc z) 0))) =
        low z.val ((e ∘ θ) z.val,fun i => δ i (e ∘ θ) z.val) := by
      dsimp only [low]
      rw [lowerLinear_value]
      exact hNativeLower a.val.val a.val.property.1 θ hθ hθVal z
    calc
      P0 (coreIn a) z.val = low z.val (RX [] (coreIn a) z.val,fun i => RX [i] (coreIn a) z.val) := hLower
      _ = low z.val ((e ∘ θ) z.val,fun i => δ i (e ∘ θ) z.val) :=
        congrArg (low z.val) (Prod.ext hRead0 (funext hRead1))
      _ = closed (coreIn a) z.val := hExactValue.symm.trans hYvalue.symm
  run_tac liftM (recordBoundary "ACTUAL_CORE_WEIGHTED_DELTA_DIFFERENCE_MATCHES_THE_SAME_CLOSED_VALUE")
  have hDense : DenseRange coreIn :=
    dense_original_core coreIn (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2)
      hCoreVal hX
  run_tac liftM (recordBoundary "SAME_ORIGINAL_CORE_IS_DENSE")
  have hEqual : (P0 : X → Lp F 2 innerFlat) = closed :=
    hDense.equalizer P0.continuous closed.continuous (funext hOnCore)
  have hClosedRead (x : X) :
      (fun p : V => closed x p) =ᵐ[innerFlat] fun p => low p (RX [] x p,fun i => RX [i] x p) :=
    congrArg (fun M : X → Lp F 2 innerFlat =>
      (fun p : V => M x p) =ᵐ[innerFlat] fun p => low p (RX [] x p,fun i => RX [i] x p)) hEqual
      |>.mp (hP0 x)
  run_tac liftM (recordBoundary "SAME_NATIVE_CLOSED_OPERATOR_ON_ALL_X")
  obtain ⟨restrictSame,_hC,hS,_hRWeak,hUniq⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      d outer outer ho ho Subset.rfl
  have hId (f : Lp F 2 outerFlat) : restrictSame f = f := Lp.ext (hS f)
  refine ⟨RX,RY,hWeakRX,hCoreRX,hRY,?_⟩
  intro m hm
  obtain ⟨Dm,hDm,hApply⟩ := hProduct m hm
  let D := Dm * (1 + aBudget + aBudget ^ 2)
  have hD : 0 < D := mul_pos hDm
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one haBudget) (sq_nonneg _))
  refine ⟨D,hD,?_⟩
  intro x u hu hU0
  have hSameFirst (i : Fin 4) : u [i] = RX [i] x := by
    have hzero : restrictSame (u []) = RX [] x := (hId _).trans hU0
    have hSame := hUniq (m + 1) 2 u (fun w => RX w x) hu (hWeakRX x) hzero
      [i] (by simp) (by simp)
    exact (hId _).symm.trans hSame
  run_tac liftM (recordBoundary "SAME_FIRST_SLOTS_FOR_EVERY_HIGHER_INPUT")
  obtain ⟨out,hOut,hLow,hOutNorm⟩ := hApply u hu
  have hTrue (p : V) : low p (u [] p,fun i => u [i] p) =
      low p (RX [] x p,fun i => RX [i] x p) := by
    apply congrArg (low p)
    exact Prod.ext (congrArg (fun b : Lp F 2 outerFlat => b p) hU0)
      (funext fun i => congrArg (fun b : Lp F 2 outerFlat => b p) (hSameFirst i))
  have hOutEq : out [] = RY ((L₀ - Nref) x) :=
    Lp.ext ((hLow.trans (Eventually.of_forall hTrue)).trans (hClosedRead x).symm)
  refine ⟨out,hOut,hOutEq,?_⟩
  intro k i hk
  have hMass : 0 ≤ mass (m+1) u :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (hOutNorm k i hk).trans ?_
  calc
    Dm * (aMass + aMass ^ 2) * mass (m+1) u
      ≤ Dm * ((1 + aBudget + aBudget ^ 2) * (‖aH.val‖ + ‖aH.val‖ ^ 2)) * mass (m+1) u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haQuad hDm.le) hMass
    _ = D * (‖aH.val‖ + ‖aH.val‖ ^ 2) * mass (m+1) u := by dsimp only [D]; ring

run_cmd recordBoundary "SOURCE_EOF"

end ClosedPhysicalDifference

namespace CartanPhysicalDifference

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1530_CartanPhysicalDifference:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f63b92b0c3c0_B1453_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem massEstimate {m t K D : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hle : m ≤ K * t) :
    D * (m + m ^ 2) ≤ (D * (K + K ^ 2)) * (t + t ^ 2) := by
  have hsq : m ^ 2 ≤ (K * t) ^ 2 := pow_le_pow_left₀ hm hle _
  have hcross : 0 ≤ K * t ^ 2 + K ^ 2 * t :=
    add_nonneg (mul_nonneg hK (sq_nonneg t)) (mul_nonneg (sq_nonneg K) ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add hle hsq) hD).trans
  calc
    D * (K * t + (K * t) ^ 2) ≤
        D * (K * t + (K * t) ^ 2 + (K * t ^ 2 + K ^ 2 * t)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcross) hD
    _ = _ := by ring

private theorem pull_restricted_ae {V : Type} [MeasurableSpace V]
    {O B : Set V} (hO : MeasurableSet O) {μ : Measure V} {p : V → Prop}
    (hp : ∀ᵐ x ∂μ.restrict B, p x) :
    ∀ᵐ z : O ∂(μ.comap (Subtype.val : O → V)).restrict (Subtype.val ⁻¹' B), p z.val := by
  let inc : O → V := Subtype.val
  have hi := MeasurableEmbedding.subtype_coe hO
  have hmap : Measure.map inc ((μ.comap inc).restrict (inc ⁻¹' B)) ≤ μ.restrict B := by
    rw [← hi.comap_restrict, hi.map_comap]
    exact Measure.restrict_le_self
  exact hi.ae_map_iff.mp (hp.filter_mono (ae_mono hmap))

private def conjugateOperators {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (forward : A →L[ℝ] F) (backward : F →L[ℝ] A) :
    (A →L[ℝ] A) →L[ℝ] (F →L[ℝ] F) := by
  let pre : (A →L[ℝ] A) →L[ℝ] (F →L[ℝ] A) :=
    ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ F A A) backward
  let post : (F →L[ℝ] A) →L[ℝ] (F →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ F A F forward
  exact post.comp pre

run_cmd recordBoundary "BASIC_ESTIMATES_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_actual_cartan_column_difference_has_its_exact_normalized_high_weak_jet :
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
  let Aref := S.reference.val.val;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (f : V → F) x => fderiv ℝ f x (dir i);
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (m : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
          let innerBall := Metric.ball x₀ r₂;
          let innerFlat := vol.restrict innerBall;
          let flatOff := (vol.comap (Subtype.val : Off → V)).restrict (Subtype.val ⁻¹' innerBall);
          let Jet := ASDDomains.JetSpace S.measure 1 S.order;
          let Native := ASDDomains.SobolevJetSet E J S.atlas g S.measure Aref Dref 1 S.order;
          let Sob := ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 1 S.order;
          ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
          ∀ m : ℕ, m+1 ≤ S.order → ∃ D > (0 : ℝ),
            ∀ (aH : Sob) (aRef : ASDAdjoint.CovariantTensor E 1),
              ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref 1 S.order S.weight aH aRef →
              let Ac := ASDAdjoint.addToConnection E Aref aRef;
              ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
                let ΔA := scalarNativeDeltaCore E J g Ac DA;
                let Δref := scalarNativeDeltaCore E J g Aref Dref;
                ∃ out : List (Fin 4) → Lp F 2 innerFlat,
                  Weak innerBall m out ∧
                  (fun z : Off => out [] z.val) =ᵐ[flatOff] (fun z => e (C.fiberIsometry z
                    (((S.weight (pc z))⁻¹) • (ΔA cR (pc z) 0 - Δref cR (pc z) 0)))) ∧
                  ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
                    ‖out (List.ofFn i)‖ ≤ D * (‖aH.val‖ + ‖aH.val‖^2) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J Aref g Dref ad hν hGeom hOrder hWeight hWeightPos cyl em off
    region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ χ cR
  obtain ⟨_, _, _, _, _, hLift⟩ :=
    OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead.the_original_cutoff_cartan_and_its_weighted_normalization_lift_smoothly_on_the_same_cover
      S hGeom region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ
  obtain ⟨steps, _, hProfiles, hCut, _, _, _, hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region readTime hOpen hDisj hRegion hTime
  let Λ : Completion.Ambient disk → ℝ := steps false 2
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have hCutSupport : tsupport (fun q : P => Λ q.val) ⊆ region false :=
    (hCut false 2 hTwo).2.1
  have hΛRead (q : P) : Λ q.val = χ q := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,hzt,hVal⟩ := (hRegion false q).mp hq
      have hqVal : em false z = q.val := congrArg Subtype.val hVal
      have ht : readTime false q = z.2.val := hVal ▸ hTime false z hz hzt
      change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_left hq, ht, ← hqVal]
      exact (hProfiles false 2 hTwo).2.1 z
    · change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ p.val)
        (fun hs => hq (hCutSupport hs))
  have hPar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have hvec : ![CovariantSobolev.tangentFrame q i] =
        (fun _ : Fin 1 => CovariantSobolev.tangentFrame q i) := by
      funext j
      fin_cases j
      rfl
    exact (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q vs) hvec).trans ((hζ q hq).2 _)
  have hCR : CovariantSobolev.SmoothTensor ad cR := by
    have hs : CovariantSobolev.SmoothTensor ad (fun q : P => Λ q.val • ζ q) :=
      (hCartan ζ hζSmooth hPar).1
    rw [show (fun q : P => Λ q.val • ζ q) = cR by
      funext q
      change Λ q.val • ζ q = χ q • ζ q
      rw [hΛRead]] at hs
    exact hs
  let T : ASDAdjoint.CovariantTensor E 0 := fun q => (S.weight q)⁻¹ • cR q
  have hTSmooth : CovariantSobolev.SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E J (fun q => (S.weight q)⁻¹)
      (hWeight.inv₀ fun q => (hWeightPos q).ne') 0 cR hCR
  have hRecover : (fun q : P => S.weight q • T q) = cR := by
    funext q
    change S.weight q • (S.weight q)⁻¹ • cR q = cR q
    rw [smul_smul, mul_inv_cancel₀ (hWeightPos q).ne', one_smul]
  intro s C V U Off pc F e vol openBox dir δ Test Weak w hw hwPos hwRead
    q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hclose hBox hTarget innerBall innerFlat flatOff
    Jet Native Sob X hX m hm
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have hR : 0 < R := hr₂.trans (hr₂₁.trans hr₁R)
  have hCloseU : Metric.closedBall x₀ R ⊆ U := hclose
  obtain ⟨u, hu, _, _, _, _, hWeighted⟩ := hLift s
  obtain ⟨hθF, hθread⟩ := hWeighted w hw hwPos hwRead
  let θF : V → F := fun x => (w x)⁻¹ • u x
  let θ : V → ad := e.symm ∘ θF
  have hθ : ContDiffOn ℝ ∞ θ U :=
    e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hθF
  have hθnative (z : Off) : θ z.val = C.fiberIsometry z (T (pc z) 0) := by
    change e.symm (θF z.val) = _
    rw [show θF z.val = _ from hθread z, e.symm_apply_apply]
    rfl
  have hθeq : e ∘ θ = θF := funext fun _ => e.apply_symm_apply _
  obtain ⟨Bc, gc, hBc, _, _, hGeometry⟩ :=
    OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients.the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients
      S hGeom hWeight s
  obtain ⟨hInv, hΓ, _, H, _, hAlpha⟩ := hGeometry w hw hwPos hwRead
  let gram (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
  let ginv (i j : Fin 4) (x : V) := (@Inv.inv _ Matrix.inv (gram x)) i j
  let Γ (i j k : Fin 4) (x : V) := (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k
  let drift (i : Fin 4) (x : V) := (w x)⁻¹ * fderiv ℝ w x (dir i)
  let conj : (ad →L[ℝ] ad) →L[ℝ] (F →L[ℝ] F) :=
    conjugateOperators
      (LinearIsometry.toContinuousLinearMap e.toLinearIsometry)
      (LinearIsometry.toContinuousLinearMap e.symm.toLinearIsometry)
  let B0 (i : Fin 4) (x : V) := conj (Bc x (dir i))
  have hConjId : conj (ContinuousLinearMap.id ℝ ad) = ContinuousLinearMap.id ℝ F := by
    apply ContinuousLinearMap.ext
    intro v
    change e (e.symm v) = v
    exact e.apply_symm_apply v
  have hB0 (i : Fin 4) : ContDiffOn ℝ ∞ (B0 i) U :=
    conj.contDiff.comp_contDiffOn (hBc.1.clm_apply contDiffOn_const)
  have hDrift (i : Fin 4) : ContDiffOn ℝ ∞ (drift i) U :=
    (hw.inv fun x hx => (hwPos x hx).ne').mul
      ((hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  let outer := Metric.ball x₀ R
  let outerFlat := vol.restrict outer
  have hInnerOut : innerFlat ≤ outerFlat :=
    Measure.restrict_mono_set _ (Metric.ball_subset_ball (hr₂₁.le.trans hr₁R.le))
  let d := Module.finrank ℝ ad
  obtain ⟨uJet, hUread, hUweak, _⟩ :=
    OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets.every_smooth_field_on_the_original_full_cover_ball_has_its_own_ordered_L2_weak_jets
      d U x₀ R hU hR hCloseU u hu
  have hUW : Weak outer (m+1) uJet := by
    intro word i _ v hv
    exact hUweak word i v hv.1 hv.2.1 hv.2.2
  obtain ⟨Dweak, hDweak, hWeakApply⟩ :=
    recentered_cartan_product
      d U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hclose hBox ginv B0 Γ w drift
        hInv hB0 hΓ hw hDrift H u hu S.order m hOrder hm uJet hUW
        (hUread []) (fun i => hUread [i])
  obtain ⟨Dα, hDα, hαNorm⟩ :=
    OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets.the_normalized_four_actual_connection_increments_have_all_the_same_weak_jets
      S hν hGeom hWeightPos s w hw hwRead q₀ x₀ R hR hCloseU hTarget S.order X hX
  let Kbound := 1 + ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ i : Fin n.val → Fin 4, Dα
  have hKsum : 0 ≤ ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ i : Fin n.val → Fin 4, Dα :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => hDα.le
  have hK : 0 < Kbound := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hKsum)
  refine ⟨Dweak * (Kbound + Kbound^2),
    mul_pos hDweak (add_pos_of_pos_of_nonneg hK (sq_nonneg _)), ?_⟩
  intro aH aRef hPhysical Ac DA model ΔA Δref
  obtain ⟨α, hα, hαread, hNative⟩ := hAlpha aRef DA model
  obtain ⟨aJet, hAzWeak, hAzRead, hAzBound⟩ :=
    hαNorm aH aRef hPhysical α hα hαread
  obtain ⟨out, hOutWeak, hOutZero, hOutBound⟩ := hWeakApply aJet hAzWeak
  let αF (i : Fin 4) : V → F := e ∘ α i
  let aN (i : Fin 4) (x : V) := (w x)⁻¹ • αF i x
  have hANsm (i : Fin 4) : ContDiffOn ℝ ∞ (aN i) Off :=
    ((hw.inv fun x hx => (hwPos x hx).ne').mono (fun _ hz => hz.1)).smul
      (e.toContinuousLinearMap.contDiff.comp_contDiffOn (hα i))
  let val (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F) (x : V) : F :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
      (H (a i) (δ j u x) + H (a j) (δ i u x) + H (da i j) (u x) +
        (drift i x) • H (a j) (u x) + B0 i x (H (a j) (u x)) +
        H (a i) (B0 j x (u x)) + (w x) • H (a i) (H (a j) (u x)) -
        ∑ k : Fin 4, (Γ i j k x) • H (a k) (u x)))
  let normVal := fun x => val (fun i => aN i x) (fun i j => δ i (aN j) x) x
  have hTermEq (z : Off) : e (C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • (ΔA cR (pc z) 0 - Δref cR (pc z) 0))) = normVal z.val := by
    let x : V := z.val
    have hx : x ∈ U := z.property.1
    have hZero : w x ≠ 0 := (hwPos x hx).ne'
    have hwd := hw.differentiableOn (by simp) x hx |>.differentiableAt (hU.mem_nhds hx)
    have hud := hu.differentiableOn (by simp) x hx |>.differentiableAt (hU.mem_nhds hx)
    have had (i : Fin 4) := (hANsm i).differentiableOn (by simp) x z.property
      |>.differentiableAt (hOff.mem_nhds z.property)
    have hαGerm (i : Fin 4) : αF i =ᶠ[𝓝 x] fun y => w y • aN i y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change αF i y = w y • ((w y)⁻¹ • αF i y)
      rw [smul_smul, mul_inv_cancel₀ (hwPos y hy).ne', one_smul]
    have hαval (i : Fin 4) : αF i x = w x • aN i x := (hαGerm i).eq_of_nhds
    have hαder (i j : Fin 4) : δ i (αF j) x = δ i (fun y => w y • aN j y) x :=
      congrArg (fun L : V →L[ℝ] F => L (dir i)) (hαGerm j).fderiv_eq
    have hBF (i : Fin 4) :
        e.toContinuousLinearMap.comp
          ((Bc x (dir i) + drift i x • ContinuousLinearMap.id ℝ ad).comp
            e.symm.toContinuousLinearMap) =
        B0 i x + drift i x • ContinuousLinearMap.id ℝ F := by
      change conj (Bc x (dir i) + drift i x • ContinuousLinearMap.id ℝ ad) = _
      rw [map_add, map_smul, hConjId]
    have hCoord := hNative T hTSmooth θ hθ hθnative z
    have hCancel :=
      (OriginalASDWeightedHessianDifferenceCancelsReciprocalCartanGrowth.the_cartan_hessian_difference_uses_the_same_normalized_connection_and_no_inverse_weight
        d x w aN u hZero hwd had hud H (fun i => B0 i x) (fun i j k => Γ i j k x)
        (fun i j => ginv i j x)).2
    change
      e (C.fiberIsometry z (((S.weight (pc z))⁻¹) •
        (ΔA (fun q => S.weight q • T q) (pc z) 0 -
          Δref (fun q => S.weight q • T q) (pc z) 0))) =
        -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
          (H (αF i x) (δ j (e ∘ θ) x) + H (αF j x) (δ i (e ∘ θ) x) +
            H (δ i (αF j) x) ((e ∘ θ) x) +
            (e.toContinuousLinearMap.comp ((Bc x (dir i) +
              drift i x • ContinuousLinearMap.id ℝ ad).comp e.symm.toContinuousLinearMap))
                (H (αF j x) ((e ∘ θ) x)) +
            H (αF i x) ((e.toContinuousLinearMap.comp ((Bc x (dir j) +
              drift j x • ContinuousLinearMap.id ℝ ad).comp e.symm.toContinuousLinearMap))
                ((e ∘ θ) x)) +
            H (αF i x) (H (αF j x) ((e ∘ θ) x)) -
            ∑ k : Fin 4, (Γ i j k x) • H (αF k x) ((e ∘ θ) x))) at hCoord
    rw [hRecover] at hCoord
    rw [hCoord]
    simp only [hθeq, hBF, hαval, hαder]
    exact hCancel
  have hA0 : ∀ᵐ x ∂outerFlat, ∀ i, aJet i [] x = aN i x :=
    ae_all_iff.2 fun i => (hAzRead i [] (Nat.zero_le _)).1
  have hA1 : ∀ᵐ x ∂outerFlat, ∀ i j, aJet j [i] x = δ i (aN j) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hAzRead j [i] (by simpa using hOrder.trans' (by decide : 1 ≤ 4))).1
  have hOutRead : ∀ᵐ x ∂innerFlat, out [] x = normVal x := by
    filter_upwards [hOutZero, hA0.filter_mono (ae_mono hInnerOut),
      hA1.filter_mono (ae_mono hInnerOut)] with x hx h0 h1
    change out [] x = val (fun i => aJet i [] x) (fun i j => aJet j [i] x) x at hx
    have heq0 : (fun i => aJet i [] x) = (fun i => aN i x) := funext h0
    have heq1 : (fun i j => aJet j [i] x) = (fun i j => δ i (aN j) x) :=
      funext (fun i => funext (h1 i))
    exact hx.trans (congrArg₂ (fun a da => val a da x) heq0 heq1)
  have hOutOff : ∀ᵐ z : Off ∂flatOff, out [] z.val = normVal z.val :=
    pull_restricted_ae hOff.measurableSet hOutRead
  refine ⟨out, hOutWeak, ?_, ?_⟩
  · filter_upwards [hOutOff] with z hz
    exact hz.trans (hTermEq z).symm
  · intro k i hk
    let massA := ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4,
      ‖aJet j (List.ofFn f)‖
    have hmass : 0 ≤ massA :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun f _ => norm_nonneg _
    have hUpper : massA ≤ Kbound * ‖aH.val‖ := calc
      _ ≤ ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4, Dα * ‖aH.val‖ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n _ =>
          Finset.sum_le_sum fun f _ => hAzBound j n.val f (Nat.le_of_lt_succ n.isLt)
      _ = (∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4, Dα) * ‖aH.val‖ := by
        simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    exact (hOutBound k i hk).trans
      (massEstimate hmass (norm_nonneg _) hK.le hDweak.le hUpper)

run_cmd recordBoundary "EXACT_HIGH_JET_ASSEMBLED"
run_cmd recordBoundary "SOURCE_EOF"

end CartanPhysicalDifference

run_cmd recordWindowBoundary "PHYSICAL_COEFFICIENTS_SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients
