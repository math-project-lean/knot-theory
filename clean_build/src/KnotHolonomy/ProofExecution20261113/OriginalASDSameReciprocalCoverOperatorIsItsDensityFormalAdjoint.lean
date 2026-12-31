import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDSecondOrderChartHasItsExactDensityGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1287:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b66a115c07f1_B1287_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped ENNReal Pointwise

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1
private abbrev Deck := (X4 ≃ₗᵢ[ℝ] X4) × (Ad ≃ₗᵢ[ℝ] Ad)

private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem gram_inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (@Inv.inv Mat4 Matrix.inv (G x)) i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

private theorem local_operator_germ (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) {f g : X4 → Ad} {x : X4} (hfg : f =ᶠ[𝓝 x] g) :
    localOperator gram lower zero f x = localOperator gram lower zero g x := by
  have h₂ (j : Fin 4) : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (axis j)) := hfg.fderiv.fun_comp (fun L => L (axis j))
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : X4 →L[ℝ] Ad => (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (axis i))
      (h₂ j).fderiv_eq
  unfold localOperator
  rw [hPrincipal, hfg.fderiv_eq, hfg.eq_of_nhds]


private abbrev smoothTest (O : Set X4) (f : X4 → Ad) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

private theorem support_by_vanishing {F : Type*} [Zero F] {K : Set X4} (hK : IsClosed K)
    {f : X4 → F} (hz : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  exact hx (hz x h)

private theorem supported_scalar_smooth {U O : Set X4} (hU : IsOpen U) (hOU : O ⊆ U)
    {r : X4 → ℝ} (hr : ContDiffOn ℝ ∞ r U) {f : X4 → Ad} (hf : smoothTest O f) :
    smoothTest O (fun x => r x • f x) := by
  have hSupport : tsupport (fun x => r x • f x) ⊆ tsupport f :=
    support_by_vanishing (isClosed_tsupport f) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  refine ⟨?_,hf.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport,hSupport.trans hf.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((hr x hx).contDiffAt (hU.mem_nhds hx)).smul hf.1.contDiffAt
  · have hZero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hOU (hf.2.2 h)))
    apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
    filter_upwards [hZero] with y hy
    change f y = 0 at hy
    rw [hy,smul_zero]

private theorem smooth_bump_inside {O : Set X4} (hO : IsOpen O) {x : X4} (hx : x ∈ O) :
    ∃ χ : ContDiffBump x, tsupport (χ : X4 → ℝ) ⊆ O := by
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hO x hx
  let χ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  use χ
  rw [χ.tsupport_eq]
  exact (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hBall

private theorem smooth_bump_masks_test {O : Set X4} {x : X4} (χ : ContDiffBump x)
    (hχ : tsupport (χ : X4 → ℝ) ⊆ O) {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) :
    smoothTest O (fun y => χ y • f y) ∧ (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
  have hs : tsupport (fun y => χ y • f y) ⊆ tsupport (χ : X4 → ℝ) :=
    support_by_vanishing (isClosed_tsupport (χ : X4 → ℝ)) fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  refine ⟨⟨χ.contDiff.smul hf,χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hχ⟩,?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y = (1 : ℝ) at hy
  rw [hy, one_smul]

private abbrev formalFlat (a : Fin 4 → Fin 4 → X4 → ℝ)
    (b : Fin 4 → X4 → EndAd) (c : X4 → EndAd) (v : X4 → Ad) (x : X4) :=
  -(∑ j : Fin 4, ∑ i : Fin 4,
    fderiv ℝ (fun y => fderiv ℝ (fun z => a i j z • v z) y (axis i)) x (axis j)) -
  (∑ i : Fin 4, fderiv ℝ (fun y => (b i y).adjoint (v y)) x (axis i)) +
    (c x).adjoint (v x)

private theorem formalFlat_germ (a : Fin 4 → Fin 4 → X4 → ℝ)
    (b : Fin 4 → X4 → EndAd) (c : X4 → EndAd)
    {v w : X4 → Ad} {x : X4} (h : v =ᶠ[𝓝 x] w) :
    formalFlat a b c v x = formalFlat a b c w x := by
  have hp :
      (∑ j : Fin 4, ∑ i : Fin 4,
        fderiv ℝ (fun y => fderiv ℝ (fun z => a i j z • v z) y (axis i)) x (axis j)) =
      ∑ j : Fin 4, ∑ i : Fin 4,
        fderiv ℝ (fun y => fderiv ℝ (fun z => a i j z • w z) y (axis i)) x (axis j) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have hm : (fun z => a i j z • v z) =ᶠ[𝓝 x] fun z => a i j z • w z :=
      h.mono fun z hz => congrArg (fun v : Ad => a i j z • v) hz
    have hd : (fun y => fderiv ℝ (fun z => a i j z • v z) y (axis i)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (fun z => a i j z • w z) y (axis i) :=
      hm.fderiv.fun_comp (fun A => A (axis i))
    exact congrArg (fun A : X4 →L[ℝ] Ad => A (axis j)) hd.fderiv_eq
  have hl :
      (∑ i : Fin 4, fderiv ℝ (fun y => (b i y).adjoint (v y)) x (axis i)) =
      ∑ i : Fin 4, fderiv ℝ (fun y => (b i y).adjoint (w y)) x (axis i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hm : (fun y => (b i y).adjoint (v y)) =ᶠ[𝓝 x]
        fun y => (b i y).adjoint (w y) := h.mono fun y hy => congrArg ((b i y).adjoint) hy
    exact congrArg (fun A : X4 →L[ℝ] Ad => A (axis i)) hm.fderiv_eq
  unfold formalFlat
  rw [hp,hl,h.eq_of_nhds]

run_cmd recordBoundary "LITERAL_INVERSE_GRAM_AND_BOTH_ADJOINT_GERM_TESTS_CHECKED"


private abbrev flatVol (O : Set X4) : Measure X4 := (volume : Measure X4).restrict O

private abbrev densityVol (rho : X4 → ℝ) (O : Set X4) : Measure X4 :=
  (flatVol O).withDensity fun x => ENNReal.ofReal (rho x)

private theorem density_pairing_exact {O : Set X4} (hO : IsOpen O)
    {rho : X4 → ℝ} (hρ : Continuous rho) (hρPos : ∀ x, 0 < rho x)
    {a b : X4 → ℝ} (he : ∀ x ∈ O, rho x * a x = b x) :
    (Integrable a (densityVol rho O) ↔ Integrable b (flatVol O)) ∧
      (∫ x, a x ∂densityVol rho O) = ∫ x, b x ∂flatVol O := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (rho x)) (flatVol O) :=
    hρ.measurable.ennreal_ofReal.aemeasurable
  have hFin : ∀ᵐ x ∂flatVol O, ENNReal.ofReal (rho x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hAE : (fun x => (ENNReal.ofReal (rho x)).toReal • a x) =ᵐ[flatVol O] b := by
    filter_upwards [ae_restrict_mem hO.measurableSet (μ := (volume : Measure X4))] with x hx
    rw [ENNReal.toReal_ofReal (hρPos x).le,smul_eq_mul]
    exact he x hx
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm hFin).trans (integrable_congr hAE),?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hFin]
  exact integral_congr_ae hAE

private theorem continuous_field_zero_from_smooth_real_pairings {O : Set X4}
    (hO : IsOpen O) {H : X4 → Ad} (hH : ContinuousOn H O)
    (hInt : ∀ f : X4 → Ad, smoothTest O f → (∫ x, inner ℝ (f x) (H x) ∂flatVol O) = 0) :
    EqOn H 0 O := by
  intro x hx
  change H x = 0
  by_contra hne
  let pair (y : X4) := inner ℝ (H x) (H y)
  have hp : ContinuousOn pair O := continuousOn_const.inner hH
  let D := O ∩ pair ⁻¹' Set.Ioi 0
  have hD : IsOpen D := hp.isOpen_inter_preimage hO isOpen_Ioi
  have hPos : 0 < pair x := real_inner_self_pos.mpr hne
  obtain ⟨χ,hχ⟩ := smooth_bump_inside hD (show x ∈ D from ⟨hx,hPos⟩)
  let f (y : X4) := χ y • H x
  have hf : smoothTest O f :=
    (smooth_bump_masks_test χ (hχ.trans inter_subset_left) (f := fun _ => H x) contDiff_const).1
  let p (y : X4) := inner ℝ (f y) (H y)
  have hOff (y : X4) (hy : y ∉ tsupport (χ : X4 → ℝ)) : p y = 0 := by
    simp only [p,f,image_eq_zero_of_notMem_tsupport hy,zero_smul,inner_zero_left]
  have hs : tsupport p ⊆ tsupport (χ : X4 → ℝ) :=
    support_by_vanishing (isClosed_tsupport (χ : X4 → ℝ)) hOff
  have hPCont : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ O
    · exact hf.1.continuous.continuousAt.inner ((hH y hy).continuousAt (hO.mem_nhds hy))
    · apply continuousAt_const.congr
      filter_upwards [(isClosed_tsupport (χ : X4 → ℝ)).isOpen_compl.mem_nhds
        (fun hy' => hy (hχ hy').1)] with z hz
      exact (hOff z hz).symm
  have hNonneg : 0 ≤ p := by
    intro y
    by_cases hy : y ∈ tsupport (χ : X4 → ℝ)
    · change 0 ≤ inner ℝ (χ y • H x) (H y)
      rw [real_inner_smul_left]
      exact mul_nonneg χ.nonneg ((hχ hy).2 : 0 < pair y).le
    · exact (hOff y hy).ge
  have hAt : p x ≠ 0 := by
    change inner ℝ (χ x • H x) (H x) ≠ 0
    have hOne : χ x = 1 := χ.eventuallyEq_one.eq_of_nhds
    rw [hOne,one_smul]
    exact hPos.ne'
  have hPositive : 0 < ∫ y, p y ∂(volume : Measure X4) :=
    hPCont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs) hNonneg hAt
  have hRest : (∫ y, p y ∂flatVol O) = ∫ y, p y ∂(volume : Measure X4) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hOff y (fun hz => hy (hχ hz).1)
  exact hPositive.ne' (hRest.symm.trans (hInt f hf))

run_cmd recordBoundary "EXACT_DENSITY_CHANGE_AND_CONTINUOUS_SMOOTH_TEST_SEPARATION_CHECKED"

private theorem compare_local_compact_green_partners {O D : Set X4}
    (hD : IsOpen D) (hDO : D ⊆ O)
    {rho : X4 → ℝ} (hρ : Continuous rho) (hρPos : ∀ x, 0 < rho x)
    {L : (X4 → Ad) → X4 → Ad} {v Q1 Q2 : X4 → Ad} (hv : smoothTest D v)
    (hQ1 : ContinuousOn Q1 D) (hQ2 : ContinuousOn Q2 D)
    (hFirst : ∀ f : X4 → Ad, smoothTest O f →
      Integrable (fun x => inner ℝ (L f x) (v x)) (densityVol rho O) ∧
      Integrable (fun x => inner ℝ (f x) (Q1 x)) (densityVol rho O) ∧
      (∫ x, inner ℝ (L f x) (v x) ∂densityVol rho O) =
        ∫ x, inner ℝ (f x) (Q1 x) ∂densityVol rho O)
    (hSecond : ∀ f : X4 → Ad, smoothTest D f →
      Integrable (fun x => inner ℝ (L f x) (v x)) (densityVol rho D) ∧
      Integrable (fun x => inner ℝ (f x) (Q2 x)) (densityVol rho D) ∧
      (∫ x, inner ℝ (L f x) (v x) ∂densityVol rho D) =
        ∫ x, inner ℝ (f x) (Q2 x) ∂densityVol rho D) :
    EqOn Q1 Q2 D := by
  let H (x : X4) := rho x • (Q1 x - Q2 x)
  have hH : ContinuousOn H D := hρ.continuousOn.smul (hQ1.sub hQ2)
  have hMeasure : (densityVol rho O).restrict D = densityVol rho D := by
    unfold densityVol flatVol
    rw [restrict_withDensity hD.measurableSet,Measure.restrict_restrict hD.measurableSet,
      Set.inter_eq_left.mpr hDO]
  have hAnn : EqOn H 0 D := by
    apply continuous_field_zero_from_smooth_real_pairings hD hH
    intro f hf
    have hBig := hFirst f ⟨hf.1,hf.2.1,hf.2.2.trans hDO⟩
    have hSmall := hSecond f hf
    have hRestL : (∫ x, inner ℝ (L f x) (v x) ∂densityVol rho D) =
        ∫ x, inner ℝ (L f x) (v x) ∂densityVol rho O := by
      rw [← hMeasure]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv.2.2 h)),inner_zero_right]
    have hRestR : (∫ x, inner ℝ (f x) (Q1 x) ∂densityVol rho D) =
        ∫ x, inner ℝ (f x) (Q1 x) ∂densityVol rho O := by
      rw [← hMeasure]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf.2.2 h)),inner_zero_left]
    have hI1 : Integrable (fun x => inner ℝ (f x) (Q1 x)) (densityVol rho D) :=
      hMeasure ▸ hBig.2.1.integrableOn
    have hEq : (∫ x, inner ℝ (f x) (Q1 x) ∂densityVol rho D) =
        ∫ x, inner ℝ (f x) (Q2 x) ∂densityVol rho D :=
      hRestR.trans (hBig.2.2.symm.trans (hRestL.symm.trans hSmall.2.2))
    have hRho₁ := density_pairing_exact hD hρ hρPos
      (a := fun x => inner ℝ (f x) (Q1 x)) (b := fun x => rho x * inner ℝ (f x) (Q1 x))
      (fun _ _ => rfl)
    have hRho₂ := density_pairing_exact hD hρ hρPos
      (a := fun x => inner ℝ (f x) (Q2 x)) (b := fun x => rho x * inner ℝ (f x) (Q2 x))
      (fun _ _ => rfl)
    have hDiff : (∫ x, inner ℝ (f x) (H x) ∂flatVol D) =
        (∫ x, rho x * inner ℝ (f x) (Q1 x) ∂flatVol D) -
          ∫ x, rho x * inner ℝ (f x) (Q2 x) ∂flatVol D := by
      simp only [H,real_inner_smul_right,inner_sub_right,mul_sub]
      exact integral_sub (hRho₁.1.mp hI1) (hRho₂.1.mp hSmall.2.1)
    rw [hDiff, ← hRho₁.2, ← hRho₂.2, hEq, sub_self]
  intro x hx
  have he : rho x • (Q1 x - Q2 x) = 0 := hAnn hx
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (hρPos x).ne')

run_cmd recordBoundary "EXACT_LOCAL_GREEN_PARTNERS_IDENTIFIED_BY_SAME_TESTS"


private abbrev primalFlat (a : Fin 4 → Fin 4 → X4 → ℝ)
    (b : Fin 4 → X4 → EndAd) (c : X4 → EndAd) (f : X4 → Ad) (x : X4) :=
  -(∑ i : Fin 4, ∑ j : Fin 4,
    (a i j x) • fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
  (∑ i : Fin 4, b i x (fderiv ℝ f x (axis i))) + c x (f x)

private abbrev densityAdjoint (rho : X4 → ℝ) (a : Fin 4 → Fin 4 → X4 → ℝ)
    (b : Fin 4 → X4 → EndAd) (c : X4 → EndAd) (v : X4 → Ad) (x : X4) :=
  (rho x)⁻¹ • formalFlat a b c (fun y => rho y • v y) x

private theorem same_density_formula_is_the_literal_flat_adjoint
    {O : Set X4} (hO : IsOpen O) (rho : X4 → ℝ)
    (a : Fin 4 → Fin 4 → X4 → ℝ) (b : Fin 4 → X4 → EndAd) (c : X4 → EndAd)
    (hρ : ContDiffOn ℝ ∞ rho O) (hρPos : ∀ x ∈ O, 0 < rho x)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) O) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) O)
    (hc : ContDiffOn ℝ ∞ c O)
    (f v : X4 → Ad) (hf : smoothTest O f) (hv : smoothTest O v) :
    ContinuousOn (densityAdjoint rho a b c v) O ∧
      tsupport (densityAdjoint rho a b c v) ⊆ tsupport v ∧
      Integrable (fun x => inner ℝ (primalFlat a b c f x) (v x)) (densityVol rho O) ∧
      Integrable (fun x => inner ℝ (f x) (densityAdjoint rho a b c v x)) (densityVol rho O) ∧
      (∫ x, inner ℝ (primalFlat a b c f x) (v x) ∂densityVol rho O) =
        ∫ x, inner ℝ (f x) (densityAdjoint rho a b c v x) ∂densityVol rho O := by
  let A (i j : Fin 4) (x : X4) := (rho x * a i j x) • v x
  let B (i : Fin 4) (x : X4) := rho x • (b i x).adjoint (v x)
  let C (x : X4) := rho x • (c x).adjoint (v x)
  let old (x : X4) := (rho x)⁻¹ •
    (-(∑ j : Fin 4, ∑ i : Fin 4,
      fderiv ℝ (fun y => fderiv ℝ (A i j) y (axis i)) x (axis j)) -
      (∑ i : Fin 4, fderiv ℝ (B i) x (axis i)) + C x)
  have hA (i j : Fin 4) : A i j = fun x => a i j x • (rho x • v x) := by
    funext x
    change (rho x * a i j x) • v x = a i j x • (rho x • v x)
    rw [smul_smul,mul_comm]
  have hB (i : Fin 4) : B i = fun x => (b i x).adjoint (rho x • v x) := by
    funext x
    change rho x • (b i x).adjoint (v x) = _
    rw [map_smul]
  have hC (x : X4) : C x = (c x).adjoint (rho x • v x) := by
    change rho x • (c x).adjoint (v x) = _
    rw [map_smul]
  have hOld : old = densityAdjoint rho a b c v := by
    funext x
    unfold old densityAdjoint formalFlat
    simp_rw [hA,hB,hC]
  obtain ⟨_,hCont,_,hSupport,hLeft,hRight,hGreen,_⟩ :=
    OriginalASDSecondOrderChartHasItsExactDensityGreenPairing.the_second_order_green_pairing_is_the_exact_density_formal_adjoint
      Ad O hO rho a b c hρ hρPos ha hb hc f v hf hv
  have hCont' : ContinuousOn old O := hCont
  have hSupport' : tsupport old ⊆ tsupport v := hSupport
  have hRight' : Integrable (fun x => inner ℝ (f x) (old x)) (densityVol rho O) := hRight
  have hGreen' : (∫ x, inner ℝ (primalFlat a b c f x) (v x) ∂densityVol rho O) =
      ∫ x, inner ℝ (f x) (old x) ∂densityVol rho O := hGreen
  rw [hOld] at hCont' hSupport' hRight' hGreen'
  exact ⟨hCont',hSupport',hLeft,hRight',hGreen'⟩

run_cmd recordBoundary "SAME_B1283_FORMULA_AND_LITERAL_FLAT_WEIGHTED_TEST_IDENTIFIED"


private theorem continuous_from_local_compact_support {O : Set X4} (hO : IsOpen O)
    {f : X4 → Ad} (hC : ContinuousOn f O) (hs : tsupport f ⊆ O) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ O
  · exact (hC x hx).continuousAt (hO.mem_nhds hx)
  · apply continuousAt_const.congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))] with y hy
    exact hy.symm

private theorem integrable_real_pair_of_l2 {μ : Measure X4}
    {f g : X4 → Ad} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
  rw [hfx,hgx]

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_reciprocal_green_test_has_the_actual_flat_formal_adjoint_formula :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d),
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
  let ad0 := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let V := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let End := ad →L[ℝ] ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
  let Nnative := fun (T : ASDAdjoint.CovariantTensor S.bundle 0) (p : P) =>
    ((S.weight p)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q) p 0;
  ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
    (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
    let IsActual := fun (h : Gamma) (j : ℤ) =>
      (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
      (∀ a : ad, h.val.2 a = C.isotropy j a);
    (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
    (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pcover := fun (theta : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ theta y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ theta x (d i))) + zero x (theta x);
      (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (theta : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ theta U →
        (∀ z : Z, theta z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : Z, Pcover theta z.val = C.fiberIsometry z (Nnative T (pc z))) →
      let act := fun (h : Gamma) (theta : V → ad) x => h.val.2 (theta (h.val.1.symm x));
      (∀ (f : V → ad), ContDiff ℝ ∞ f →
        ContDiffOn ℝ ∞ (Pcover f) U ∧ tsupport (Pcover f) ⊆ tsupport f ∧
        ∀ (h : Gamma) x, x ∈ U → Pcover (act h f) x = act h (Pcover f) x) ∧
      (∀ (weightLift : V → ℝ), ContDiffOn ℝ ∞ weightLift U →
        (∀ x ∈ U, 0 < weightLift x) →
        (∀ z : Z, weightLift z.val = S.weight (pc z)) →
        let Qstar := fun (v : V → ad) (x : V) =>
          (weightLift x)^2 • Pcover (fun y => ((weightLift y)⁻¹)^2 • v y) x;
        let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        ∀ (a : P), let ec := originalComplementAdaptedChart G C.chart a;
          (∀ z : Z, pc z ∈ ec.target →
          ∃ O : Set V, IsOpen O ∧ z.val ∈ O ∧ IsCompact (closure O) ∧ closure O ⊆ Z ∧
            (∀ y : Z, y.val ∈ closure O → pc y ∈ ec.target) ∧
            (∀ h k : Gamma, h ≠ k →
              Disjoint ((h.val.1 : V → V) '' closure O) ((k.val.1 : V → V) '' closure O)) ∧
            let phys := ((volume : Measure V).restrict O).withDensity (fun x => ENNReal.ofReal (rho x));
            let Test := fun (f : V → ad) => ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O;
            ∀ f v : V → ad, Test f → Test v →
              Integrable (fun x : V => inner ℝ (Pcover f x) (v x)) phys ∧
              Integrable (fun x : V => inner ℝ (f x) (Qstar v x)) phys ∧
              (∫ x : V, inner ℝ (Pcover f x) (v x) ∂phys) =
                ∫ x : V, inner ℝ (f x) (Qstar v x) ∂phys) ∧
          ∀ W : Set V, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            (∀ z : Z, z.val ∈ W → pc z ∈ ec.target) →
            let flat := (volume : Measure V).restrict W;
            let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x));
            let Test := fun (v : V → ad) =>
              ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
            let delta := fun (i : Fin 4) (v : V → ad) x => fderiv ℝ v x (d i);
            let aij := fun (i j : Fin 4) (x : V) => (@Inv.inv Mat Matrix.inv (gram x)) i j;
            let Qflat := fun (v : V → ad) (x : V) =>
              -(∑ j : Fin 4, ∑ i : Fin 4,
                delta j (delta i (fun y => (aij i j y) • v y)) x) -
              (∑ i : Fin 4, delta i (fun y => (lower i y).adjoint (v y)) x) +
              (zero x).adjoint (v x);
            (∀ v, Test v → ∀ x ∈ W, Qstar v x =
              (rho x)⁻¹ • Qflat (fun y => (rho y) • v y) x) ∧
            ∀ (u g : V → ad), MemLp u 2 phys → MemLp g 2 phys →
              MemLp u 2 flat ∧ MemLp g 2 flat ∧
              ((∀ v, Test v →
                  (∫ x : V, inner ℝ (u x) (Qstar v x) ∂phys) =
                    ∫ x : V, inner ℝ (g x) (v x) ∂phys) ↔
               (∀ v, Test v →
                  (∫ x : V, inner ℝ (u x) (Qflat v x) ∂flat) =
                    ∫ x : V, inner ℝ (g x) (v x) ∂flat)))
:= by
  classical
  intro K d ν omega S hGeom s
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc (z : Z) := ASDAdjoint.coverPoint ν C.chart z
  let phi := ASDGeometry.uniformizingMap G ν C.chart
  let Nnative (T : ASDAdjoint.CovariantTensor S.bundle 0) (q : P) :=
    ((S.weight q)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun y => S.weight y • T y) q 0
  dsimp only
  intro hAdj hTan hWeightNative hWeightPos Gamma _ hMaps hFromDeck hToDeck hFree
    gram lower zero hGram hGramPos hLower hZero hNative
  obtain ⟨hOperator,hReciprocal⟩ :=
    OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing.the_same_reciprocal_reference_operator_is_the_physical_green_partner_off_axis
      S hGeom s hAdj hTan hWeightNative hWeightPos Gamma hMaps hFromDeck hToDeck hFree
      gram lower zero hGram hGramPos hLower hZero hNative
  refine ⟨hOperator,?_⟩
  intro weightLift hWeightSmooth hLiftPos hWeightRead a
  have hLocal := hReciprocal weightLift hWeightSmooth hLiftPos hWeightRead a
  refine ⟨hLocal,?_⟩
  run_tac liftM (recordBoundary "SAME_B1286_PRIMAL_COVARIANCE_AND_LOCAL_GREEN_DATA")
  intro W hW hWC hWCU hTarget
  let L := localOperator gram lower zero
  let recip (v : X4 → Ad) (x : X4) :=
    (weightLift x)^2 • L (fun y => ((weightLift y)⁻¹)^2 • v y) x
  let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let aij (i j : Fin 4) (x : X4) := (@Inv.inv Mat4 Matrix.inv (gram x)) i j
  let Q := formalFlat aij lower zero
  let DAdj := densityAdjoint rho aij lower zero
  have hU : IsOpen U := C.uniformizing_open
  have hWU : W ⊆ U := subset_closure.trans hWCU
  obtain ⟨hRho,hRhoPos,_hRhoDeck,hRhoMeasures⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  have hAij (i j : Fin 4) : ContDiffOn ℝ ∞ (aij i j) U :=
    gram_inverse_entry_smooth (fun i j => (contDiffOn_pi.mp (contDiffOn_pi.mp hGram i)) j)
      (fun x hx => isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hGramPos x hx).isUnit)) i j
  have hInvWeight : ContDiffOn ℝ ∞ (fun x => ((weightLift x)⁻¹)^2) U :=
    (hWeightSmooth.inv (fun x hx => (hLiftPos x hx).ne')).pow 2
  have hRecipCont {O : Set X4} (hOU : O ⊆ U) {v : X4 → Ad} (hv : smoothTest O v) :
      ContinuousOn (recip v) U := by
    let v' := fun x => ((weightLift x)⁻¹)^2 • v x
    have hv' : smoothTest O v' := supported_scalar_smooth hU hOU hInvWeight hv
    have hL : ContDiffOn ℝ ∞ (L v') U := (hOperator v' hv'.1).1
    exact (hWeightSmooth.pow 2).continuousOn.smul hL.continuousOn
  have hFormalTest {O : Set X4} (hO : IsOpen O) (hOU : O ⊆ U)
      (f v : X4 → Ad) (hf : smoothTest O f) (hv : smoothTest O v) :
      ContinuousOn (DAdj v) O ∧ tsupport (DAdj v) ⊆ tsupport v ∧
      Integrable (fun x => inner ℝ (L f x) (v x)) (densityVol rho O) ∧
      Integrable (fun x => inner ℝ (f x) (DAdj v x)) (densityVol rho O) ∧
      (∫ x, inner ℝ (L f x) (v x) ∂densityVol rho O) =
        ∫ x, inner ℝ (f x) (DAdj v x) ∂densityVol rho O :=
    same_density_formula_is_the_literal_flat_adjoint hO rho aij lower zero
      hRho.contDiffOn (fun x _ => hRhoPos x) (fun i j => (hAij i j).mono hOU)
      (fun i => (hLower i).mono hOU) (hZero.mono hOU) f v hf hv
  have hOffAxis (v : X4 → Ad) (hv : smoothTest W v) (x : X4) (hxZ : x ∈ Z) (hxW : x ∈ W) :
      recip v x = DAdj v x := by
    let z : Z := ⟨x,hxZ⟩
    obtain ⟨O,hO,hxO,_,_,_,_,hGreen⟩ := hLocal z (hTarget z hxW)
    let D := O ∩ W
    have hD : IsOpen D := hO.inter hW
    have hxD : x ∈ D := ⟨hxO,hxW⟩
    have hDU : D ⊆ U := inter_subset_right.trans hWU
    obtain ⟨χ,hχ⟩ := smooth_bump_inside hD hxD
    let cut (y : X4) := χ y • v y
    have hCutData : smoothTest D cut ∧ cut =ᶠ[𝓝 x] v := smooth_bump_masks_test χ hχ hv.1
    have hCutO : smoothTest O cut :=
      ⟨hCutData.1.1,hCutData.1.2.1,hCutData.1.2.2.trans inter_subset_left⟩
    have hG1 (f : X4 → Ad) (hf : smoothTest O f) :
        Integrable (fun y => inner ℝ (L f y) (cut y)) (densityVol rho O) ∧
        Integrable (fun y => inner ℝ (f y) (recip cut y)) (densityVol rho O) ∧
        (∫ y, inner ℝ (L f y) (cut y) ∂densityVol rho O) =
          ∫ y, inner ℝ (f y) (recip cut y) ∂densityVol rho O :=
      hGreen f cut hf hCutO
    have hG2 (f : X4 → Ad) (hf : smoothTest D f) :
        Integrable (fun y => inner ℝ (L f y) (cut y)) (densityVol rho D) ∧
        Integrable (fun y => inner ℝ (f y) (DAdj cut y)) (densityVol rho D) ∧
        (∫ y, inner ℝ (L f y) (cut y) ∂densityVol rho D) =
          ∫ y, inner ℝ (f y) (DAdj cut y) ∂densityVol rho D :=
      (hFormalTest hD hDU f cut hf hCutData.1).2.2
    have hCompare := compare_local_compact_green_partners hD inter_subset_left
      hRho.continuous hRhoPos hCutData.1 ((hRecipCont hDU hCutData.1).mono hDU)
      (hFormalTest hD hDU cut cut hCutData.1 hCutData.1).1 hG1 hG2
    have hPrimalGerm :
        (fun y => ((weightLift y)⁻¹)^2 • cut y) =ᶠ[𝓝 x] fun y => ((weightLift y)⁻¹)^2 • v y :=
      hCutData.2.mono fun y hy => congrArg (fun h : Ad => ((weightLift y)⁻¹)^2 • h) hy
    have hRecipGerm : recip cut x = recip v x :=
      congrArg (fun v : Ad => (weightLift x)^2 • v)
        (local_operator_germ gram lower zero hPrimalGerm)
    have hρGerm : (fun y => rho y • cut y) =ᶠ[𝓝 x] fun y => rho y • v y :=
      hCutData.2.mono fun y hy => congrArg (fun h : Ad => rho y • h) hy
    have hFormalGerm : DAdj cut x = DAdj v x :=
      congrArg (fun v : Ad => (rho x)⁻¹ • v) (formalFlat_germ aij lower zero hρGerm)
    exact hRecipGerm.symm.trans ((hCompare hxD).trans hFormalGerm)
  have hEquality (v : X4 → Ad) (hv : smoothTest W v) : EqOn (recip v) (DAdj v) W := by
    apply Set.EqOn.of_subset_closure (s := Z ∩ W)
    · intro x hx
      exact hOffAxis v hv x hx.1 hx.2
    · exact (hRecipCont hWU hv).mono hWU
    · exact (hFormalTest hW hWU v v hv hv).1
    · exact inter_subset_right
    · intro x hx
      exact hW.closure_inter ⟨actual_full_source_subset_closure_off_axis ν C.chart (hWU hx),hx⟩
  run_tac liftM (recordBoundary "EXACT_SAME_RECIPROCAL_ADJOINT_ACROSS_THE_DELETED_AXIS")
  refine ⟨hEquality,?_⟩
  intro u g hu hg
  let flat := flatVol W
  let phys := densityVol rho W
  let identityDeck : Subgroup Deck := ⊥
  have hIdentity (h : identityDeck) : h.val = 1 := Subgroup.mem_bot.mp h.property
  letI : Subsingleton identityDeck :=
    ⟨fun x y => Subtype.ext ((hIdentity x).trans (hIdentity y).symm)⟩
  letI : Fintype identityDeck := Fintype.ofSubsingleton (1 : identityDeck)
  obtain ⟨identityDeckIndex,hIdentityIndex,_⟩ := hFromDeck (1 : Gamma)
  have hIdentityIsActual (h : identityDeck) :
      ∃ j : ℤ, ∀ x : X4, h.val.1 x = ASDAdjoint.deckCoordinates ν j x := by
    refine ⟨identityDeckIndex,?_⟩
    intro x
    rw [hIdentity h]
    exact hIdentityIndex x
  have hIdentityMaps (h : identityDeck) : MapsTo (h.val.1 : X4 → X4) W W := by
    intro x hx
    change h.val.1 x ∈ W
    rw [hIdentity h]
    exact hx
  obtain ⟨_,_,_,⟨lo,hi,hLo,hLoFinite,hHiFinite,hLowerDensity,hUpperDensity⟩,_⟩ :=
    hRhoMeasures identityDeck hIdentityIsActual W hW hWC hIdentityMaps
  have hL2Compare (f : X4 → Ad) : MemLp f 2 phys ↔ MemLp f 2 flat := by
    constructor
    · intro hf
      have hScale : MemLp f 2 (lo • flat) := hf.mono_measure hLowerDensity
      simpa only [smul_smul,ENNReal.inv_mul_cancel hLo.ne' hLoFinite,one_smul] using
        hScale.smul_measure (ENNReal.inv_ne_top.mpr hLo.ne')
    · intro hf
      exact (hf.smul_measure hHiFinite).mono_measure hUpperDensity
  have huFlat : MemLp u 2 flat := (hL2Compare u).mp hu
  have hgFlat : MemLp g 2 flat := (hL2Compare g).mp hg
  have hρScale (v : X4 → Ad) (hv : smoothTest W v) :
      smoothTest W (fun x => rho x • v x) :=
    supported_scalar_smooth hW Subset.rfl hRho.contDiffOn hv
  have hρInvScale (v : X4 → Ad) (hv : smoothTest W v) :
      smoothTest W (fun x => (rho x)⁻¹ • v x) :=
    supported_scalar_smooth hW Subset.rfl (hRho.inv (fun x => (hRhoPos x).ne')).contDiffOn hv
  have hQMem (v : X4 → Ad) (hv : smoothTest W v) : MemLp (Q v) 2 flat := by
    have hOne : densityAdjoint (fun _ => 1) aij lower zero v = Q v := by
      funext x
      simp only [Q,densityAdjoint,inv_one,one_smul]
    obtain ⟨hC,hs,_,_,_⟩ := same_density_formula_is_the_literal_flat_adjoint hW
      (fun _ => 1) aij lower zero contDiffOn_const (fun _ _ => zero_lt_one)
      (fun i j => (hAij i j).mono hWU) (fun i => (hLower i).mono hWU) (hZero.mono hWU)
      v v hv hv
    rw [hOne] at hC hs
    have hCont := continuous_from_local_compact_support hW hC (hs.trans hv.2.2)
    exact hCont.memLp_of_hasCompactSupport (hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs)
  run_tac liftM (recordBoundary "SAME_COMPACT_PHYSICAL_AND_FLAT_L2_AND_TEST_DOMAINS")
  refine ⟨huFlat,hgFlat,?_⟩
  have hChange (v : X4 → Ad) (hv : smoothTest W v) :
      (Integrable (fun x => inner ℝ (u x) (recip v x)) phys ∧
        (∫ x, inner ℝ (u x) (recip v x) ∂phys) =
          ∫ x, inner ℝ (u x) (Q (fun y => rho y • v y) x) ∂flat) ∧
      (Integrable (fun x => inner ℝ (g x) (v x)) phys ∧
        (∫ x, inner ℝ (g x) (v x) ∂phys) =
          ∫ x, inner ℝ (g x) (rho x • v x) ∂flat) := by
    let vr := fun x => rho x • v x
    have hvr : smoothTest W vr := hρScale v hv
    have he (x : X4) (hx : x ∈ W) :
        rho x * inner ℝ (u x) (recip v x) = inner ℝ (u x) (Q vr x) := by
      have hxEq : recip v x = (rho x)⁻¹ • Q vr x := hEquality v hv hx
      rw [hxEq,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (hRhoPos x).ne',one_mul]
    have hLeft := density_pairing_exact hW hRho.continuous hRhoPos he
    have hRight := density_pairing_exact hW hRho.continuous hRhoPos
      (a := fun x => inner ℝ (g x) (v x)) (b := fun x => inner ℝ (g x) (rho x • v x))
      (fun x _ => (real_inner_smul_right (g x) (v x) (rho x)).symm)
    exact ⟨⟨hLeft.1.mpr (integrable_real_pair_of_l2 huFlat (hQMem vr hvr)),hLeft.2⟩,
      ⟨hRight.1.mpr (integrable_real_pair_of_l2 hgFlat
        (hvr.1.continuous.memLp_of_hasCompactSupport hvr.2.1)),hRight.2⟩⟩
  constructor
  · intro hWeak v hv
    let vi := fun x => (rho x)⁻¹ • v x
    have hvi : smoothTest W vi := hρInvScale v hv
    have hInverse : (fun x => rho x • vi x) = v := by
      funext x
      change rho x • ((rho x)⁻¹ • v x) = v x
      rw [smul_smul,mul_inv_cancel₀ (hRhoPos x).ne',one_smul]
    have hFrom := hChange vi hvi
    have hConverted := hFrom.1.2.symm.trans ((hWeak vi hvi).trans hFrom.2.2)
    change (∫ x, inner ℝ (u x) (Q v x) ∂flat) = ∫ x, inner ℝ (g x) (v x) ∂flat
    rw [← hInverse]
    exact hConverted
  · intro hWeak v hv
    have hFrom := hChange v hv
    exact hFrom.1.2.trans ((hWeak (fun x => rho x • v x) (hρScale v hv)).trans hFrom.2.2.symm)

run_cmd recordBoundary "EXACT_RECIPROCAL_AND_FLAT_WEAK_EQUATIONS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint
