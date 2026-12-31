import KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Elementwise Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongRowsGiveTheActualPuncturedAdjointTestWithoutALift

/- A scalar product with a compactly supported test is smooth globally
as soon as it is smooth on a neighbourhood of the test support. We will
apply this to both the row fluxes and the source term. -/
private theorem local_scalar_test (U : Set V) (hU : IsOpen U)
    (ψ : V → C) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (φ : V → ℝ) (hd : ContDiffOn ℝ ∞ φ U)
    (hz : ∀ x, ψ x = 0 → φ x = 0) :
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ tsupport ψ := by
  have hsub : tsupport φ ⊆ tsupport ψ := by
    apply closure_mono
    intro x hx
    exact fun he => hx (hz x he)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub⟩
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hd.contDiffAt (hU.mem_nhds (hs (hsub hx)))
  · have h0 : ContDiffAt ℝ ∞ (0 : V → ℝ) x := contDiffAt_const
    exact h0.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

/- Integration against the constant one does not require the constant
itself to be integrable. Each of the three products in the integration
by parts formula has compact support. -/
private theorem directional_integral (φ : V → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : V) :
    Integrable (fun x => fderiv ℝ φ x v) (volume : Measure V) ∧
    (∫ x : V, fderiv ℝ φ x v) = 0 := by
  have hdir : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) :=
    (hd.fderiv_right (by simp)).clm_apply contDiff_const
  have hi : Integrable (fun x => fderiv ℝ φ x v) (volume : Measure V) :=
    hdir.continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hi₀ : Integrable φ (volume : Measure V) :=
    hd.continuous.integrable_of_hasCompactSupport hc
  have hz : Integrable (fun x => fderiv ℝ (fun _ : V => (1 : ℝ)) x v * φ x)
      (volume : Measure V) := by
    simp
  have h₁ : Integrable (fun x => (1 : ℝ) * fderiv ℝ φ x v) (volume : Measure V) := by
    simp only [one_mul]
    exact hi
  have h₂ : Integrable (fun x => (1 : ℝ) * φ x) (volume : Measure V) := by
    simp only [one_mul]
    exact hi₀
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : V => (1 : ℝ)) (g := φ) (μ := volume) (v := v)
    hz h₁ h₂ (fun _ _ => differentiableAt_const _)
    (fun x _ => hd.differentiable (by simp) x)
  exact ⟨hi, by simpa using he⟩

private theorem directional_on_window (O : Set V) (φ : V → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (v : V) :
    Integrable (fun x => fderiv ℝ φ x v) ((volume : Measure V).restrict O) ∧
    (∫ x in O, fderiv ℝ φ x v) = 0 := by
  obtain ⟨hi, he⟩ := directional_integral φ hd hc v
  refine ⟨hi.restrict, ?_⟩
  have hout : ∀ x, x ∉ O → fderiv ℝ φ x v = 0 := by
    intro x hx
    have h : x ∉ tsupport φ := fun ht => hx (hs ht)
    rw [fderiv_of_notMem_tsupport ℝ h]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact he

private def scalar_flux (T : V → End) (ψ u : V → C) (x : V) : ℝ :=
  ⟪T x (ψ x), spatialFiberFlip (u x)⟫_ℝ

private theorem scalar_flux_regular (U : Set V) (hU : IsOpen U)
    (T : V → End) (ψ u : V → C)
    (hT : ContDiffOn ℝ ∞ T U) (hu : ContDiffOn ℝ ∞ u U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    ContDiff ℝ ∞ (scalar_flux T ψ u) ∧
    HasCompactSupport (scalar_flux T ψ u) ∧
    tsupport (scalar_flux T ψ u) ⊆ tsupport ψ := by
  apply local_scalar_test U hU ψ hc hs
  · exact (hT.clm_apply hψ.contDiffOn).inner ℝ
      (spatialFiberFlip.contDiff.comp_contDiffOn hu)
  · intro x hx
    simp [scalar_flux, hx]

private theorem scalar_flux_derivative (T : V → End) (ψ u : V → C) (x v : V)
    (hT : DifferentiableAt ℝ T x) (hψ : DifferentiableAt ℝ ψ x)
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (scalar_flux T ψ u) x v =
      ⟪fderiv ℝ (fun y => T y (ψ y)) x v, spatialFiberFlip (u x)⟫_ℝ +
      ⟪T x (ψ x), spatialFiberFlip (fderiv ℝ u x v)⟫_ℝ := by
  have hp : DifferentiableAt ℝ (fun y => T y (ψ y)) x := hT.clm_apply hψ
  have hr : DifferentiableAt ℝ (spatialFiberFlip ∘ u) x :=
    spatialFiberFlip.differentiableAt.comp x hu
  have hdr : fderiv ℝ (spatialFiberFlip ∘ u) x =
      spatialFiberFlip.comp (fderiv ℝ u x) :=
    (spatialFiberFlip.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => ⟪T y (ψ y), (spatialFiberFlip ∘ u) y⟫_ℝ) x v = _
  rw [fderiv_inner_apply ℝ hp hr, hdr, add_comm]
  rfl

/- Only at points of the test support do we differentiate the unknown.
All other terms vanish by the support inclusions, without evaluating
any derivative of the unknown there. -/
private theorem identify_flux_sum
    (U : Set V) (hU : IsOpen U) (b : Fin 4 → V)
    (P : V → Fin 4 → End) (Q : V → End) (H ψ u : V → C)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) U)
    (hu : ContDiffOn ℝ ∞ u U) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ U)
    (hsφ : ∀ j, tsupport (scalar_flux (fun y => P y j) ψ u) ⊆ tsupport ψ)
    (he : ∀ x ∈ U,
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ)) :
    ∀ x : V,
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, fderiv ℝ (scalar_flux (fun y => P y j) ψ u) x (b j) := by
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have hmem := hU.mem_nhds (hs hx)
    have hdu := (hu.contDiffAt hmem).differentiableAt (by simp)
    rw [he x (hs hx)]
    apply Finset.sum_congr rfl
    intro j _
    have hdP := ((hP j).contDiffAt hmem).differentiableAt (by simp)
    exact (scalar_flux_derivative (fun y => P y j) ψ u x (b j) hdP
      (hψ.differentiable (by simp) x) hdu).symm
  · have hφ (j : Fin 4) :
        fderiv ℝ (scalar_flux (fun y => P y j) ψ u) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hx (hsφ j h))
    have h₀ := image_eq_zero_of_notMem_tsupport hx
    have h₁ := fderiv_of_notMem_tsupport ℝ hx
    simp [h₀, h₁, hφ]

private theorem integrate_flux_sum
    (O : Set V) (b : Fin 4 → V) (φ : Fin 4 → V → ℝ)
    (hd : ∀ j, ContDiff ℝ ∞ (φ j)) (hc : ∀ j, HasCompactSupport (φ j))
    (hs : ∀ j, tsupport (φ j) ⊆ O) :
    Integrable (fun x => ∑ j, fderiv ℝ (φ j) x (b j)) ((volume : Measure V).restrict O) ∧
    (∫ x in O, ∑ j, fderiv ℝ (φ j) x (b j)) = 0 := by
  let d : Fin 4 → V → ℝ := fun j x => fderiv ℝ (φ j) x (b j)
  have hj (j : Fin 4) :
      Integrable (d j) ((volume : Measure V).restrict O) ∧
      (∫ x in O, d j x) = 0 :=
    directional_on_window O (φ j) (hd j) (hc j) (hs j) (b j)
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      Integrable (d j) ((volume : Measure V).restrict O) := fun j _ => (hj j).1
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  change (∫ x in O, ∑ j, d j x) = 0
  rw [integral_finsetSum Finset.univ hi]
  exact Finset.sum_eq_zero fun j _ => (hj j).2

/- Integrability of the adjoint test itself follows from the pointwise
identity. This avoids any assumption on the size of u near the axis. -/
private theorem recover_test_integral (μ : Measure V) (g a d : V → ℝ)
    (he : ∀ x, g x - a x = d x)
    (ha : Integrable a μ) (hd : Integrable d μ)
    (hz : (∫ x, d x ∂μ) = 0) :
    Integrable g μ ∧ Integrable a μ ∧ (∫ x, g x ∂μ) = ∫ x, a x ∂μ := by
  have hg : g = fun x => d x + a x := by
    funext x
    exact sub_eq_iff_eq_add.mp (he x)
  rw [hg]
  refine ⟨hd.add ha, ha, ?_⟩
  rw [integral_add hd ha, hz, zero_add]

private theorem compact_test_identity
    (O U : Set V) (hU : IsOpen U) (hUO : U ⊆ O)
    (b : Fin 4 → V) (P : V → Fin 4 → End) (Q : V → End) (H ψ u : V → C)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) U)
    (hH : ContDiffOn ℝ ∞ H U) (hu : ContDiffOn ℝ ∞ u U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (he : ∀ x ∈ U,
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ)) :
    let μ := (volume : Measure V).restrict O
    let g := fun z : V => ⟪(∑ j, P z j (fderiv ℝ ψ z (b j))) + Q z (ψ z),
      spatialFiberFlip (u z)⟫_ℝ
    let a := fun z : V => ⟪ψ z, H z⟫_ℝ
    Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ := by
  let φ := fun j => scalar_flux (fun y => P y j) ψ u
  have hφ (j : Fin 4) :
      ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧ tsupport (φ j) ⊆ tsupport ψ :=
    scalar_flux_regular U hU (fun y => P y j) ψ u (hP j) hu hψ hc hs
  have hsub (j : Fin 4) : tsupport (φ j) ⊆ O :=
    (hφ j).2.2.trans (hs.trans hUO)
  obtain ⟨hd, hz⟩ := integrate_flux_sum O b φ
    (fun j => (hφ j).1) (fun j => (hφ j).2.1) hsub
  have hglobal := identify_flux_sum U hU b P Q H ψ u hP hu hψ hs
    (fun j => (hφ j).2.2) he
  let a := fun z : V => ⟪ψ z, H z⟫_ℝ
  have ha : ContDiffOn ℝ ∞ a U := hψ.contDiffOn.inner ℝ hH
  have ha₀ : ∀ z, ψ z = 0 → a z = 0 := by
    intro z hz'
    simp [a, hz']
  obtain ⟨ha', hac, _⟩ := local_scalar_test U hU ψ hc hs a ha ha₀
  have hai : Integrable a (volume : Measure V) :=
    ha'.continuous.integrable_of_hasCompactSupport hac
  exact recover_test_integral _ _ a _ hglobal hai.restrict hd hz

theorem the_selected_strong_rows_give_the_actual_punctured_adjoint_test_without_a_lift :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    ∀ (O Z : Set V) (u : V → C), IsOpen O → O ⊆ W → IsClosed Z →
      ContDiffOn ℝ ∞ u (O \ Z) →
      (∀ x ∈ O \ Z, (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x) →
      let μ := (volume : Measure V).restrict O
      ∀ ψ : V → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O \ Z →
        let g := fun z : V => ⟪(∑ j, P z j (fderiv ℝ ψ z (b j))) + Q z (ψ z),
          spatialFiberFlip (u z)⟫_ℝ
        let a := fun z : V => ⟪ψ z, H z⟫_ℝ
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ := by
  intro s hs W hW hz A D F hA₀ hA hD hF b P Q H O Z u hO hOW hZ hu he _μ ψ hψ hc ht
  obtain ⟨_, hP, _, hH, hrow⟩ :=
    one_fiber_flip_fixes_the_actual_adjoint_sign_and_every_lower_row
      s hs W hW hz A D F hA₀ hA hD hF
  have hU : IsOpen (O \ Z) := hO.sdiff hZ
  have hUO : O \ Z ⊆ O := fun _ hx => hx.1
  have hUW : O \ Z ⊆ W := hUO.trans hOW
  refine compact_test_identity O (O \ Z) hU hUO b P Q H ψ u
    (fun j => (hP j).mono hUW) (hH.mono hUW) hu hψ hc ht ?_
  intro x hx
  exact hrow u ψ x (hUW hx) (hψ.differentiable (by simp) x) (he x hx)

private theorem checkedExpected :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    ∀ (O Z : Set V) (u : V → C), IsOpen O → O ⊆ W → IsClosed Z →
      ContDiffOn ℝ ∞ u (O \ Z) →
      (∀ x ∈ O \ Z, (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x) →
      let μ := (volume : Measure V).restrict O
      ∀ ψ : V → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O \ Z →
        let g := fun z : V => ⟪(∑ j, P z j (fderiv ℝ ψ z (b j))) + Q z (ψ z),
          spatialFiberFlip (u z)⟫_ℝ
        let a := fun z : V => ⟪ψ z, H z⟫_ℝ
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ := the_selected_strong_rows_give_the_actual_punctured_adjoint_test_without_a_lift

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongRowsGiveTheActualPuncturedAdjointTestWithoutALift
