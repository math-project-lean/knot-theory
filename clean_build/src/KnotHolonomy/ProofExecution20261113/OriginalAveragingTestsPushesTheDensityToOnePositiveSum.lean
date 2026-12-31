import KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAveragingTestsPushesTheDensityToOnePositiveSum

/-- No regularity of the vector field is needed outside the test support. -/
private theorem compact_read (D : Set V) (hD : IsOpen D)
    (f : V → ℝ) (W : V → V) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ D)
    (hv : ContinuousOn (fun z => fderiv ℝ f z (W z)) D) :
    let v := fun z => fderiv ℝ f z (W z)
    Continuous v ∧ HasCompactSupport v := by
  intro v
  have hzero (z : V) (hz : z ∉ tsupport f) : v z = 0 := by
    change fderiv ℝ f z (W z) = 0
    simp only [fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply]
  have hsub : support v ⊆ tsupport f := by
    intro z hz
    by_contra hn
    exact hz (hzero z hn)
  have hclosed : tsupport v ⊆ tsupport f :=
    closure_minimal hsub (isClosed_tsupport f)
  refine ⟨continuous_iff_continuousAt.mpr ?_,
    hc.of_isClosed_subset (isClosed_tsupport v) hclosed⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hv z (hs hz)).continuousAt (hD.mem_nhds (hs hz))
  · have he : (fun _ : V => (0 : ℝ)) =ᶠ[𝓝 z] v := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
      exact (hzero y hy).symm
    exact continuousAt_const.congr he

/-- Differentiate the finite sum before applying equivariance at the base point. -/
private theorem read_sum {Γ : Type} [Fintype Γ] (O : Γ → V ≃ₗᵢ[ℝ] V)
    (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (W : V → V)
    (x : V) (hW : ∀ γ, W (O γ x) = O γ (W x)) :
    fderiv ℝ (fun y => ∑ γ, f (O γ y)) x (W x) =
      ∑ γ, fderiv ℝ f (O γ x) (W (O γ x)) := by
  let T := fun γ => (O γ).toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun γ => (fderiv ℝ f (O γ x)).comp (T γ)
  have hterm (γ : Γ) : HasFDerivAt (fun y => f (O γ y)) (L γ) x := by
    have hi : HasFDerivAt (fun y => O γ y) (T γ) x := (T γ).hasFDerivAt
    exact ((hf.differentiable (by simp) (O γ x)).hasFDerivAt.comp x hi)
  have hsum : HasFDerivAt (fun y => ∑ γ, f (O γ y)) (∑ γ, L γ) x :=
    HasFDerivAt.fun_sum (A := fun γ y => f (O γ y)) (A' := L)
      (u := Finset.univ) (fun γ _ => hterm γ)
  rw [hsum.fderiv, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro γ _
  exact congrArg (fderiv ℝ f (O γ x)) (hW γ).symm

/-- Transport one weighted read through the image of the actual integration set. -/
private theorem transport_read (O : V ≃ₗᵢ[ℝ] V) (Ω : Set V)
    (hp : MeasurePreserving O volume volume) (hΩ : O '' Ω = Ω)
    (ρ v : V → ℝ) (hρ : Continuous ρ) (hv : Continuous v)
    (hc : HasCompactSupport v) :
    Integrable (fun x => ρ x * v (O x)) (volume.restrict Ω) ∧
    Integrable (fun z => ρ (O.symm z) * v z) (volume.restrict Ω) ∧
    (∫ x in Ω, ρ x * v (O x)) = ∫ z in Ω, ρ (O.symm z) * v z := by
  have hcomp : HasCompactSupport (v ∘ O) := hc.comp_homeomorph O.toHomeomorph
  have hleft : HasCompactSupport (fun x => ρ x * v (O x)) :=
    hcomp.mul_left (f := ρ)
  have hright : HasCompactSupport (fun z => ρ (O.symm z) * v z) :=
    hc.mul_left (f := ρ ∘ O.symm)
  refine ⟨(hρ.mul (hv.comp O.continuous)).integrable_of_hasCompactSupport hleft,
    ((hρ.comp O.symm.continuous).mul hv).integrable_of_hasCompactSupport hright, ?_⟩
  have he := hp.setIntegral_image_emb O.toHomeomorph.measurableEmbedding
    (fun z => ρ (O.symm z) * v z) Ω
  rw [hΩ] at he
  simpa only [LinearIsometryEquiv.symm_apply_apply] using he.symm

theorem averaging_tests_pushes_the_density_to_one_positive_sum :
  ∀ {Γ : Type} [Fintype Γ] [Nonempty Γ] (O : Γ → V ≃ₗᵢ[ℝ] V)
      (Ω D : Set V) (ρ : V → ℝ),
    ContDiff ℝ ∞ ρ → (∀ z, 0 < ρ z) → IsOpen D →
    (∀ᵐ z ∂volume.restrict Ω, z ∈ D) →
    (∀ γ, MeasurePreserving (O γ) volume volume) →
    (∀ γ, O γ '' Ω = Ω) → (∀ γ, MapsTo (O γ) D D) →
    ∀ W : V → V, (∀ γ, ∀ x ∈ D, W (O γ x) = O γ (W x)) →
    let Δ := fun z => ∑ γ, ρ ((O γ).symm z);
    ContDiff ℝ ∞ Δ ∧ (∀ z, 0 < Δ z) ∧
    ∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω ∩ D → ContinuousOn (fun z => fderiv ℝ f z (W z)) D →
      let F := fun z => ∑ γ, f (O γ z);
      (∫ z in Ω, ρ z * fderiv ℝ F z (W z)) =
        ∫ z in Ω, Δ z * fderiv ℝ f z (W z) := by
  intro Γ instΓ nonemptyΓ O Ω D ρ hρ hpos hopen hae hp hΩ _hD W hW Δ
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiff.sum (s := Finset.univ) (f := fun γ z => ρ ((O γ).symm z))
      (fun γ _ => hρ.comp (O γ).symm.contDiff)
  · intro z
    exact Finset.sum_pos (fun γ _ => hpos ((O γ).symm z)) Finset.univ_nonempty
  intro f hf hc hs hv F
  let v := fun z => fderiv ℝ f z (W z)
  obtain ⟨hcont, hk⟩ := compact_read D hopen f W hc (fun _ hz => (hs hz).2) hv
  let A := fun γ x => ρ x * v (O γ x)
  let B := fun γ z => ρ ((O γ).symm z) * v z
  have hpair (γ : Γ) := transport_read (O γ) Ω (hp γ) (hΩ γ) ρ v hρ.continuous hcont hk
  calc
    (∫ z in Ω, ρ z * fderiv ℝ F z (W z)) = ∫ z in Ω, ∑ γ, A γ z := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      change x ∈ D at hx
      have hr : fderiv ℝ F x (W x) = ∑ γ, v (O γ x) :=
        read_sum O f hf W x (fun γ => hW γ x hx)
      exact (congrArg (fun t => ρ x * t) hr).trans
        (Finset.mul_sum Finset.univ (fun γ => v (O γ x)) (ρ x))
    _ = ∑ γ, ∫ z in Ω, A γ z :=
      integral_finsetSum Finset.univ (f := A) (fun γ _ => (hpair γ).1)
    _ = ∑ γ, ∫ z in Ω, B γ z :=
      Finset.sum_congr rfl (fun γ _ => (hpair γ).2.2)
    _ = ∫ z in Ω, ∑ γ, B γ z :=
      (integral_finsetSum Finset.univ (f := B) (fun γ _ => (hpair γ).2.1)).symm
    _ = ∫ z in Ω, Δ z * fderiv ℝ f z (W z) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z =>
        (Finset.sum_mul Finset.univ (fun γ => ρ ((O γ).symm z)) (v z)).symm

private theorem checkedExpected :
  ∀ {Γ : Type} [Fintype Γ] [Nonempty Γ] (O : Γ → V ≃ₗᵢ[ℝ] V)
      (Ω D : Set V) (ρ : V → ℝ),
    ContDiff ℝ ∞ ρ → (∀ z, 0 < ρ z) → IsOpen D →
    (∀ᵐ z ∂volume.restrict Ω, z ∈ D) →
    (∀ γ, MeasurePreserving (O γ) volume volume) →
    (∀ γ, O γ '' Ω = Ω) → (∀ γ, MapsTo (O γ) D D) →
    ∀ W : V → V, (∀ γ, ∀ x ∈ D, W (O γ x) = O γ (W x)) →
    let Δ := fun z => ∑ γ, ρ ((O γ).symm z);
    ContDiff ℝ ∞ Δ ∧ (∀ z, 0 < Δ z) ∧
    ∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω ∩ D → ContinuousOn (fun z => fderiv ℝ f z (W z)) D →
      let F := fun z => ∑ γ, f (O γ z);
      (∫ z in Ω, ρ z * fderiv ℝ F z (W z)) =
        ∫ z in Ω, Δ z * fderiv ℝ f z (W z) := averaging_tests_pushes_the_density_to_one_positive_sum

end KnotHolonomy.ProofExecution20261113.OriginalAveragingTestsPushesTheDensityToOnePositiveSum
