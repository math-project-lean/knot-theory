import KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open private affine_window_map integral_on_affine_window from
  KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineChartTransfersTheScalarWeakEquationsThroughTheDeletedSet

/-- The physical test is the pullback by the inverse affine chart.
The support argument needs no closedness hypothesis on the window. -/
private theorem physical_scalar_test
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (v : V → ℝ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    let φ := fun z : V => x + J z
    let ψ := fun w : V => J.symm (w - x)
    tsupport v ⊆ φ ⁻¹' K →
    ContDiff ℝ ∞ (v ∘ ψ) ∧ HasCompactSupport (v ∘ ψ) ∧
      tsupport (v ∘ ψ) ⊆ K ∧ (v ∘ ψ) ∘ φ = v := by
  intro φ ψ hs
  have hleft : LeftInverse ψ φ := by
    intro z
    change J.symm (x + J z - x) = z
    rw [add_sub_cancel_left, J.symm_apply_apply]
  have hright : RightInverse ψ φ := by
    intro w
    change x + J (J.symm (w - x)) = w
    rw [J.apply_symm_apply, add_comm, sub_add_cancel]
  have hψ : ContDiff ℝ ∞ ψ :=
    J.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add J.contDiff
  let e : V ≃ₜ V :=
    { toFun := ψ
      invFun := φ
      left_inv := hright
      right_inv := hleft
      continuous_toFun := hψ.continuous
      continuous_invFun := hφ.continuous }
  have hs' : tsupport (v ∘ ψ) ⊆ K := by
    intro w hw
    have hmem : ψ w ∈ tsupport v :=
      tsupport_comp_subset_preimage v hψ.continuous hw
    have hk : φ (ψ w) ∈ K := hs hmem
    rwa [hright w] at hk
  refine ⟨hv.comp hψ, hc.comp_homeomorph e, hs', ?_⟩
  exact funext fun z => congrArg v (hleft z)

/-- Differentiate the identity u ∘ φ = v. In particular the physical
directions J(b j) are used before any coefficient is evaluated. -/
private theorem physical_scalar_test_derivative
    (x : V) (J : V ≃L[ℝ] V) (u v : V → ℝ)
    (hu : ContDiff ℝ ∞ u) :
    let φ := fun z : V => x + J z
    u ∘ φ = v →
    ∀ z d : V, fderiv ℝ u (φ z) (J d) = fderiv ℝ v z d := by
  intro φ he z d
  have hdφ : HasFDerivAt φ J.toContinuousLinearMap z :=
    J.toContinuousLinearMap.hasFDerivAt.const_add x
  have hdu : DifferentiableAt ℝ u (φ z) :=
    hu.differentiable (by simp) (φ z)
  have hd := hdu.hasFDerivAt.comp z hdφ
  rw [he] at hd
  exact (congrArg (fun T : V →L[ℝ] ℝ => T d) hd.fderiv).symm

/-- A single Jacobian multiplies both orders of every mixed moment.
Only the individual moment integrability hypotheses are needed. -/
private theorem mixed_moments_on_chart
    (μ ν : Measure V) (φ : V → V) (hφ : Measurable φ)
    (c : ℝ) (hmap : Measure.map φ ν = ENNReal.ofReal c • μ)
    (X : V → Fin 4 → ℝ) (D F : Fin 4 → V → ℝ)
    (hD : ∀ j z, D j (φ z) = F j z)
    (h : ∀ i j, Integrable (fun w => X w i * D j w) μ ∧
      (∫ w, X w i * D j w ∂μ) = ∫ w, X w j * D i w ∂μ) :
    ∀ i j, Integrable (fun z => X (φ z) i * F j z) ν ∧
      (∫ z, X (φ z) i * F j z ∂ν) = ∫ z, X (φ z) j * F i z ∂ν := by
  let g := fun (i j : Fin 4) (w : V) => X w i * D j w
  let a := fun (i j : Fin 4) (z : V) => X (φ z) i * F j z
  have hp (i j : Fin 4) : g i j ∘ φ = a i j := by
    funext z
    change X (φ z) i * D j (φ z) = X (φ z) i * F j z
    rw [hD]
  have ht (i j : Fin 4) :
      Integrable (a i j) ν ∧
        (∫ z, a i j z ∂ν) = (ENNReal.ofReal c).toReal • (∫ w, g i j w ∂μ) := by
    rw [← hp i j]
    exact integral_on_affine_window μ ν φ hφ c hmap (g i j) (h i j).1
  intro i j
  have he : (∫ w, g i j w ∂μ) = ∫ w, g j i w ∂μ := (h i j).2
  refine ⟨(ht i j).1, (ht i j).2.trans ?_⟩
  rw [he]
  exact (ht j i).2.symm

/-- Transport the whole density against the test differential. No
integrability assertion is required for a separate matrix entry. -/
private theorem density_on_chart
    (μ ν : Measure V) (φ : V → V) (hφ : Measurable φ)
    (c : ℝ) (hmap : Measure.map φ ν = ENNReal.ofReal c • μ)
    (A : V → G4) (X : V → Fin 4 → ℝ) (D F : Fin 4 → V → ℝ)
    (hD : ∀ j z, D j (φ z) = F j z) :
    let g := fun w => ∑ j, ∑ i, A w j i * X w i * D j w
    let a := fun z => ∑ j, ∑ i, A (φ z) j i * X (φ z) i * F j z
    Integrable g μ → (∫ w, g w ∂μ) = 0 →
    Integrable a ν ∧ (∫ z, a z ∂ν) = 0 := by
  intro g a hg he
  have hp : g ∘ φ = a := by
    funext z
    change (∑ j, ∑ i, A (φ z) j i * X (φ z) i * D j (φ z)) = _
    unfold a
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hD]
  rw [← hp]
  obtain ⟨hi, ht⟩ := integral_on_affine_window μ ν φ hφ c hmap g hg
  refine ⟨hi, ht.trans ?_⟩
  rw [he, smul_zero]

theorem the_same_affine_chart_transfers_the_scalar_weak_equations_through_the_deleted_set :
    ∀ (x : V) (J : V ≃L[ℝ] V),
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let E := fun j : Fin 4 => J (b j)
    let φ := fun z : V => x + J z
    ∀ U Z : Set V, IsOpen U → x ∈ U →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U → A x = 1 →
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    let O := φ ⁻¹' U
    let D := φ ⁻¹' Z
    let ν := (volume : Measure V).restrict O
    IsOpen O ∧ (0 : V) ∈ O ∧ ContDiffOn ℝ ∞ (A ∘ φ) O ∧ (A ∘ φ) 0 = 1 ∧
    (∀ i, MemLp (fun z => (X ∘ φ) z i) 2 ν) ∧
    let d₀ := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O \ D →
      (∀ i j : Fin 4, Integrable (fun z => (X ∘ φ) z i * d₀ f j z) ν ∧
        (∫ z, (X ∘ φ) z i * d₀ f j z ∂ν) = ∫ z, (X ∘ φ) z j * d₀ f i z ∂ν) ∧
      (let g := fun z => ∑ j, ∑ i, (A ∘ φ) z j i * (X ∘ φ) z i * d₀ f j z;
       Integrable g ν ∧ (∫ z, g z ∂ν) = 0)) := by
  intro x J b E φ U Z hU hx A X hA hAx μ hX d hw O D ν
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add J.contDiff
  have hm : Measurable φ := hφ.continuous.measurable
  have hzero : φ 0 = x := by simp [φ]
  have hO : IsOpen O := hU.preimage hφ.continuous
  have ho : (0 : V) ∈ O := by
    change φ 0 ∈ U
    rwa [hzero]
  have hco : ContDiffOn ℝ ∞ (A ∘ φ) O :=
    hA.comp hφ.contDiffOn (fun _ hz => hz)
  have ha : (A ∘ φ) 0 = 1 := by
    change A (φ 0) = 1
    rw [hzero, hAx]
  obtain ⟨c, _, hc⟩ := affine_window_map x J U hU.measurableSet
  have hmap : Measure.map φ ν = ENNReal.ofReal c • μ := hc
  refine ⟨hO, ho, hco, ha, ?_, ?_⟩
  · intro i
    have hg : MemLp (fun z => X z i) 2 (Measure.map φ ν) := by
      rw [hmap]
      exact (hX i).smul_measure ENNReal.ofReal_ne_top
    exact hg.comp_of_map hm.aemeasurable
  intro d₀ v hv hk hs
  let ψ := fun w : V => J.symm (w - x)
  let u := v ∘ ψ
  have hs' : tsupport v ⊆ φ ⁻¹' (U \ Z) := fun _ hz => hs hz
  obtain ⟨hu, hku, hsu, he⟩ :=
    physical_scalar_test x J (U \ Z) v hv hk hs'
  have hd : ∀ j z, d u j (φ z) = d₀ v j z := by
    intro j z
    exact physical_scalar_test_derivative x J u v hu he z (b j)
  obtain ⟨hcurl, hdiv⟩ := hw u hu hku hsu
  exact ⟨mixed_moments_on_chart μ ν φ hm c hmap X (d u) (d₀ v) hd hcurl,
    density_on_chart μ ν φ hm c hmap A X (d u) (d₀ v) hd hdiv.1 hdiv.2⟩

private theorem checkedExpected :
  ∀ (x : V) (J : V ≃L[ℝ] V),
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let E := fun j : Fin 4 => J (b j)
    let φ := fun z : V => x + J z
    ∀ U Z : Set V, IsOpen U → x ∈ U →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U → A x = 1 →
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    let O := φ ⁻¹' U
    let D := φ ⁻¹' Z
    let ν := (volume : Measure V).restrict O
    IsOpen O ∧ (0 : V) ∈ O ∧ ContDiffOn ℝ ∞ (A ∘ φ) O ∧ (A ∘ φ) 0 = 1 ∧
    (∀ i, MemLp (fun z => (X ∘ φ) z i) 2 ν) ∧
    let d₀ := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O \ D →
      (∀ i j : Fin 4, Integrable (fun z => (X ∘ φ) z i * d₀ f j z) ν ∧
        (∫ z, (X ∘ φ) z i * d₀ f j z ∂ν) = ∫ z, (X ∘ φ) z j * d₀ f i z ∂ν) ∧
      (let g := fun z => ∑ j, ∑ i, (A ∘ φ) z j i * (X ∘ φ) z i * d₀ f j z;
       Integrable g ν ∧ (∫ z, g z ∂ν) = 0)) := the_same_affine_chart_transfers_the_scalar_weak_equations_through_the_deleted_set

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineChartTransfersTheScalarWeakEquationsThroughTheDeletedSet
