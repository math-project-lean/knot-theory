import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourScalarProbesGiveTheVectorEquationOnTheWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section

open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

/-- Push forward the restricted volume. The factor belongs to the inverse
linear map because we integrate the composed test in the new coordinates. -/
private theorem affine_window_map (x : V) (J : V ≃L[ℝ] V)
    (K : Set V) (hK : MeasurableSet K) :
    let φ := fun z : V => x + J z
    ∃ c : ℝ, 0 < c ∧
      Measure.map φ (volume.restrict (φ ⁻¹' K)) =
        ENNReal.ofReal c • volume.restrict K := by
  intro φ
  let L : V →ₗ[ℝ] V := J.toLinearEquiv.toLinearMap
  have hL : LinearMap.det L ≠ 0 :=
    (LinearEquiv.isUnit_det' J.toLinearEquiv).ne_zero
  let c := |(LinearMap.det L)⁻¹|
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero hL)
  refine ⟨c, hc, ?_⟩
  have hlinear : Measure.map J volume = ENNReal.ofReal c • (volume : Measure V) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  let τ : V → V := fun y => x + y
  have hτ : MeasurePreserving τ volume volume :=
    measurePreserving_add_left volume x
  have hφ : Measurable φ := hτ.measurable.comp J.continuous.measurable
  have hmap : Measure.map φ volume = ENNReal.ofReal c • (volume : Measure V) := by
    change Measure.map (τ ∘ J) volume = _
    rw [← Measure.map_map hτ.measurable J.continuous.measurable, hlinear,
      Measure.map_smul _ hτ.measurable.aemeasurable, hτ.map_eq]
  rw [← Measure.restrict_map hφ hK, hmap, Measure.restrict_smul]

/-- Transfer integrability first, so the mapped integral is read using
strong measurability for the actual pushed-forward measure. -/
private theorem integral_on_affine_window
    (ν ν' : Measure V) (φ : V → V) (hφ : Measurable φ)
    (c : ℝ) (hmap : Measure.map φ ν' = ENNReal.ofReal c • ν)
    (g : V → ℝ) (hg : Integrable g ν) :
    Integrable (g ∘ φ) ν' ∧
      (∫ z, g (φ z) ∂ν') =
        (ENNReal.ofReal c).toReal • (∫ w, g w ∂ν) := by
  have hm : Integrable g (Measure.map φ ν') := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hm.comp_measurable hφ, ?_⟩
  calc
    (∫ z, g (φ z) ∂ν') = ∫ w, g w ∂Measure.map φ ν' :=
      (integral_map hφ.aemeasurable hm.aestronglyMeasurable).symm
    _ = (ENNReal.ofReal c).toReal • (∫ w, g w ∂ν) := by
      rw [hmap, integral_smul_measure]

private theorem paired_affine_integrals
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (hK : MeasurableSet K)
    (g a : V → ℝ) :
    let φ := fun z : V => x + J z
    let ν := volume.restrict K
    let ν' := volume.restrict (φ ⁻¹' K)
    Integrable g ν → Integrable a ν →
    (∫ w, g w ∂ν) = (∫ w, a w ∂ν) →
    Integrable (g ∘ φ) ν' ∧ Integrable (a ∘ φ) ν' ∧
      (∫ z, (g ∘ φ) z ∂ν') = ∫ z, (a ∘ φ) z ∂ν' := by
  intro φ ν ν' hg ha he
  have hφ : Measurable φ :=
    (continuous_const.add J.continuous).measurable
  obtain ⟨c, _, hmap⟩ := affine_window_map x J K hK
  obtain ⟨hg', hlg⟩ := integral_on_affine_window ν ν' φ hφ c hmap g hg
  obtain ⟨ha', hla⟩ := integral_on_affine_window ν ν' φ hφ c hmap a ha
  refine ⟨hg', ha', hlg.trans ?_⟩
  rw [he]
  exact hla.symm

/-- The physical test is the pullback by the inverse affine chart.
The support argument needs no closedness hypothesis on the window. -/
private theorem physical_test
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (v : V → C)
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
private theorem physical_test_derivative
    (x : V) (J : V ≃L[ℝ] V) (u v : V → C)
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
  exact (congrArg (fun T : V →L[ℝ] C => T d) hd.fderiv).symm

/-- Pairings are pulled back as scalar functions, including the zero-order
term. Neither coefficient matrices nor the colour vectors are conjugated. -/
private theorem physical_pairings
    (x : V) (J : V ≃L[ℝ] V) (b : Fin 4 → V)
    (A : V → Fin 4 → C →L[ℝ] C) (B : V → C →L[ℝ] C)
    (Y f u v : V → C) (hu : ContDiff ℝ ∞ u) :
    let φ := fun z : V => x + J z
    let G := fun w : V =>
      ⟪(∑ j, A w j (fderiv ℝ u w (J (b j)))) + B w (u w), Y w⟫_ℝ
    let F := fun w : V => ⟪u w, f w⟫_ℝ
    u ∘ φ = v →
    (G ∘ φ = fun z =>
      ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ) ∧
    (F ∘ φ = fun z => ⟪v z, f (φ z)⟫_ℝ) := by
  intro φ G F he
  have hval (z : V) : u (φ z) = v z := congrFun he z
  have hder := physical_test_derivative x J u v hu he
  have hsum (z : V) :
      (∑ j, A (φ z) j (fderiv ℝ u (φ z) (J (b j)))) =
        ∑ j, A (φ z) j (fderiv ℝ v z (b j)) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    exact congrArg (A (φ z) j) (hder z (b j))
  constructor
  · funext z
    change ⟪(∑ j, A (φ z) j (fderiv ℝ u (φ z) (J (b j)))) +
      B (φ z) (u (φ z)), Y (φ z)⟫_ℝ = _
    rw [hsum z, hval z]
  · funext z
    change ⟪u (φ z), f (φ z)⟫_ℝ = _
    rw [hval z]

/-- Work with abstract coefficient fields here so that the affine change of
variables never unfolds the individual three-colour matrix entries. -/
private theorem recenter_vector_identity
    (x : V) (J : V ≃L[ℝ] V) (b : Fin 4 → V)
    (A : V → Fin 4 → C →L[ℝ] C) (B : V → C →L[ℝ] C)
    (Y f : V → C) (K : Set V) (hK : MeasurableSet K) :
    let φ := fun z : V => x + J z
    let ν := volume.restrict K
    (∀ u : V → C, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ K →
      let G := fun w : V =>
        ⟪(∑ j, A w j (fderiv ℝ u w (J (b j)))) + B w (u w), Y w⟫_ℝ
      let F := fun w : V => ⟪u w, f w⟫_ℝ
      Integrable G ν ∧ Integrable F ν ∧ (∫ w, G w ∂ν) = ∫ w, F w ∂ν) →
    ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ φ ⁻¹' K →
    let ν' := volume.restrict (φ ⁻¹' K)
    let g := fun z : V =>
      ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ
    let a := fun z : V => ⟪v z, f (φ z)⟫_ℝ
    Integrable g ν' ∧ Integrable a ν' ∧ (∫ z, g z ∂ν') = ∫ z, a z ∂ν' := by
  intro φ ν hweak v hv hc hs ν' g a
  let ψ := fun w : V => J.symm (w - x)
  let u := v ∘ ψ
  obtain ⟨hu, hcu, hsu, he⟩ := physical_test x J K v hv hc hs
  let G := fun w : V =>
    ⟪(∑ j, A w j (fderiv ℝ u w (J (b j)))) + B w (u w), Y w⟫_ℝ
  let F := fun w : V => ⟪u w, f w⟫_ℝ
  have hphys : Integrable G ν ∧ Integrable F ν ∧
      (∫ w, G w ∂ν) = ∫ w, F w ∂ν :=
    hweak u hu hcu hsu
  have hp : G ∘ φ = g ∧ F ∘ φ = a :=
    physical_pairings x J b A B Y f u v hu he
  rw [← hp.1, ← hp.2]
  exact paired_affine_integrals x J K hK G F hphys.1 hphys.2.1 hphys.2.2

/-- Four scalar tests in the physical frame supply the centred vector
identity on exactly the inverse image of the original measurable window. -/
theorem an_affine_center_transports_all_four_actual_weak_tests_with_one_jacobian :
    ∀ (x : V) (J : V ≃L[ℝ] V),
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let E := fun j : Fin 4 => J (b j);
  let φ := fun z : V => x + J z;
  ∀ (U : Set V) (s : ℝ) (H : V → G4)
    (Q : V → Fin 3 → Fin 4 → Fin 4 → ℝ) (L : V → Fin 3 → Fin 4 → ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) →
  (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) U) →
  (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) U) →
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  let D := fun (w : V) (i k : Fin 4) => Fin.cases
    (0 : ℝ) (fun t => R i * s * L w t i) k;
  let B := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0);
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V, MeasurableSet K →
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let Jtest := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (Jtest φ) ν ∧ (∫ w, Jtest φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  (∀ j, ContDiffOn ℝ ∞ (fun z => A (φ z) j) (φ ⁻¹' U)) ∧
  ContDiffOn ℝ ∞ (fun z => B (φ z)) (φ ⁻¹' U) ∧
  ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ φ ⁻¹' K →
  let ν' := volume.restrict (φ ⁻¹' K);
  let g := fun z : V => ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ;
  let a := fun z : V => ⟪v z, f (φ z)⟫_ℝ;
  Integrable g ν' ∧ Integrable a ν' ∧ (∫ z, g z ∂ν') = ∫ z, a z ∂ν' := by
  intro x J b E φ U s H Q L hH hQ hL R P A D B Z h K hK ν Y f Jtest T htest
  have hphysical :=
    OriginalTheSameFourScalarProbesGiveTheVectorEquationOnTheWindow.the_same_four_scalar_probes_give_the_vector_equation_on_the_window
      U E s H Q L hH hQ hL Z h K htest
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add J.contDiff
  have hm : MapsTo φ (φ ⁻¹' U) U := fun _ hz => hz
  refine ⟨hphysical.1, hphysical.2.1, ?_, ?_, ?_⟩
  · intro j
    exact (hphysical.1 j).comp hφ.contDiffOn hm
  · exact hphysical.2.1.comp hφ.contDiffOn hm
  · exact recenter_vector_identity x J b A B Y f K hK hphysical.2.2

private theorem checkedExpected :
  ∀ (x : V) (J : V ≃L[ℝ] V),
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let E := fun j : Fin 4 => J (b j);
  let φ := fun z : V => x + J z;
  ∀ (U : Set V) (s : ℝ) (H : V → G4)
    (Q : V → Fin 3 → Fin 4 → Fin 4 → ℝ) (L : V → Fin 3 → Fin 4 → ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) →
  (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) U) →
  (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) U) →
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  let D := fun (w : V) (i k : Fin 4) => Fin.cases
    (0 : ℝ) (fun t => R i * s * L w t i) k;
  let B := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0);
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V, MeasurableSet K →
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let Jtest := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (E j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (E j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (Jtest φ) ν ∧ (∫ w, Jtest φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧ ContDiffOn ℝ ∞ B U ∧
  (∀ j, ContDiffOn ℝ ∞ (fun z => A (φ z) j) (φ ⁻¹' U)) ∧
  ContDiffOn ℝ ∞ (fun z => B (φ z)) (φ ⁻¹' U) ∧
  ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ φ ⁻¹' K →
  let ν' := volume.restrict (φ ⁻¹' K);
  let g := fun z : V => ⟪(∑ j, A (φ z) j (fderiv ℝ v z (b j))) + B (φ z) (v z), Y (φ z)⟫_ℝ;
  let a := fun z : V => ⟪v z, f (φ z)⟫_ℝ;
  Integrable g ν' ∧ Integrable a ν' ∧ (∫ z, g z ∂ν') = ∫ z, a z ∂ν' := an_affine_center_transports_all_four_actual_weak_tests_with_one_jacobian

end KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian
