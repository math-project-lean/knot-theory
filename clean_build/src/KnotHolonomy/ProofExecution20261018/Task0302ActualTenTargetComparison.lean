import KnotHolonomy.ProofExecution20261018.Task0302ActualTenSourceExcision
import KnotHolonomy.ProofExecution20261018.Task0302ActualTenGlobalFiber

/-! The actual global Gauss pair map, the same original quotient window, and
the original north excision/stereographic chart form the actual relative H₂ square. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTargetComparison
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertPositivePortMotion OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

/-- The original global Gauss pair map, after the original target chart and the same source equivalence, is the actual local ordered Swap map. -/
theorem exists_actual_target_comparison_relative_h2 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ)
      (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      let Q := fun q : ℝ × ℝ => ((q.1 : TargetLinkingGaussMap.LoopCircle),
        (q.2 : TargetLinkingGaussMap.LoopCircle))
      let D := fun q : ℝ × ℝ => offDiagonalTenDifference m hm ε ((1 : unitInterval), Q q)
      let G := fun q : ℝ × ℝ => offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) (Q q)
      ∃ S V : ℝ ≃ₜ ℝ,
        (∀ y : ℝ, S y = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
          (portClock m hm 3 0 - portClock m hm 1 0)) / 4) ∧
        (∀ r : ℝ, V r = (r / (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) + 2) / 4) ∧
        ∃ rstar : ℝ, rstar ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
          rstar * Real.cos (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
            (rootRadius m hm) (rstar^2)) = ε ∧
          G (S 0, V rstar) = standardNorthPoleZ ∧
          ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (S 0, V rstar) ∈ U ∧
            U ⊆ Ioo ((3 : ℝ) / 4) 1 ×ˢ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) ∧
            ∃ hSouth : ∀ q : U, G q ∈ SouthComplementZ,
              ∃ F₀ Fswap : C(U, NorthEquatorPlaneZ),
                (∀ q : U, F₀ q = spherePunctureHomeomorph (-standardNorthPoleZ)
                  ⟨G q, hSouth q⟩) ∧
                (∀ q : U, Fswap q = (q.val.2 - V rstar) • northEquatorVectorZ 0 +
                  (q.val.1 - S 0) • northEquatorVectorZ 1) ∧
                ∃ K : F₀.Homotopy Fswap,
                  (∀ (τ : unitInterval) (q : U), K (τ, q) = 0 ↔ q.val = (S 0, V rstar)) ∧
                  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
                  let B : Set NorthEquatorPlaneZ := {0}ᶜ
                  ∃ hf : MapsTo F₀ A B, ∃ hs : MapsTo Fswap A B,
                    (singularPairRestriction F₀ hf).Homotopic (singularPairRestriction Fswap hs) ∧
                    integralRelativeHomologyMap 2 F₀ hf = integralRelativeHomologyMap 2 Fswap hs ∧
                    let J : Set TargetLinkingGaussMap.Torus := Q '' U
                    IsOpen J ∧ ∃ e : U ≃ₜ J,
                      (∀ q : U, (e q : TargetLinkingGaussMap.Torus) = Q q.val) ∧
                      ∃ a : U, a.val = (S 0, V rstar) ∧
                        (e a : TargetLinkingGaussMap.Torus) = Q (S 0, V rstar) ∧
                        let C : Set J := {q | q.val ≠ Q (S 0, V rstar)}
                        ∃ heA : MapsTo e A C, ∃ heA' : MapsTo e.symm C A,
                          ∃ L : integralRelativeHomology 2 A ≃ₗ[ℤ] integralRelativeHomology 2 C,
                            L.toLinearMap = integralRelativeHomologyMap 2
                              (⟨e, e.continuous⟩ : ContinuousMap U J) heA ∧
                            let Tpuncture : Set TargetLinkingGaussMap.Torus := {Q (S 0, V rstar)}ᶜ
                            ∃ FQ : C(U, TargetLinkingGaussMap.Torus),
                              (∀ q : U, FQ q = Q q.val) ∧
                              ∃ hQ : MapsTo FQ A Tpuncture,
                                ∃ M : integralRelativeHomology 2 A ≃ₗ[ℤ]
                                    integralRelativeHomology 2 Tpuncture,
                                  M.toLinearMap = integralRelativeHomologyMap 2 FQ hQ ∧
                                  let f := offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
                                  ∃ hglobal : MapsTo f Tpuncture NorthComplementZ,
                                    sphereNorthLocalToPlaneZ.toLinearMap.comp
                                      ((integralRelativeHomologyMap 2 f hglobal).comp M.toLinearMap) =
                                      integralRelativeHomologyMap 2 Fswap hs := by
  obtain ⟨δS, hδS, hproducer⟩ :=
    ActualTenSourceExcision.exists_actual_source_excision_relative_h2_equiv m hm
  obtain ⟨δG, hδG, hfiber⟩ := ActualTenGlobalFiber.exists_unique_actualTen_north_point m hm
  refine ⟨min δS δG, lt_min hδS hδG, ?_⟩
  intro ε hε hεle hsmall
  have hsmallS : ε < δS := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmallG : ε < δG := lt_of_lt_of_le hsmall (min_le_right _ _)
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL, FQ, hFQ, hQ, M, hM⟩ :=
      hproducer ε hε hεle hsmallS
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL, FQ, hFQ, hQ, M, hM, ?_⟩
  let Q : ℝ × ℝ → TargetLinkingGaussMap.Torus := fun q =>
    ((q.1 : TargetLinkingGaussMap.LoopCircle), (q.2 : TargetLinkingGaussMap.LoopCircle))
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let B : Set NorthEquatorPlaneZ := {0}ᶜ
  let Tpuncture : Set TargetLinkingGaussMap.Torus := {Q (S 0, V rstar)}ᶜ
  let f : C(TargetLinkingGaussMap.Torus, TargetLinkingGaussMap.Sphere2) :=
    offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
  have hN : (standardNorthPoleZ : TargetLinkingGaussMap.E3) =
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> norm_num [standardNorthPoleZ, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hcenter : f (Q (S 0, V rstar)) = standardNorthPoleZ := hnorth
  have hcenterLiteral : (f (Q (S 0, V rstar)) : TargetLinkingGaussMap.E3) =
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) :=
    (congrArg (fun x : TargetLinkingGaussMap.Sphere2 => (x : TargetLinkingGaussMap.E3)) hcenter).trans hN
  obtain ⟨ζnorth, hζnorth, huniq⟩ := hfiber ε hε hεle hsmallG
  have hglobal : MapsTo f Tpuncture NorthComplementZ := by
    intro ζ hζ
    change ζ ≠ Q (S 0, V rstar) at hζ
    change f ζ ≠ standardNorthPoleZ
    intro he
    have hζLiteral : (f ζ : TargetLinkingGaussMap.E3) =
        WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) :=
      (congrArg (fun x : TargetLinkingGaussMap.Sphere2 => (x : TargetLinkingGaussMap.E3)) he).trans hN
    exact hζ ((huniq ζ hζLiteral).trans (huniq (Q (S 0, V rstar)) hcenterLiteral).symm)
  refine ⟨hglobal, ?_⟩
  have hgSouth (q : U) : f (FQ q) ∈ SouthComplementZ := by
    rw [hFQ q]
    exact hSouth q
  have hgcont : Continuous (fun q : U => f (FQ q)) := f.continuous.comp' FQ.continuous
  let g : C(U, SouthComplementZ) :=
    ⟨fun q => ⟨f (FQ q), hgSouth q⟩, hgcont.subtype_mk _⟩
  have hg : MapsTo g A NorthSouthIntersectionZ := by
    intro q hq
    exact hglobal (hQ hq)
  let iSouth : C(SouthComplementZ, TargetLinkingGaussMap.Sphere2) :=
    singularSubspaceInclusion SouthComplementZ
  have hInc : MapsTo iSouth NorthSouthIntersectionZ NorthComplementZ :=
    subspaceIntersection_mapsTo NorthComplementZ SouthComplementZ
  let χ : C(SouthComplementZ, NorthEquatorPlaneZ) :=
    ⟨spherePunctureHomeomorph (-standardNorthPoleZ),
      (spherePunctureHomeomorph (-standardNorthPoleZ)).continuous⟩
  have hχg : χ.comp g = F₀ := by
    apply ContinuousMap.ext
    intro q
    have hval : (g q : TargetLinkingGaussMap.Sphere2) =
        offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) (Q q.val) := by
      change f (FQ q) = f (Q q.val)
      exact congrArg f (hFQ q)
    have hpoint : g q = ⟨offDiagonalTenGaussMap m hm ε hε hεle
        (1 : unitInterval) (Q q.val), hSouth q⟩ := Subtype.ext hval
    exact (congrArg (spherePunctureHomeomorph (-standardNorthPoleZ)) hpoint).trans (hF₀ q).symm
  have hχmap : northRelativeChartZ.toLinearMap =
      integralRelativeHomologyMap 2 χ northChart_mapsTo := by
    exact integralRelativeHomologyHomeomorphIso_hom 2
      (spherePunctureHomeomorph (-standardNorthPoleZ)) NorthSouthIntersectionZ B
      northChart_mapsTo northChart_symm_mapsTo
  have hplane : northRelativeChartZ.toLinearMap.comp
      (integralRelativeHomologyMap 2 g hg) = integralRelativeHomologyMap 2 F₀ hf := by
    calc
      _ = (integralRelativeHomologyMap 2 χ northChart_mapsTo).comp
          (integralRelativeHomologyMap 2 g hg) := by rw [hχmap]
      _ = integralRelativeHomologyMap 2 (χ.comp g) (northChart_mapsTo.comp hg) :=
        (integralRelativeHomologyMap_comp 2 g χ hg northChart_mapsTo).symm
      _ = integralRelativeHomologyMap 2 F₀ hf := by simpa only [hχg]
  have hsquare : (integralRelativeHomologyMap 2 iSouth hInc).comp
      (integralRelativeHomologyMap 2 g hg) =
      (integralRelativeHomologyMap 2 f hglobal).comp M.toLinearMap := by
    calc
      _ = integralRelativeHomologyMap 2 (iSouth.comp g) (hInc.comp hg) :=
        (integralRelativeHomologyMap_comp 2 g iSouth hg hInc).symm
      _ = integralRelativeHomologyMap 2 (f.comp FQ) (hglobal.comp hQ) := by rfl
      _ = (integralRelativeHomologyMap 2 f hglobal).comp
          (integralRelativeHomologyMap 2 FQ hQ) :=
        integralRelativeHomologyMap_comp 2 FQ f hQ hglobal
      _ = (integralRelativeHomologyMap 2 f hglobal).comp M.toLinearMap := by rw [hM]
  let Eexc : integralRelativeHomology 2 NorthSouthIntersectionZ ≅
      integralRelativeHomology 2 NorthComplementZ :=
    integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
      isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)
  have hEforward : Eexc.toLinearEquiv.toLinearMap =
      integralRelativeHomologyMap 2 iSouth hInc := by
    exact integralRelativeOpenExcisionIso_hom 2 NorthComplementZ SouthComplementZ
      isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)
  have hcancel : sphereNorthLocalToPlaneZ.toLinearMap.comp
      (integralRelativeHomologyMap 2 iSouth hInc) = northRelativeChartZ.toLinearMap := by
    apply LinearMap.ext
    intro x
    change sphereNorthLocalToPlaneZ (integralRelativeHomologyMap 2 iSouth hInc x) =
      northRelativeChartZ x
    calc
      _ = sphereNorthLocalToPlaneZ (Eexc.toLinearEquiv x) :=
        congrArg sphereNorthLocalToPlaneZ (LinearMap.congr_fun hEforward x).symm
      _ = northRelativeChartZ x := by
        change northRelativeChartZ ((Eexc.toLinearEquiv).symm (Eexc.toLinearEquiv x)) =
          northRelativeChartZ x
        exact congrArg northRelativeChartZ (Eexc.toLinearEquiv.symm_apply_apply x)
  calc
    sphereNorthLocalToPlaneZ.toLinearMap.comp
        ((integralRelativeHomologyMap 2 f hglobal).comp M.toLinearMap) =
        sphereNorthLocalToPlaneZ.toLinearMap.comp
          ((integralRelativeHomologyMap 2 iSouth hInc).comp
            (integralRelativeHomologyMap 2 g hg)) :=
      congrArg (fun l => sphereNorthLocalToPlaneZ.toLinearMap.comp l) hsquare.symm
    _ = (sphereNorthLocalToPlaneZ.toLinearMap.comp
        (integralRelativeHomologyMap 2 iSouth hInc)).comp
          (integralRelativeHomologyMap 2 g hg) := rfl
    _ = northRelativeChartZ.toLinearMap.comp (integralRelativeHomologyMap 2 g hg) := by rw [hcancel]
    _ = integralRelativeHomologyMap 2 F₀ hf := hplane
    _ = integralRelativeHomologyMap 2 Fswap hs := hmaps

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTargetComparison

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTargetComparison.exists_actual_target_comparison_relative_h2
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTargetComparison.exists_actual_target_comparison_relative_h2
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTargetComparison.exists_actual_target_comparison_relative_h2
