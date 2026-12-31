import KnotHolonomy.ProofExecution20261018.Task0302ActualTenTorusWindow
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision

/-! Open excision carries the same actual ordered-clock window pair to the
original Torus puncture pair, with the original quotient as its forward map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceExcision
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertPositivePortMotion OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

/-- The original quotient restricted to the same actual U induces the relative H₂ equivalence with the original Torus center-complement pair. -/
theorem exists_actual_source_excision_relative_h2_equiv :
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
                                  M.toLinearMap = integralRelativeHomologyMap 2 FQ hQ := by
  obtain ⟨δ, hδ, hproducer⟩ :=
    ActualTenTorusWindow.exists_actual_torus_window_relative_h2_equiv m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hsmall
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL⟩ :=
      hproducer ε hε hεle hsmall
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL, ?_⟩
  let Q : ℝ × ℝ → TargetLinkingGaussMap.Torus := fun q =>
    ((q.1 : TargetLinkingGaussMap.LoopCircle), (q.2 : TargetLinkingGaussMap.LoopCircle))
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let J : Set TargetLinkingGaussMap.Torus := Q '' U
  let C : Set J := {q | q.val ≠ Q (S 0, V rstar)}
  let Tpuncture : Set TargetLinkingGaussMap.Torus := {Q (S 0, V rstar)}ᶜ
  have hcenterJ : Q (S 0, V rstar) ∈ J := by
    exact ⟨(S 0, V rstar), ha, rfl⟩
  have hTpuncture : IsOpen Tpuncture := isOpen_compl_singleton
  have hcover : Tpuncture ∪ J = univ := by
    ext z
    constructor
    · intro _
      trivial
    · intro _
      change z ≠ Q (S 0, V rstar) ∨ z ∈ J
      by_cases hz : z = Q (S 0, V rstar)
      · exact Or.inr (hz.symm ▸ hcenterJ)
      · exact Or.inl hz
  let eMap : C(U, J) := ⟨e, e.continuous⟩
  let jMap : C(J, TargetLinkingGaussMap.Torus) := singularSubspaceInclusion J
  have hInc : MapsTo jMap C Tpuncture := subspaceIntersection_mapsTo Tpuncture J
  let Iexc : integralRelativeHomology 2 C ≅ integralRelativeHomology 2 Tpuncture :=
    integralRelativeOpenExcisionIso 2 Tpuncture J hTpuncture hJ hcover
  let FQ : C(U, TargetLinkingGaussMap.Torus) := jMap.comp eMap
  have hFQ (q : U) : FQ q = Q q.val := heq q
  have hQ : MapsTo FQ A Tpuncture := hInc.comp heA
  let M : integralRelativeHomology 2 A ≃ₗ[ℤ] integralRelativeHomology 2 Tpuncture :=
    L.trans Iexc.toLinearEquiv
  have hI : Iexc.toLinearEquiv.toLinearMap =
      integralRelativeHomologyMap 2 jMap hInc := by
    calc
      Iexc.toLinearEquiv.toLinearMap = Iexc.hom.hom :=
        CategoryTheory.Iso.toLinearMap_toLinearEquiv Iexc
      _ = integralRelativeHomologyMap 2 jMap hInc :=
        integralRelativeOpenExcisionIso_hom 2 Tpuncture J hTpuncture hJ hcover
  have hcomp : integralRelativeHomologyMap 2 FQ hQ =
      (integralRelativeHomologyMap 2 jMap hInc).comp
        (integralRelativeHomologyMap 2 eMap heA) :=
    integralRelativeHomologyMap_comp 2 eMap jMap heA hInc
  refine ⟨FQ, hFQ, hQ, M, ?_⟩
  calc
    M.toLinearMap = Iexc.toLinearEquiv.toLinearMap.comp L.toLinearMap := by
      apply LinearMap.ext
      intro x
      rfl
    _ = (integralRelativeHomologyMap 2 jMap hInc).comp
        (integralRelativeHomologyMap 2 eMap heA) := by rw [hI, hL]
    _ = integralRelativeHomologyMap 2 FQ hQ := hcomp.symm

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceExcision

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceExcision.exists_actual_source_excision_relative_h2_equiv
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceExcision.exists_actual_source_excision_relative_h2_equiv
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceExcision.exists_actual_source_excision_relative_h2_equiv
