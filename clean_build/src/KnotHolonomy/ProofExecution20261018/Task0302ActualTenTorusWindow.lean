import KnotHolonomy.ProofExecution20261018.Task0302ActualTenRelativeH2
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! The original ordered quotient clocks identify the same actual U with an
open original Torus image and carry its actual puncture pair and relative H₂. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTorusWindow
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertPositivePortMotion OffDiagonalTenShear
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable (m : ℕ) (hm : 0 < m)

/-- The actual quotient restriction gives an open Torus window and the original relative H₂ equivalence of its center-complement pair. -/
theorem exists_actual_torus_window_relative_h2_equiv :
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
                              (⟨e, e.continuous⟩ : ContinuousMap U J) heA := by
  obtain ⟨δ, hδ, hproducer⟩ := ActualTenRelativeH2.exists_actual_relative_h2_map_equality m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hsmall
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps⟩ :=
      hproducer ε hε hεle hsmall
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps, ?_⟩
  let Q : ℝ × ℝ → TargetLinkingGaussMap.Torus := fun q =>
    ((q.1 : TargetLinkingGaussMap.LoopCircle), (q.2 : TargetLinkingGaussMap.LoopCircle))
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let J : Set TargetLinkingGaussMap.Torus := Q '' U
  let E : OpenPartialHomeomorph (ℝ × ℝ) TargetLinkingGaussMap.Torus :=
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).prod
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0)
  have hUsub : U ⊆ E.source := by
    intro q hq
    have hw := hwin hq
    change q.1 ∈ Ioo (0 : ℝ) (0 + 1) ∧ q.2 ∈ Ioo (0 : ℝ) (0 + 1)
    constructor
    · constructor <;> linarith [hw.1.1, hw.1.2]
    · constructor <;> linarith [hw.2.1, hw.2.2]
  have himage : E '' U = J := rfl
  have hJ : IsOpen J := himage ▸ E.isOpen_image_of_subset_source hU hUsub
  let e : U ≃ₜ J := E.homeomorphOfImageSubsetSource hUsub rfl
  have heq (q : U) : (e q : TargetLinkingGaussMap.Torus) = Q q.val := rfl
  let a : U := ⟨(S 0, V rstar), ha⟩
  have hea : (e a : TargetLinkingGaussMap.Torus) = Q (S 0, V rstar) := heq a
  let C : Set J := {q | q.val ≠ Q (S 0, V rstar)}
  have heA : MapsTo e A C := by
    intro q hq
    change q.val ≠ (S 0, V rstar) at hq
    change (e q : TargetLinkingGaussMap.Torus) ≠ Q (S 0, V rstar)
    intro hecenter
    have heqa : e q = e a := by
      apply Subtype.ext
      exact hecenter.trans hea.symm
    have hqa : q = a := e.injective heqa
    have hqcenter : q.val = (S 0, V rstar) := congrArg (fun x : U => x.val) hqa
    exact hq hqcenter
  have heA' : MapsTo e.symm C A := by
    intro q hq
    change q.val ≠ Q (S 0, V rstar) at hq
    change (e.symm q).val ≠ (S 0, V rstar)
    intro hecenter
    have heqa : e.symm q = a := Subtype.ext hecenter
    have hqa : q = e a := by
      calc
        q = e (e.symm q) := (e.apply_symm_apply q).symm
        _ = e a := congrArg e heqa
    have hqcenter : q.val = Q (S 0, V rstar) :=
      (congrArg (fun x : J => x.val) hqa).trans hea
    exact hq hqcenter
  let I : integralRelativeHomology 2 A ≅ integralRelativeHomology 2 C :=
    integralRelativeHomologyHomeomorphIso 2 e A C heA heA'
  refine ⟨hJ, e, heq, a, rfl, hea, heA, heA', I.toLinearEquiv, ?_⟩
  calc
    I.toLinearEquiv.toLinearMap = I.hom.hom := CategoryTheory.Iso.toLinearMap_toLinearEquiv I
    _ = integralRelativeHomologyMap 2 (⟨e, e.continuous⟩ : ContinuousMap U J) heA :=
      integralRelativeHomologyHomeomorphIso_hom 2 e A C heA heA'

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTorusWindow

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTorusWindow.exists_actual_torus_window_relative_h2_equiv
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTorusWindow.exists_actual_torus_window_relative_h2_equiv
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenTorusWindow.exists_actual_torus_window_relative_h2_equiv
