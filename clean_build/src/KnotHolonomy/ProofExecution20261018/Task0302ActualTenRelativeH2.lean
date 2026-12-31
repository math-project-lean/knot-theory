import KnotHolonomy.ProofExecution20261018.Task0302ActualTenNorthChart
import Mathlib.Topology.Homotopy.Affine

/-! The adopted actual ordered-clock puncture homotopy induces equality of
original relative H₂ maps on the same U-minus-center pair. No excision or degree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenRelativeH2
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertPositivePortMotion OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

/-- Actual relative H₂ maps agree on the internally produced original puncture pair. -/
theorem exists_actual_relative_h2_map_equality :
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
                    integralRelativeHomologyMap 2 F₀ hf = integralRelativeHomologyMap 2 Fswap hs := by
  letI : ContractibleSpace NorthEquatorPlaneZ :=
    (contractible_iff_id_nullhomotopic NorthEquatorPlaneZ).2
      ⟨(0 : NorthEquatorPlaneZ), ⟨ContinuousMap.Homotopy.affine
        (ContinuousMap.id NorthEquatorPlaneZ) (ContinuousMap.const NorthEquatorPlaneZ 0)⟩⟩
  letI : Subsingleton (integralSingularHomology 2 NorthEquatorPlaneZ) :=
    integralSingularHomology_subsingleton_of_contractible 2 (by decide) NorthEquatorPlaneZ
  obtain ⟨δ, hδ, hproducer⟩ :=
    ActualTenNorthChart.exists_actual_ordered_clock_puncture_homotopy m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hsmall
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero⟩ := hproducer ε hε hεle hsmall
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, ?_⟩
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let B : Set NorthEquatorPlaneZ := {0}ᶜ
  have havoid (τ : unitInterval) (q : U) (hq : q ∈ A) : K (τ, q) ∈ B := by
    change K (τ, q) ≠ 0
    intro hz
    change q.val ≠ (S 0, V rstar) at hq
    exact hq ((hzero τ q).mp hz)
  have hf : MapsTo F₀ A B := by
    intro q hq
    simpa only [K.apply_zero] using havoid (0 : unitInterval) q hq
  have hs : MapsTo Fswap A B := by
    intro q hq
    simpa only [K.apply_one] using havoid (1 : unitInterval) q hq
  have hpre : Continuous (fun z : unitInterval × A => (z.1, (z.2 : U))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous (fun z : unitInterval × A => K (z.1, (z.2 : U))) := by
    have hc := K.continuous.comp' hpre
    exact hc.congr (fun _ => rfl)
  let L : (singularPairRestriction F₀ hf).Homotopy (singularPairRestriction Fswap hs) := {
    toFun z := ⟨K (z.1, (z.2 : U)), havoid z.1 (z.2 : U) z.2.property⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := by
      intro q
      apply Subtype.ext
      change K ((0 : unitInterval), (q : U)) = F₀ (q : U)
      exact K.apply_zero (q : U)
    map_one_left := by
      intro q
      apply Subtype.ext
      change K ((1 : unitInterval), (q : U)) = Fswap (q : U)
      exact K.apply_one (q : U) }
  have hrestriction : (singularPairRestriction F₀ hf).Homotopic
      (singularPairRestriction Fswap hs) := ⟨L⟩
  refine ⟨hf, hs, hrestriction, ?_⟩
  exact integralRelativeHomologyMap_eq_of_restriction_homotopic 1 F₀ Fswap A B hf hs hrestriction

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenRelativeH2

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenRelativeH2.exists_actual_relative_h2_map_equality
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenRelativeH2.exists_actual_relative_h2_map_equality
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenRelativeH2.exists_actual_relative_h2_map_equality
