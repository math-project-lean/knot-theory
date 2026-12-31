import KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.NormNum

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
  (closedGraph)
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
  (Axial)
open KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
  (closed_end_graph_has_symmetric_physical_curl)
open KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
  (axial_cut_has_its_physical_six_coordinates)

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral

private theorem sign_sq (side : Bool) : ASDGeometry.endTimeSign side ^ 2 = 1 := by
  cases side <;> norm_num [ASDGeometry.endTimeSign]

/-- The graph projection acts on an actual graph-valued profile,
before taking any representatives in the product. -/
private theorem projection_memLp {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : X →L[ℝ] H) (a : ℝ → X) (ha : MemLp a 2 Axial)
    (U : ℝ → H) (hU : ∀ t, R (a t) = U t) :
    MemLp U 2 Axial := by
  have heq : R ∘ a = U := funext hU
  rw [← heq]
  exact R.comp_memLp' ha

/-- Equality of profiles holds at each time in the spatial L² space.
It therefore also identifies both scalar time integrands pointwise. -/
private theorem projection_integrals {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W U' W' : ℝ → H)
    (hU : ∀ t, U' t = U t) (hW : ∀ t, W' t = W t)
    (c d : ℝ → ℝ) (hi : ℝ) :
    let old := fun t => 2 * ‖U t‖ ^ 2
    let fresh := fun t => 2 * inner ℝ (c t • U t - d t • W t) (c t • U t)
    let old' := fun t => 2 * ‖U' t‖ ^ 2
    let fresh' := fun t => 2 * inner ℝ (c t • U' t - d t • W' t) (c t • U' t)
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh' t ∂Axial) = ∫ t, old' t ∂Axial) →
    (∫ t, fresh' t ∂Axial) = (∫ t, old' t ∂Axial) →
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial) ∧
    (∫ t, fresh t ∂Axial) = (∫ t, old t ∂Axial) := by
  obtain rfl : U' = U := funext hU
  obtain rfl : W' = W := funext hW
  intro old fresh old' fresh' hT hfull
  exact ⟨hT, hfull⟩

/-- Choose one cut before choosing the end, the sign or either profile.
The witnesses on the product are fixed once and used for every terminal time. -/
theorem closed_end_cut_preserves_its_physical_six_coordinate_integral :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ (K : Representative) (n : ℕ), 0 < n → ∀ (hn : (n : ℝ) ≠ 0) (side : Bool),
    let B := Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let V := EuclideanSpace ℝ (Fin 3)
    let H := Lp V 2 μ
    let X := ↥(closedGraph K n hn)
    let σ := ASDGeometry.endTimeSign side
    ∀ a β : ℝ → X, MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    let U : ℝ → H := fun t => (WithLp.ofLp (a t).val).1
    let W : ℝ → H := fun t => (WithLp.ofLp (β t).val).1
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = U t q 0 ∧
      J (2,0) - J (0,2) = U t q 1 ∧
      J (0,1) - J (1,0) = U t q 2) →
    ∃ A B₀ : ℝ × B → V,
      StronglyMeasurable A ∧ MemLp A 2 (Axial.prod μ) ∧
      StronglyMeasurable B₀ ∧ MemLp B₀ 2 (Axial.prod μ) ∧
      (∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p) ∧
      let V₂ := EuclideanSpace ℝ (Fin 6)
      let six : V → V → V₂ := fun u v =>
        WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
      let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
        (by intro i; fin_cases i <;> rfl)
      let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
      let c := fun t => 1 - χ t
      let old := fun z => six (A z) (A z)
      let η := fun z : ℝ × B =>
        six (c z.1 • A z - (σ * χ' z.1) • B₀ z) (c z.1 • A z)
      let Q := fun z => inner ℝ (η z) (J (η z))
      MemLp old 2 (Axial.prod μ) ∧ MemLp η 2 (Axial.prod μ) ∧
      (∀ z, z.1 ≤ lo → η z = old z) ∧ (∀ z, hi ≤ z.1 → η z = 0) ∧
      Integrable Q (Axial.prod μ) ∧ Integrable (fun z => ‖old z‖ ^ 2) (Axial.prod μ) ∧
      (∫ z, Q z ∂(Axial.prod μ)) = (∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) ∧
      (∀ T ≥ hi, (∫ z, Q z ∂((Axial.restrict (Ioc 1 T)).prod μ)) =
        ∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) := by
  intro lo hi hlo hlt
  obtain ⟨χ, χ', hχ, hd, hc, hrange, hl, hr, hcut⟩ :=
    closed_end_graph_has_symmetric_physical_curl lo hi hlo hlt
  refine ⟨χ, χ', hχ, hd, hc, hrange, hl, hr, ?_⟩
  intro K n hnpos hn side B μ V H X σ a β ha hβ hstep U W hrows
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hnReal
  let : IsSeparable μ := by infer_instance
  obtain ⟨R, C, hR, _, _, hpair⟩ := hcut K n hnpos hn
  have hU (t : ℝ) : R (a t) = U t := hR (a t)
  have hW (t : ℝ) : R (β t) = W t := hR (β t)
  have hUa := projection_memLp R a ha U hU
  have hWβ := projection_memLp R β hβ W hW

  -- The three curl coordinates in the input use the physical value of a.
  -- Rewrite the whole spatial class first, with no pointwise choice for R.
  have hcurl : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = R (a t) q 0 ∧
      J (2,0) - J (0,2) = R (a t) q 1 ∧
      J (0,1) - J (1,0) = R (a t) q 2 := by
    filter_upwards [hrows] with t ht
    rw [hU t]
    exact ht
  obtain ⟨_, _, _, hT, hfull⟩ :=
    hpair σ (sign_sq side) a β ha hβ hstep hcurl
  let c := fun t => 1 - χ t
  let d := fun t => σ * χ' t
  obtain ⟨hT', hfull'⟩ :=
    projection_integrals U W (fun t => R (a t)) (fun t => R (β t))
      hU hW c d hi hT hfull

  -- Fix the same A and B₀ for both product integrals.
  obtain ⟨A, B₀, hAm, hA, hBm, hB, hrep, hold, hη, hleft, hright, hQ, hnorm,
      hcross, he, hs⟩ :=
    axial_cut_has_its_physical_six_coordinates U W hUa hWβ σ lo hi hlo hlt
      χ χ' hχ hd hc hrange hl hr
  refine ⟨A, B₀, hAm, hA, hBm, hB, hrep, ?_⟩
  intro V₂ six perm J c₀ old η Q
  refine ⟨hold, hη, hleft, hright, hQ, hnorm, ?_, ?_⟩
  · exact hcross.trans (hfull'.trans he.symm)
  · intro T hThi
    exact (hs T).trans ((hT' T hThi).trans he.symm)

private theorem checkedExpected :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ (K : Representative) (n : ℕ), 0 < n → ∀ (hn : (n : ℝ) ≠ 0) (side : Bool),
    let B := Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let V := EuclideanSpace ℝ (Fin 3)
    let H := Lp V 2 μ
    let X := ↥(closedGraph K n hn)
    let σ := ASDGeometry.endTimeSign side
    ∀ a β : ℝ → X, MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    let U : ℝ → H := fun t => (WithLp.ofLp (a t).val).1
    let W : ℝ → H := fun t => (WithLp.ofLp (β t).val).1
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = U t q 0 ∧
      J (2,0) - J (0,2) = U t q 1 ∧
      J (0,1) - J (1,0) = U t q 2) →
    ∃ A B₀ : ℝ × B → V,
      StronglyMeasurable A ∧ MemLp A 2 (Axial.prod μ) ∧
      StronglyMeasurable B₀ ∧ MemLp B₀ 2 (Axial.prod μ) ∧
      (∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p) ∧
      let V₂ := EuclideanSpace ℝ (Fin 6)
      let six : V → V → V₂ := fun u v =>
        WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
      let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
        (by intro i; fin_cases i <;> rfl)
      let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
      let c := fun t => 1 - χ t
      let old := fun z => six (A z) (A z)
      let η := fun z : ℝ × B =>
        six (c z.1 • A z - (σ * χ' z.1) • B₀ z) (c z.1 • A z)
      let Q := fun z => inner ℝ (η z) (J (η z))
      MemLp old 2 (Axial.prod μ) ∧ MemLp η 2 (Axial.prod μ) ∧
      (∀ z, z.1 ≤ lo → η z = old z) ∧ (∀ z, hi ≤ z.1 → η z = 0) ∧
      Integrable Q (Axial.prod μ) ∧ Integrable (fun z => ‖old z‖ ^ 2) (Axial.prod μ) ∧
      (∫ z, Q z ∂(Axial.prod μ)) = (∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) ∧
      (∀ T ≥ hi, (∫ z, Q z ∂((Axial.restrict (Ioc 1 T)).prod μ)) =
        ∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) := closed_end_cut_preserves_its_physical_six_coordinate_integral

end KnotHolonomy.ProofExecution20261113.OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral
