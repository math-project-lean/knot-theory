import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open scoped Topology ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open private coefficient_stage actual_first_order_estimates principalCoefficient
  lowerCoefficient openBox closedBox lattice actual_graph_compact_inclusions from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local notation "End12" => BodyValue →L[ℝ] BodyValue
local notation "X" => actualRieszFirstBodyGraph
abbrev ActualBodyGram := Matrix (Fin 4) (Fin 4) ℝ

abbrev actualBodyPrincipalCoefficient (g : ActualBodyGram) (j : Fin 4) : End12 :=
  principalCoefficient g j

abbrev actualBodyReferenceLowerCoefficient (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (g : Model 4 → ActualBodyGram) (Γ : Model 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : Model 4 → Fin 3 → Fin 4 → ℝ) (φ : Model 4 → ℝ) (x : Model 4) : End12 :=
  lowerCoefficient κ g Γ Aref φ x

/-- The original rank-one first graph has the actual primal estimate with its
same compact zeroth read. This does not require an inverse output to belong
to the original native source. -/
theorem same_actual_periodic_primal_has_its_original_compact_remainder_estimate
    (A : Fin 4 → Model 4 → End12) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Model 4 → End12) (hB : Continuous B)
    (hsmall : ∀ j x, ‖A j x - actualBodyPrincipalCoefficient 1 j‖ ≤ (1 / 16 : ℝ)) :
    IsCompactOperator actualRieszFirstBodyValue ∧
      ∃ c : ℝ, 0 < c ∧ ∀ u : X,
        ‖u‖ ≤ c * (‖actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB u‖ +
          ‖actualRieszFirstBodyValue u‖) := by
  obtain ⟨_K,_hK,_hp,_hq,c,hc,hBound⟩ := actual_first_order_estimates A hA hsmall B hB
  exact ⟨actual_graph_compact_inclusions.1,c,hc,fun u => (hBound u).1⟩

/-- The fixed physical coefficient extension supplies the actual periodic
primal estimate from the very same gram/Christoffel/smooth-reference/weight
data. The rough perturbation is not treated as smooth. The native read and
the normalized physical cell remain explicit connection obligations. -/
theorem same_physical_reference_coefficients_supply_their_actual_periodic_primal_estimate
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U K : Set (Model 4)) (g : Model 4 → ActualBodyGram)
      (Γ : Model 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : Model 4 → Fin 3 → Fin 4 → ℝ) (φ : Model 4 → ℝ),
      IsOpen U → IsCompact K → K ⊆ U → U ⊆ physicalOpenBox →
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ Aref U →
      ContDiffOn ℝ ∞ φ U →
      (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
      ∃ θ : Model 4 → ℝ,
        ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
        (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : Model 4 | θ x = 1} ∧
      ∃ (A : Fin 4 → Model 4 → End12) (B : Model 4 → End12),
        (∃ hA : ∀ j, ContDiff ℝ ∞ (A j), ∃ hB : ContDiff ℝ ∞ B,
          (∀ (n : Fin 4 → ℤ) x,
            (∀ j, A j (x + lattice n) = A j x) ∧ B (x + lattice n) = B x) ∧
          (∀ x ∈ K,
            (∀ j, A j x = actualBodyPrincipalCoefficient (g x) j) ∧
              B x = actualBodyReferenceLowerCoefficient κ g Γ Aref φ x) ∧
          (∀ j x, ‖A j x - actualBodyPrincipalCoefficient 1 j‖ ≤ (1 / 16 : ℝ)) ∧
          IsCompactOperator actualRieszFirstBodyValue ∧
          ∃ c : ℝ, 0 < c ∧ ∀ u : X,
            ‖u‖ ≤ c * (‖actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous)
              B hB.continuous u‖ + ‖actualRieszFirstBodyValue u‖)) := by
  obtain ⟨δ,hδ,hStage⟩ := coefficient_stage κ
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUb hg hΓ hAref hφ hData
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,hPeriodic,hCoefficients,hSmall⟩ :=
    hStage U K g Γ Aref φ hU hK hKU hUb hg hΓ hAref hφ hData
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,hPeriodic,?_,hSmall,?_⟩
  · intro x hx
    have hxBox : x ∈ closedBox := by
      intro j
      exact ⟨(hUb (hKU hx) j).1.le,(hUb (hKU hx) j).2.le⟩
    have hθmem : x ∈ {z : Model 4 | θ z = 1} := interior_subset (hθ1 hx)
    have hθx : θ x = 1 := hθmem
    have h := hCoefficients x hxBox
    constructor
    · intro j
      rw [h.1 j,hθx,one_smul]
      change principalCoefficient 1 j +
        (principalCoefficient (g x) j - principalCoefficient 1 j) = _
      abel
    · simpa only [hθx,one_smul] using h.2
  · exact same_actual_periodic_primal_has_its_original_compact_remainder_estimate
      A hA B hB.continuous hSmall

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate
