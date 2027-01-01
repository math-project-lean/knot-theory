import P053FiniteFibreExhaustion
import P053PartialChartImageMeasure

/-! Actual chart points exhaust a globally enumerated finite fibre.
This is a general finite-set argument; the geometric applications supply
their original deck action, inverse chart and commuting-square equations. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function MeasureTheory

namespace P053.PartialChartFibreExhaustion

theorem source_fibre_complete {G X Y B : Type*} [Finite G]
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (π : X → B) (ρ : Y → B)
    (D : G → Y → Y) (A : G → X → X)
    (hDmem : ∀ g, ∀ z ∈ e.target, D g z ∈ e.target)
    (hDread : ∀ g, ∀ z ∈ e.target, ρ (D g z) = ρ z)
    (hread : ∀ p ∈ e.source, ρ (e p) = π p)
    (hfibre : ∀ p q, π p = π q → ∃ g, A g p = q)
    (p : X) (hp : p ∈ e.source) (hfree : Injective (fun g => D g (e p))) :
    ∀ q, π q = π p → q ∈ e.source := by
  let L : G → X := fun g => e.symm (D g (e p))
  have hLmem (g : G) : L g ∈ e.source :=
    e.map_target (hDmem g (e p) (e.map_source hp))
  have hLread (g : G) : e (L g) = D g (e p) :=
    e.right_inv (hDmem g (e p) (e.map_source hp))
  have hLinj : Injective L := by
    intro g h he
    apply hfree
    exact (hLread g).symm.trans ((congrArg e he).trans (hLread h))
  have hLπ (g : G) : π (L g) = π p := by
    calc
      π (L g) = ρ (e (L g)) := (hread (L g) (hLmem g)).symm
      _ = ρ (D g (e p)) := congrArg ρ (hLread g)
      _ = ρ (e p) := hDread g (e p) (e.map_source hp)
      _ = π p := hread p hp
  have hfull := P053.FiniteFibreExhaustion.fibre_eq_range π (π p) L (fun g => A g p)
    hLinj hLπ (fun q hq => hfibre p q hq.symm)
  intro q hq
  have hqL : q ∈ range L := by rw [← hfull]; exact hq
  obtain ⟨g,rfl⟩ := hqL
  exact hLmem g

theorem saturation_of_fibre_complete {X B : Type*} (π : X → B) (U : Set X)
    (hfull : ∀ p ∈ U, ∀ q, π q = π p → q ∈ U) :
    π ⁻¹' (π '' U) = U := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,he⟩
    exact hfull p hp q he.symm
  · intro p hp
    exact ⟨p,hp,rfl⟩

/-- Restriction of the original global pushforward follows from the
proved fibre equality; no multiplicity adjustment is inserted. -/
theorem measure_restrict_image {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (π : X → B) (μ : Measure X) (hπ : Measurable π) (U : Set X)
    (himage : MeasurableSet (π '' U))
    (hfull : ∀ p ∈ U, ∀ q, π q = π p → q ∈ U) :
    (Measure.map π μ).restrict (π '' U) = Measure.map π (μ.restrict U) := by
  rw [Measure.restrict_map hπ himage,saturation_of_fibre_complete π U hfull]

#print axioms source_fibre_complete
#print axioms saturation_of_fibre_complete
#print axioms measure_restrict_image
end P053.PartialChartFibreExhaustion
