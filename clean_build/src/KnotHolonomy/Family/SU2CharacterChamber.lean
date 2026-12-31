import KnotHolonomy.Family.RileyRelatorDetection
import KnotHolonomy.RileyChamber

/-!
# A single noncommuting SU(2) character in the small chamber

This theorem concerns every actual homomorphism from the literal presented
group, not merely the constructed example. The scalar root and unitary
normalization are derived from its relation and noncommutation. It does not
identify this quotient with the fundamental group of the actual knot exterior,
nor does a simple polynomial root alone assert gauge-theoretic nondegeneracy.
-/

set_option autoImplicit false
noncomputable section
namespace KnotHolonomy.Family.SU2CharacterChamber
open CPresentation
abbrev SU2 := SU2Characters.SU2
abbrev CMatrix := SU2Characters.CMatrix

/-- Conjugacy here is an equality of actual group homomorphisms. -/
def conjugateRepresentation {m : ℕ} (Q : SU2) (ρ : Presented m →* SU2) :
    Presented m →* SU2 := (MulAut.conj Q).symm.toMonoidHom.comp ρ

@[simp] theorem conjugateRepresentation_apply {m : ℕ} (Q : SU2)
    (ρ : Presented m →* SU2) (g : Presented m) :
    conjugateRepresentation Q ρ g = Q⁻¹ * ρ g * Q := rfl

/-- Once its mixed trace equals the root, an actual quotient representation
is conjugate to the explicitly constructed one on every group element. -/
theorem conjugate_to_root_representation (m : ℕ) (hm : 2 ≤ m)
    (θ y : ℝ) (hzero : 0 < θ) (hhalf : θ ≤ Real.pi / 2)
    (hlower : 4 * Real.cos θ ^ 2 - 2 < y) (hupper : y < 2)
    (hF : rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0)
    (ρ : Presented m →* SU2)
    (htrace : (ρ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ))
    (hmixed : SU2PhysicalStrip.mixedTraceReal (ρ (meridian m))
      (ρ (secondGenerator m)) = y) :
    ∃ Q : SU2, conjugateRepresentation Q ρ =
      SU2Representation.physicalRepresentation m hm θ y hzero hhalf hlower hupper hF := by
  have htraceB := (RileyRelatorDetection.generator_trace_eq m ρ).trans htrace
  have hmix : ((ρ (meridian m) * (ρ (secondGenerator m))⁻¹ : SU2) : CMatrix).trace =
      (y : ℂ) := by
    rw [SU2PhysicalStrip.mixed_trace_real, hmixed]
  obtain ⟨Q, hA, hB⟩ := SU2NormalForm.exists_pair_normal_form
    (ρ (meridian m)) (ρ (secondGenerator m)) hzero hhalf hlower hupper htrace htraceB hmix
  refine ⟨Q, PresentedGroup.ext ?_⟩
  intro g
  cases g
  · change Q⁻¹ * ρ (meridian m) * Q =
      SU2Representation.physicalRepresentation m hm θ y hzero hhalf hlower hupper hF
        (meridian m)
    simpa only [SU2Representation.physicalRepresentation,
      SU2Representation.representation_meridian] using hA
  · change Q⁻¹ * ρ (secondGenerator m) * Q =
      SU2Representation.physicalRepresentation m hm θ y hzero hhalf hlower hupper hF
        (secondGenerator m)
    simpa only [SU2Representation.physicalRepresentation,
      SU2Representation.representation_secondGenerator] using hB

/-- There is exactly one conjugacy class of noncommuting actual quotient
representations with this meridian trace throughout the open-birth chamber.
Both existence and the comparison with every such representation are proved. -/
theorem exists_unique_noncommuting_character (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hbirth : Real.arcsin (1 / (2 * (m : ℝ))) < θ)
    (hθhi : θ ≤ 1 / (m : ℝ)) :
    ∃ ρ₀ : Presented m →* SU2,
      (ρ₀ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ) ∧
      ρ₀ (meridian m) * ρ₀ (secondGenerator m) ≠
        ρ₀ (secondGenerator m) * ρ₀ (meridian m) ∧
      ∀ ρ : Presented m →* SU2,
        (ρ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ) →
        ρ (meridian m) * ρ (secondGenerator m) ≠
          ρ (secondGenerator m) * ρ (meridian m) →
        ∃ Q : SU2, conjugateRepresentation Q ρ = ρ₀ := by
  have hzero := (rileyF_upper_neg_of_birth_lt m hm hbirth hθhi).1
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hprod : θ * (m : ℝ) ≤ 1 := (le_div_iff₀ hmpos).mp hθhi
  have hhalf : θ ≤ Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨y, ⟨hy, hF⟩, hunique⟩ := riley_existsUnique_physical_root m hm hbirth hθhi
  let ρ₀ := SU2Representation.physicalRepresentation m hm θ y hzero hhalf hy.1 hy.2 hF
  refine ⟨ρ₀, ?_, ?_, ?_⟩
  · change (SU2Representation.representation m hm θ y hzero hhalf _ hF
      (meridian m) : CMatrix).trace = _
    rw [SU2Representation.representation_meridian]
    exact SU2Characters.meridianMatrix_trace θ
  · exact SU2Representation.representation_noncommute m hm θ y hzero hhalf _ hF
  · intro ρ htrace hnon
    have hroot := RileyRelatorDetection.noncommuting_representation_physical_root
      m hm ρ θ hzero hhalf htrace hnon
    have hyρ := hunique _ hroot
    exact conjugate_to_root_representation m hm θ y hzero hhalf hy.1 hy.2 hF ρ htrace hyρ

/-- The scalar coordinate of every actual noncommuting representation is a
simple full Riley root. This is algebraic simplicity, not an asserted
identification with a singular flat-connection deformation complex. -/
theorem noncommuting_character_simple_root (m : ℕ) (hm : 2 ≤ m)
    (ρ : Presented m →* SU2) (θ : ℝ) (hzero : 0 < θ)
    (hθhi : θ ≤ 1 / (m : ℝ))
    (htrace : (ρ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ))
    (hnon : ρ (meridian m) * ρ (secondGenerator m) ≠
      ρ (secondGenerator m) * ρ (meridian m)) :
    deriv (rileyF (m : ℤ) (4 * Real.cos θ ^ 2))
      (SU2PhysicalStrip.mixedTraceReal (ρ (meridian m)) (ρ (secondGenerator m))) < 0 := by
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hprod : θ * (m : ℝ) ≤ 1 := (le_div_iff₀ hmpos).mp hθhi
  have hhalf : θ ≤ Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨hy, hF⟩ := RileyRelatorDetection.noncommuting_representation_physical_root
    m hm ρ θ hzero hhalf htrace hnon
  exact rileyF_deriv_neg_at_physical_root m hm hzero hθhi hy hF

end KnotHolonomy.Family.SU2CharacterChamber