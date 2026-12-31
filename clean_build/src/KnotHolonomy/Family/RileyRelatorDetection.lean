import KnotHolonomy.Family.SU2Representation
import KnotHolonomy.Family.SU2PhysicalStrip

/-!
# Detecting the Riley root from an actual quotient representation

The quotient relation, transported by an actual group homomorphism, forces
its normalized matrices to satisfy the scalar Riley equation. Together with
the constructed unitary representation this proves a necessary-and-sufficient
algebraic representation criterion. No exterior identification is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace KnotHolonomy.Family.RileyRelatorDetection

open CPresentation
abbrev CGL := SU2Representation.CGL
abbrev SU2 := SU2Characters.SU2
abbrev CMatrix := SU2Characters.CMatrix

/-- The actual quotient word is the product of its two actual generator images. -/
theorem presentedWord_eq (m : ℕ) :
    presentedWord m =
      (meridian m * (secondGenerator m)⁻¹)^m *
      ((meridian m)⁻¹ * secondGenerator m)^m := by
  simp [presentedWord, word, meridian, secondGenerator, PresentedGroup.of]

/-- A genuine quotient representation with normalized generators forces F=0. -/
theorem rileyF_of_representation (m : ℕ) (hm : 2 ≤ m)
    (M N : ℂ) (X y : ℝ) (hMN : M * N = 1)
    (hX : (M + N)^2 = (X : ℂ)) (ρ : Presented m →* CGL)
    (hA : ρ (meridian m) = matrixAUnit M N hMN)
    (hB : ρ (secondGenerator m) = matrixBUnit M N (y : ℂ) hMN) :
    rileyF (m : ℤ) X y = 0 := by
  have hw : (ρ (presentedWord m) : CMatrix) = rileyMatrixWord m M N (y : ℂ) := by
    rw [presentedWord_eq]
    simp only [map_mul, map_pow, map_inv, hA, hB, Units.val_mul,
      Units.val_pow_eq_pow_val, matrixAUnit_val, matrixAUnit_inv_val,
      matrixBUnit_val, matrixBUnit_inv_val, rileyMatrixWord]
  have hr := congrArg ρ (relation m)
  simp only [map_mul, map_pow, hA, hB] at hr
  have hmatrix := congrArg (fun g : CGL => (g : CMatrix)) hr
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, matrixAUnit_val,
    matrixBUnit_val, hw] at hmatrix
  exact (riley_complex_matrix_relation_iff m hm M N X y hMN hX).mp hmatrix

/-- For the actual physical unitary pair, a quotient homomorphism is equivalent
 to the scalar root condition. Its relation is not an extra hypothesis. -/
theorem rileyF_iff_unitary_representation (m : ℕ) (hm : 2 ≤ m)
    (θ y : ℝ) (hzero : 0 < θ) (hhalf : θ ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate θ y| < 1) :
    rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0 ↔
      ∃ ρ : Presented m →* SU2,
        ρ (meridian m) = SU2Characters.meridian θ ∧
        ρ (secondGenerator m) = SU2Characters.partner θ y hq := by
  constructor
  · intro hF
    refine ⟨SU2Representation.representation m hm θ y hzero hhalf hq hF, ?_, ?_⟩
    · exact SU2Representation.representation_meridian m hm θ y hzero hhalf hq hF
    · exact SU2Representation.representation_secondGenerator m hm θ y hzero hhalf hq hF
  · rintro ⟨ρ, hA, hB⟩
    let P := SU2Characters.normalizingGL θ y hzero hhalf hq
    let σ : Presented m →* CGL := (SU2Representation.normalizedEmbedding P).comp ρ
    apply rileyF_of_representation m hm (diagonalMeridian θ) (diagonalMeridian θ)⁻¹
      (4 * Real.cos θ ^ 2) y (mul_inv_cancel₀ (diagonalMeridian_ne_zero θ))
      (diagonalMeridian_trace_parameter θ) σ
    · simpa only [σ, MonoidHom.comp_apply, hA,
        SU2Representation.generators, CPresentation.matrixGenerators] using
        SU2Representation.normalized_generators θ y hzero hhalf hq Generator.a
    · simpa only [σ, MonoidHom.comp_apply, hB,
        SU2Representation.generators, CPresentation.matrixGenerators] using
        SU2Representation.normalized_generators θ y hzero hhalf hq Generator.b

/-- The actual quotient relation forces the two generator traces to agree. -/
theorem generator_trace_eq (m : ℕ) (ρ : Presented m →* SU2) :
    (ρ (secondGenerator m) : CMatrix).trace = (ρ (meridian m) : CMatrix).trace := by
  let W : SU2 := ρ (presentedWord m)^m
  have hr : ρ (meridian m) * W = W * ρ (secondGenerator m) := by
    simpa only [W, map_mul, map_pow] using congrArg ρ (relation m)
  have hc : W⁻¹ * ρ (meridian m) * W = ρ (secondGenerator m) := by
    calc
      _ = W⁻¹ * (ρ (meridian m) * W) := mul_assoc _ _ _
      _ = W⁻¹ * (W * ρ (secondGenerator m)) := by rw [hr]
      _ = ρ (secondGenerator m) := by simp
  simpa only [hc] using SU2NormalForm.trace_conjugate W (ρ (meridian m))

/-- Normalizing any actual unitary quotient representation in the strict
physical strip derives the scalar Riley equation, including its real trace
parameter. A classification or scalar root is not assumed. -/
theorem rileyF_of_physical_representation (m : ℕ) (hm : 2 ≤ m)
    (ρ : Presented m →* SU2) (θ y : ℝ)
    (hzero : 0 < θ) (hhalf : θ ≤ Real.pi / 2)
    (hlower : 4 * Real.cos θ ^ 2 - 2 < y) (hupper : y < 2)
    (htrace : (ρ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ))
    (hmixed : ((ρ (meridian m) * (ρ (secondGenerator m))⁻¹ : SU2) : CMatrix).trace =
      (y : ℂ)) :
    rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0 := by
  have htraceB : (ρ (secondGenerator m) : CMatrix).trace = (2 * Real.cos θ : ℝ) :=
    (generator_trace_eq m ρ).trans htrace
  obtain ⟨Q, hA, hB⟩ := SU2NormalForm.exists_pair_normal_form
    (ρ (meridian m)) (ρ (secondGenerator m)) hzero hhalf hlower hupper htrace htraceB hmixed
  apply (rileyF_iff_unitary_representation m hm θ y hzero hhalf
    (SU2Characters.coordinate_abs_lt_one hzero hhalf hlower hupper)).mpr
  refine ⟨(MulAut.conj Q).symm.toMonoidHom.comp ρ, ?_, ?_⟩
  · exact hA
  · exact hB
/-- Every noncommuting actual quotient representation has a physical Riley
root. The mixed trace, strict strip and equation are all derived. -/
theorem noncommuting_representation_physical_root (m : ℕ) (hm : 2 ≤ m)
    (ρ : Presented m →* SU2) (θ : ℝ)
    (hzero : 0 < θ) (hhalf : θ ≤ Real.pi / 2)
    (htrace : (ρ (meridian m) : CMatrix).trace = (2 * Real.cos θ : ℝ))
    (hnon : ρ (meridian m) * ρ (secondGenerator m) ≠
      ρ (secondGenerator m) * ρ (meridian m)) :
    let y := SU2PhysicalStrip.mixedTraceReal (ρ (meridian m)) (ρ (secondGenerator m))
    y ∈ Set.Ioo (4 * Real.cos θ ^ 2 - 2) 2 ∧
      rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0 := by
  have htraceB := (generator_trace_eq m ρ).trans htrace
  obtain ⟨hmixed, hlo, hhi⟩ := SU2PhysicalStrip.noncommuting_physical_strip
    (ρ (meridian m)) (ρ (secondGenerator m)) hzero hhalf htrace htraceB hnon
  exact ⟨⟨hlo, hhi⟩,
    rileyF_of_physical_representation m hm ρ θ _ hzero hhalf hlo hhi htrace hmixed⟩
end KnotHolonomy.Family.RileyRelatorDetection