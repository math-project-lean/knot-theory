import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCubeClosedCochainValue

/-! The original normal-first AW survivors, with coefficients in the original
rational coefficient field. The base output is module-valued, so this is the
full local chain reduction, rather than merely a scalar fitted to its value.
The four-dimensional and two-dimensional statements retain the original
cube simplex maps, source order, and separate shuffle computations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05

open PD04

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The actual 4+4 cube permutations reduce to the independent permutations
of its normal and base blocks. All mixed fronts vanish on the original
punctured-normal support; no assumption is made about the base chain. -/
theorem normalFirst44_chain
    (L : RawFourSimplex → ℚ) (B : RawFourSimplex → M)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0) :
    (∑ π : permN 8, (((Equiv.Perm.sign π : ℤ) : ℚ) *
      L (awProjected44 π false)) • B (awProjected44 π true)) =
    (∑ π : permN 4, (((Equiv.Perm.sign π : ℤ) : ℚ) *
      L (cubeSimplexValue 4 π))) •
    (∑ π : permN 4, (((Equiv.Perm.sign π : ℤ) : ℚ)) •
      B (cubeSimplexValue 4 π)) := by
  let F := fun π : permN 8 =>
    ((((Equiv.Perm.sign π : ℤ) : ℚ)) * L (awProjected44 π false)) •
      B (awProjected44 π true)
  change ∑ π, F π = _
  have miss : ∀ π, (∃ i : Fin 4, 4 ≤ (π.symm (Fin.castAdd 4 i)).val) →
      F π = 0 := by
    rintro π ⟨i, hi⟩
    have z := outside (awProjected44 π false) (fun t ht => by
      have eq := missed_projected44 π hi t
      rw [ht] at eq
      change (0 : ℝ) = -1 at eq
      norm_num at eq)
    simp [F, z]
  rw [sum_preserved_blocks 4 4 F miss]
  have val (w : permN 4 × permN 4) :
      F (blockPerm 4 4 w) =
        ((((Equiv.Perm.sign w.1 : ℤ) : ℚ)) * L (cubeSimplexValue 4 w.1)) •
        ((((Equiv.Perm.sign w.2 : ℤ) : ℚ)) • B (cubeSimplexValue 4 w.2)) := by
    unfold F
    rw [blockPerm_sign 4 4 w,
      show awProjected44 (blockPerm 4 4 w) false = cubeSimplexValue 4 w.1 from
        funext (preserved_projected44 w false),
      show awProjected44 (blockPerm 4 4 w) true = cubeSimplexValue 4 w.2 from
        funext (preserved_projected44 w true)]
    rw [Int.cast_mul, smul_smul]
    congr 1
    ring
  simp_rw [val]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.smul_sum]
  rw [← Finset.sum_smul]

/-- Literal coefficient one for the original 4+4 AW cap, when the very
same normal cocycle has positive cube normalization. -/
theorem normalFirst44_chain_normalized
    (L : RawFourSimplex → ℚ) (B : RawFourSimplex → M)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0)
    (one : (∑ π : permN 4, (((Equiv.Perm.sign π : ℤ) : ℚ) *
      L (cubeSimplexValue 4 π))) = 1) :
    (∑ π : permN 8, (((Equiv.Perm.sign π : ℤ) : ℚ) *
      L (awProjected44 π false)) • B (awProjected44 π true)) =
    ∑ π : permN 4, (((Equiv.Perm.sign π : ℤ) : ℚ)) • B (cubeSimplexValue 4 π) := by
  rw [normalFirst44_chain L B outside, one, one_smul]

/-- The distinct 2+2 calculation uses the original 24 signed four-cube
simplices, indexed by six shuffles and the two internal orientations. -/
theorem normalFirst22_chain
    (L : RawTriangle → ℚ) (B : RawTriangle → M)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0) :
    (∑ u : Shuffle22Index,
      ((((blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1 : ℤ)) : ℚ) *
        L (cube22Face u false)) • B (cube22Face u true)) =
    (L (trueTriangle false) - L (trueTriangle true)) •
      (B (trueTriangle false) - B (trueTriangle true)) := by
  have row (s : Fin 6) (a b : Bool) :
      (((blockSign a * blockSign b * shuffleSign22 s : ℤ) : ℚ) *
        L (cube22Face (s, a, b) false)) • B (cube22Face (s, a, b) true) =
      if s = 0 then
        (((blockSign a * blockSign b : ℤ) : ℚ) * L (trueTriangle a)) •
          B (trueTriangle b)
      else 0 := by
    by_cases h : s = 0
    · subst s
      have F : cube22Face (0, a, b) false = trueTriangle a :=
        funext (straight_face_original _ rfl false)
      have G : cube22Face (0, a, b) true = trueTriangle b :=
        funext (straight_face_original _ rfl true)
      simp [F, G, shuffleSign22]
    · obtain ⟨i, hi⟩ := mixed_front_outside_support (s, a, b) h
      have hz := outside (cube22Face (s, a, b) false) (fun t ht => by
        have q := hi t
        rw [ht] at q
        change (0 : ℝ) = -1 at q
        norm_num at q)
      simp [h, hz]
  simp only [Shuffle22Index, Fintype.sum_prod_type, row]
  simp [Fin.sum_univ_succ, Fintype.sum_bool, blockSign, sub_smul, smul_sub]
  abel

/-- The same positive rank-two normal cocycle yields exactly the original
positive base square, without using a degree-four Thom class. -/
theorem normalFirst22_chain_normalized
    (L : RawTriangle → ℚ) (B : RawTriangle → M)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0)
    (one : L (trueTriangle false) - L (trueTriangle true) = 1) :
    (∑ u : Shuffle22Index,
      (((blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1 : ℤ) : ℚ) *
        L (cube22Face u false)) • B (cube22Face u true)) =
      B (trueTriangle false) - B (trueTriangle true) := by
  rw [normalFirst22_chain L B outside, one, one_smul]

#print axioms normalFirst44_chain
#print axioms normalFirst44_chain_normalized
#print axioms normalFirst22_chain
#print axioms normalFirst22_chain_normalized

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
