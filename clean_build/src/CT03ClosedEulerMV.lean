import CT03FiniteExactEuler

noncomputable section
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03ClosedEulerMV
open CT03FiniteExactEuler

/-- Literal singular-homology rational Euler characteristic in dimensions zero through four. -/
def rationalEuler (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ k ∈ Finset.range 5, (-1 : ℤ)^k * (Module.finrank ℚ (HC X k) : ℤ)

/-- The exact low and high MV blocks establish finiteness and the closed
Euler characteristic. Every map is the actual singular-homology map of the
open cover. This internal lemma does not prescribe H0(X), H1(X), H3(X), or
H4(X): their contributions are determined together by exactness. -/
theorem actual_cover_euler {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zU1 : IsZero (HC U 1)) (zV1 : IsZero (HC V 1))
    (zU4 : IsZero (HC U 4)) (zV4 : IsZero (HC V 4))
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zV3 : IsZero (HC V 3))
    (rI0 : Module.finrank ℚ (HC ↥(U ∩ V) 0) = 2)
    (rU0 : Module.finrank ℚ (HC U 0) = 1)
    (rV0 : Module.finrank ℚ (HC V 0) = 2)
    (rI3 : Module.finrank ℚ (HC ↥(U ∩ V) 3) = 2)
    (rU3 : Module.finrank ℚ (HC U 3) = 1)
    (r : ℕ) (hX2 : Module.Finite ℚ (HC X 2))
    (rX2 : Module.finrank ℚ (HC X 2) = r) :
    (∀ k, k < 5 → Module.Finite ℚ (HC X k)) ∧
    ((Module.finrank ℚ (HC X 1) : ℤ) - Module.finrank ℚ (HC X 0) = -1) ∧
    ((Module.finrank ℚ (HC X 4) : ℤ) - Module.finrank ℚ (HC X 3) = 1) ∧
    rationalEuler X = (r : ℤ) + 2 := by
  letI : Module.Finite ℚ (HC ↥(U ∩ V) 0) := Module.finite_of_finrank_eq_succ rI0
  letI : Module.Finite ℚ (HC U 0) := Module.finite_of_finrank_eq_succ rU0
  letI : Module.Finite ℚ (HC V 0) := Module.finite_of_finrank_eq_succ rV0
  letI : Module.Finite ℚ (HC ↥(U ∩ V) 3) := Module.finite_of_finrank_eq_succ rI3
  letI : Module.Finite ℚ (HC U 3) := Module.finite_of_finrank_eq_succ rU3
  letI : Subsingleton (HC V 3) := ModuleCat.isZero_iff_subsingleton.mp zV3
  have low := mv_rank_difference ho hp hu 1 0 rfl
    (mv_δ_mono_of_pieces_zero ho hp hu 1 0 rfl zU1 zV1)
    (TopCat.epi_mayerVietorisFromBiprod_zero rationalCoefficient ho hp hu)
  have hig := mv_rank_difference ho hp hu 4 3 rfl
    (mv_δ_mono_of_pieces_zero ho hp hu 4 3 rfl zU4 zV4)
    (mv_g_epi_of_next_mono ho hp hu 3 2 rfl (zI2.isTerminal.mono_from _))
  have hl : (Module.finrank ℚ (HC X 1) : ℤ) - Module.finrank ℚ (HC X 0) = -1 := by
    have h := low.2.2
    rw [rI0,rU0,rV0] at h
    norm_num at h ⊢
    exact h
  have hh : (Module.finrank ℚ (HC X 4) : ℤ) - Module.finrank ℚ (HC X 3) = 1 := by
    have h := hig.2.2
    have rV3 : Module.finrank ℚ (HC V 3) = 0 := Module.finrank_zero_of_subsingleton
    rw [rI3,rU3,rV3] at h
    norm_num at h ⊢
    exact h
  refine ⟨?_,hl,hh,?_⟩
  · intro k hk
    interval_cases k
    · exact low.2.1
    · exact low.1
    · exact hX2
    · exact hig.2.1
    · exact hig.1
  · simp only [rationalEuler,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,pow_zero,pow_one,one_mul] 
    norm_num only [pow_succ,neg_mul,one_mul,mul_neg,neg_neg,neg_one_mul] 
    rw [rX2]
    omega

#print axioms actual_cover_euler
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03ClosedEulerMV
