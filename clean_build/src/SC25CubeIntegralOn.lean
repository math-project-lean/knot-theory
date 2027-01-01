import SC25OriginalCubeCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

theorem finite_subdivision_integral_on (k N : ℕ) (K : Set (IF01.Coordinates k))
    (hK : IsCompact K) (S : IF01.FiniteAffineSubdivision k N K)
    (f : IF01.Coordinates k → ℂ) (hf : ContinuousOn f K) :
    (∫ y in K, f y) = ∑ i, ∫ y in S.piece i, f y := by
  have hd : Pairwise (fun i j => AEDisjoint volume (S.piece i) (S.piece j)) := by
    intro i j hij
    obtain ⟨l,b,hl,hsub⟩ := S.overlap i j hij
    exact measure_mono_null hsub (IF01.volume_linear_level_zero k l hl b)
  have hi : IntegrableOn f (⋃ i, S.piece i) volume := by
    rw [S.cover]
    exact hf.integrableOn_compact hK
  have hsum := integral_iUnion_ae (fun i => (S.compact i).measurableSet.nullMeasurableSet) hd hi
  simpa only [S.cover, tsum_fintype] using hsum

theorem cube_affine_simplex_integral_on (k : ℕ) (f : IF01.Coordinates k → ℂ)
    (hf : ContinuousOn f (Icc 0 1)) :
    (∫ y in Icc 0 1, f y) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin k))),
        ∫ y in IF01.coordinateSimplex k,
          f (IF03.chamberSimplexMap k ((Fintype.equivFin (Equiv.Perm (Fin k))).symm j) y) := by
  rw [finite_subdivision_integral_on k _ (Icc 0 1) isCompact_Icc
    (IF03.actualCubeChamberSubdivision k) f hf]
  apply Finset.sum_congr rfl
  intro j _
  exact IF03.chamber_simplex_integral k _ f

/-- Only continuity on the actual cube is needed; values outside that
cube do not enter the original integral. -/
theorem original_cube_integral_on
    (a : IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ)
    (ha : ContinuousOn (fun y => a y (Pi.basisFun ℝ (Fin 4))) (Icc 0 1)) :
    ∑ π : Equiv.Perm (Fin 4), (π.sign : ℤ) •
      SC22R1.coefficientIntegral 4 (originalChamberPullback π a) =
      ∫ y in Icc 0 1, a y (Pi.basisFun ℝ (Fin 4)) := by
  simp_rw [originalChamber_signed_integral]
  calc
    _ = ∑ π : Equiv.Perm (Fin 4),
        ∫ y in IF01.coordinateSimplex 4,
          a (IF03.chamberSimplexMap 4 π y) (Pi.basisFun ℝ (Fin 4)) :=
      Equiv.sum_comp (Equiv.mulRight reverse4) _
    _ = _ := by
      rw [cube_affine_simplex_integral_on 4 _ ha]
      exact (Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin 4))).symm _).symm

theorem originalChamber_mem_cube (π : Equiv.Perm (Fin 4))
    (y : IF01.Coordinates 4) (hy : y ∈ IF01.coordinateSimplex 4) :
    originalChamberLinear π y ∈ Icc 0 1 := by
  rw [originalChamber_reparam]
  have hrev : (fun i => y (reverse4 i)) ∈ IF01.coordinateSimplex 4 :=
    (IF03.simplex_permute_mem_iff 4 reverse4 y).2 hy
  exact ((IF03.chamber_permute_mem_iff 4 (π * reverse4)
    (IF03.cumulativeLinear 4 (fun i => y (reverse4 i)))).2
      ((IF03.cumulativeLinear_mem_chamber_iff 4 _).2 hrev)).1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
