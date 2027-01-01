import CT03ActualRationalHomology
import CT02OriginalComplement

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261027
open NativeActualCompactAmbientH0 NativeActualAmbientH1 NativeActualAmbientHigherHomology
open KnotHolonomy.FullContracts20261013

variable {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : ImmersedDisk K)

def originalWZeroBasis : Module.Basis Unit ℤ
    (integralSingularHomology 0 (GlobalBlowup d)) :=
  (Module.Basis.singleton Unit ℤ).map (actualGlobalBlowup_homologyZeroEquiv d).symm

def originalWThreeBasis : Module.Basis Unit ℤ
    (integralSingularHomology 3 (GlobalBlowup d)) :=
  (Module.Basis.singleton Unit ℤ).map (actualGlobalBlowupH3Coordinates d).symm

/-- The rational H2 basis consists of the literal coefficient images of
exactly the original integral exceptional sphere inclusion classes. -/
def originalWExceptionalRationalBasis : Module.Basis (ActualDoublePoint d) ℚ
    (QHomology (GlobalBlowup d) 2) :=
  actualRationalBasis (GlobalBlowup d) 2 (CT02Original.exceptionalBasis d)

theorem originalWExceptionalRationalBasis_apply (y : ActualDoublePoint d) :
    originalWExceptionalRationalBasis d y =
      (CT01LiteralIntegralRationalAbsolute.integerToRationalAbsoluteH (GlobalBlowup d) 2).hom
        (ExceptionalPairing.exceptionalClass d y) := by
  rw [originalWExceptionalRationalBasis, actualRationalBasis_apply,
    CT02Original.exceptionalBasis_apply]

theorem originalWIntegral_finite (k : ℕ) :
    Module.Finite ℤ (integralSingularHomology k (GlobalBlowup d)) := by
  by_cases hk : 4 ≤ k
  · letI := actualGlobalBlowupHigherHomology_subsingleton k hk d
    infer_instance
  · interval_cases k
    · exact Module.Finite.of_basis (originalWZeroBasis d)
    · letI := actualGlobalBlowupH1_subsingleton d
      infer_instance
    · exact Module.Finite.of_basis (CT02Original.exceptionalBasis d)
    · exact Module.Finite.of_basis (originalWThreeBasis d)

theorem originalWRational_finite (k : ℕ) :
    Module.Finite ℚ (QHomology (GlobalBlowup d) k) := by
  by_cases hk : 4 ≤ k
  · letI := actualGlobalBlowupHigherHomology_subsingleton k hk d
    letI := actualRational_subsingleton (GlobalBlowup d) k
    infer_instance
  · interval_cases k
    · exact actualRationalBasis_finite (GlobalBlowup d) 0 (originalWZeroBasis d)
    · letI := actualGlobalBlowupH1_subsingleton d
      letI := actualRational_subsingleton (GlobalBlowup d) 1
      infer_instance
    · exact Module.Finite.of_basis (originalWExceptionalRationalBasis d)
    · exact actualRationalBasis_finite (GlobalBlowup d) 3 (originalWThreeBasis d)

theorem originalWRational_rank_zero :
    Module.finrank ℚ (QHomology (GlobalBlowup d) 0) = 1 := by
  simpa using actualRationalBasis_finrank (GlobalBlowup d) 0 (originalWZeroBasis d)

theorem originalWRational_rank_one :
    Module.finrank ℚ (QHomology (GlobalBlowup d) 1) = 0 := by
  letI := actualGlobalBlowupH1_subsingleton d
  letI := actualRational_subsingleton (GlobalBlowup d) 1
  exact Module.finrank_zero_of_subsingleton

theorem originalWRational_rank_two :
    Module.finrank ℚ (QHomology (GlobalBlowup d) 2) = totalDoublePointCount d := by
  rw [Module.finrank_eq_card_basis (originalWExceptionalRationalBasis d), actualDoublePoint_card]

theorem originalWRational_rank_three :
    Module.finrank ℚ (QHomology (GlobalBlowup d) 3) = 1 := by
  simpa using actualRationalBasis_finrank (GlobalBlowup d) 3 (originalWThreeBasis d)

theorem originalWRational_rank_higher (k : ℕ) (hk : 4 ≤ k) :
    Module.finrank ℚ (QHomology (GlobalBlowup d) k) = 0 := by
  letI := actualGlobalBlowupHigherHomology_subsingleton k hk d
  letI := actualRational_subsingleton (GlobalBlowup d) k
  exact Module.finrank_zero_of_subsingleton

#print axioms originalWRational_finite
#print axioms originalWRational_rank_two
#print axioms originalWExceptionalRationalBasis_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient
