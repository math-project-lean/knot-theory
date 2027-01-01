import OX07OriginalConjugate
import OX07PairIntegration
import OX07Kronecker

/-! FIRST means conjugating the first actual invariant form. Conjugation
passes through the literal simplex integral; real input forms retain
their actual native integration cochains with no additional factor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory CategoryTheory.Limits MeasureTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC20Actual SC22 SC22R1
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)

theorem simplexIntegral_conjugate (k : ℕ) (s : (nativeSSet N) _⦋k⦌)
    (a : InvariantForm N k) :
    simplexIntegral N I k s (conjugateForm N k a) =
      starRingEnd ℂ (simplexIntegral N I k s a) := by
  unfold simplexIntegral
  rw [coefficientIntegral_congr k _ _ (pullbackCoefficient_conjugate N I k k s a)]
  change (∫ z in IF01.coordinateSimplex k,
      starRingEnd ℂ (pullbackCoefficient N I k k s a z (Pi.basisFun ℝ (Fin k)))) =
    starRingEnd ℂ (∫ z in IF01.coordinateSimplex k,
      pullbackCoefficient N I k k s a z (Pi.basisFun ℝ (Fin k)))
  exact integral_conj

theorem integration_conjugate (k : ℕ) (a : InvariantForm N k) :
    integration N I k (conjugateForm N k a) =
      conjugateCochain (nativeSSet N) k (integration N I k a) := by
  rw [integration,integration,cochainOfValues_conjugation]
  apply cochainOfValues_congr
  intro s
  exact simplexIntegral_conjugate N I k s a

theorem integration_conjugate_of_isReal (k : ℕ) (a : InvariantForm N k)
    (ha : IsReal N a) :
    integration N I k (conjugateForm N k a) = integration N I k a := by
  unfold integration
  apply cochainOfValues_congr
  intro s
  exact coefficientIntegral_congr k _ _ (pullbackCoefficient_conjugate_of_isReal N I k k s a ha)

theorem integration_isReal (k : ℕ) (a : InvariantForm N k) (ha : IsReal N a) :
    conjugateCochain (nativeSSet N) k (integration N I k a) = integration N I k a :=
  (integration_conjugate N I k a).symm.trans (integration_conjugate_of_isReal N I k a ha)

theorem conjugateCochain_closed (S : SSet.{0}) (k : ℕ) (a : Cochain S k)
    (ha : cochainD S k a = 0) : cochainD S k (conjugateCochain S k a) = 0 := by
  change (S.chainComplex rationalCoeff).d (k+1) k ≫ (a ≫ complexConjugation) = 0
  rw [← Category.assoc]
  change cochainD S k a ≫ complexConjugation = 0
  rw [ha,zero_comp]

theorem restrict_conjugateCochain (k : ℕ) (a : Cochain (ordinarySSet (M := M)) k) :
    cochainPullback (nativeInclusion N) k (conjugateCochain _ k a) =
      conjugateCochain (nativeSSet N) k (cochainPullback (nativeInclusion N) k a) := by
  exact (Category.assoc _ _ _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
