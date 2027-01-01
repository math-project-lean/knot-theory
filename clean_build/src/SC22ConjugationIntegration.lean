import SC22AbsoluteIntegration
import SC22DeckConjugation
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory MeasureTheory
open scoped Simplicial Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

def complexConjugation : complexCoeff ⟶ complexCoeff :=
  ModuleCat.ofHom (Complex.conjCLE.toContinuousLinearMap.toLinearMap.restrictScalars ℚ)

def conjugateCochain (S : SSet.{0}) (k : ℕ) (a : Cochain S k) : Cochain S k :=
  a ≫ complexConjugation

def conjugateRelativeCochain (P : SSetPair.{0}) (k : ℕ)
    (a : RelativeCochain P k) : RelativeCochain P k := a ≫ complexConjugation

theorem valueCoefficient_conjugation (z : ℂ) :
    valueCoefficient z ≫ complexConjugation = valueCoefficient (starRingEnd ℂ z) := by
  ext q
  change complexConjugation.hom (q.down • z) = q.down • complexConjugation.hom z
  exact map_smul _ _ _

theorem cochainOfValues_conjugation (S : SSet.{0}) (k : ℕ)
    (a : S _⦋k⦌ → ℂ) :
    conjugateCochain S k (cochainOfValues S k a) =
      cochainOfValues S k (fun s => starRingEnd ℂ (a s)) := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [conjugateCochain, ← Category.assoc, ι_cochainOfValues]
  exact valueCoefficient_conjugation _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem simplexIntegral_conjugation (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn k s hs (conjugateFilled x d n hn k omega) =
      starRingEnd ℂ (simplexIntegral x d n hn k s hs omega) := by
  rw [simplexIntegral_readback x d n hn k s hs (conjugateFilled x d n hn k omega) _
    (affineReadback_conjugate x d n hn k k s omega _
      (simplexCoefficient_readback x d n hn k k s hs omega))]
  change (∫ y in IF01.coordinateSimplex k,
      starRingEnd ℂ (simplexCoefficient x d n hn k k s hs omega y (Pi.basisFun ℝ (Fin k)))) =
    starRingEnd ℂ (∫ y in IF01.coordinateSimplex k,
      simplexCoefficient x d n hn k k s hs omega y (Pi.basisFun ℝ (Fin k)))
  exact integral_conj

theorem absoluteIntegration_conjugation (k : ℕ) (omega : SC01.OmegaF x d n hn k) :
    absoluteIntegration x d n hn k (conjugateFilled x d n hn k omega) =
      conjugateCochain (actualSmoothSingular x d n hn) k
        (absoluteIntegration x d n hn k omega) := by
  rw [absoluteIntegration, absoluteIntegration, cochainOfValues_conjugation]
  apply cochainOfValues_congr
  intro s
  exact simplexIntegral_conjugation x d n hn k s.val s.property omega

#print axioms simplexIntegral_conjugation
#print axioms absoluteIntegration_conjugation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
