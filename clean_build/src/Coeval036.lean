import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import SupportedDeck036
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import BilateralDisk036
import SphereSlope036
import WeakClosure036
import SheetCalibrate036
import PoleSummation036
import GlobalGerm036
import LegSlide036
import CoefficientSeparation036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000

namespace Knot036.Membrane

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.ContractRevision20261117.SourceForward0306



variable (C : ChainComplex (ModuleCat ℚ) ℕ) (k : ℕ)

local notation "F₀" => P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff C
local notation "q₀" => (k + 1)
local notation "V₀" => (↥(C.homology q₀) →ₗ[ℚ] ℂ)

private abbrev cycleCochain (a : (F₀).cycles q₀) :
    C.X q₀ ⟶ SC20Actual.complexCoeff :=
  ((F₀).iCycles q₀).hom a

private theorem cocycle_killsChainBoundaries (a : (F₀).cycles q₀) :
    (C.sc q₀).toCycles ≫ ((C.sc q₀).iCycles ≫ cycleCochain C k a) = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change C.d ((ComplexShape.down ℕ).prev q₀) q₀ ≫ cycleCochain C k a = 0
  rw [(ComplexShape.down ℕ).prev_eq'
    (show (ComplexShape.down ℕ).Rel (k + 2) q₀ from rfl)]
  exact ConcreteCategory.congr_hom ((F₀).iCycles_d q₀ (k + 2)) a

private def evalChainHomology (a : (F₀).cycles q₀) : V₀ :=
  ((C.sc q₀).descHomology ((C.sc q₀).iCycles ≫ cycleCochain C k a)
    (cocycle_killsChainBoundaries C k a)).hom

private theorem evalChainHomology_π (a : (F₀).cycles q₀) (z : C.cycles q₀) :
    evalChainHomology C k a ((C.homologyπ q₀).hom z) =
      (cycleCochain C k a).hom ((C.iCycles q₀).hom z) :=
  ConcreteCategory.congr_hom ((C.sc q₀).π_descHomology
    ((C.sc q₀).iCycles ≫ cycleCochain C k a) (cocycle_killsChainBoundaries C k a)) z

private def evalCocycles : ↥((F₀).cycles q₀) →ₗ[ℂ] V₀ where
  toFun := evalChainHomology C k
  map_add' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q₀)).mp inferInstance v
    change evalChainHomology C k (a + b) ((C.homologyπ q₀).hom z) =
      evalChainHomology C k a ((C.homologyπ q₀).hom z) +
        evalChainHomology C k b ((C.homologyπ q₀).hom z)
    have hab : cycleCochain C k (a + b) = cycleCochain C k a + cycleCochain C k b :=
      ((F₀).iCycles q₀).hom.map_add a b
    simp only [evalChainHomology_π, hab] <;> rfl
  map_smul' c a := by
    apply LinearMap.ext
    intro v
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q₀)).mp inferInstance v
    change evalChainHomology C k (c • a) ((C.homologyπ q₀).hom z) =
      c • evalChainHomology C k a ((C.homologyπ q₀).hom z)
    have hca : cycleCochain C k (c • a) = c • cycleCochain C k a :=
      ((F₀).iCycles q₀).hom.map_smul c a
    simp only [evalChainHomology_π, hca] <;> rfl

private theorem evalCocycles_killsCochainBoundaries :
    ((F₀).sc q₀).toCycles ≫ ModuleCat.ofHom (evalCocycles C k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q₀)).mp inferInstance v
  change evalChainHomology C k ((((F₀).sc q₀).toCycles).hom b) ((C.homologyπ q₀).hom z) = 0
  rw [evalChainHomology_π]
  have hcomp : ((F₀).sc q₀).toCycles ≫ ((F₀).sc q₀).iCycles = ((F₀).sc q₀).f := by
    rw [ShortComplex.toCycles_i]
  have hb : cycleCochain C k ((((F₀).sc q₀).toCycles).hom b) = (((F₀).sc q₀).f).hom b :=
    ConcreteCategory.congr_hom hcomp b
  rw [hb]
  let p := (ComplexShape.up ℕ).prev q₀
  let b₀ : C.X p ⟶ SC20Actual.complexCoeff := b
  change b₀.hom ((C.d q₀ p).hom ((C.iCycles q₀).hom z)) = 0
  have hz : (C.d q₀ p).hom ((C.iCycles q₀).hom z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d q₀ p) z
  rw [hz, map_zero]

/-- Evaluation of complex-valued rational cohomology on rational homology. -/
def coeval : ↥((F₀).homology q₀) →ₗ[ℂ] V₀ :=
  (((F₀).sc q₀).descHomology (ModuleCat.ofHom (evalCocycles C k))
    (evalCocycles_killsCochainBoundaries C k)).hom

theorem coeval_homologyπ (a : (F₀).cycles q₀) (z : C.cycles q₀) :
    coeval C k (((F₀).homologyπ q₀).hom a) ((C.homologyπ q₀).hom z) =
      (show C.X q₀ ⟶ SC20Actual.complexCoeff from ((F₀).iCycles q₀).hom a).hom
        ((C.iCycles q₀).hom z) := by
  have h : coeval C k (((F₀).homologyπ q₀).hom a) = evalChainHomology C k a :=
    ConcreteCategory.congr_hom (((F₀).sc q₀).π_descHomology
      (ModuleCat.ofHom (evalCocycles C k)) (evalCocycles_killsCochainBoundaries C k)) a
  rw [h, evalChainHomology_π]

theorem coeval_injective : Function.Injective (coeval C k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((F₀).homologyπ q₀)).mp inferInstance u
  have hzero : coeval C k (((F₀).homologyπ q₀).hom a) = 0 := by
    rw [ha]
    exact hu
  have hv (v : C.X q₀) (hv : (C.d q₀ k).hom v = 0) : (cycleCochain C k a).hom v = 0 := by
    let z : C.cycles q₀ := C.moduleCatCyclesMk v k (by simp) hv
    have hz : (C.iCycles q₀).hom z = v := by
      dsimp only [z]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    have he := coeval_homologyπ C k a z
    change coeval C k (((F₀).homologyπ q₀).hom a) ((C.homologyπ q₀).hom z) =
      (cycleCochain C k a).hom ((C.iCycles q₀).hom z) at he
    rw [hzero, LinearMap.zero_apply, hz] at he
    exact he.symm
  obtain ⟨b, hb⟩ := factor_boundary (C := C) (k := k) (cycleCochain C k a) hv
  rw [← ha]
  exact cohomology_boundary F₀ k a b hb

theorem coeval_natural (f : C ⟶ C) (a : (F₀).homology q₀) (v : C.homology q₀) :
    coeval C k ((HomologicalComplex.homologyMap
      (P022Homological.coefficientDualMap ℂ SC20Actual.complexCoeff f) q₀).hom a) v =
      coeval C k a ((HomologicalComplex.homologyMap f q₀).hom v) := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective ((F₀).homologyπ q₀)).mp inferInstance a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q₀)).mp inferInstance v
  let g : F₀ ⟶ F₀ := P022Homological.coefficientDualMap ℂ SC20Actual.complexCoeff f
  have hb : (HomologicalComplex.homologyMap g q₀).hom (((F₀).homologyπ q₀).hom b) =
      ((F₀).homologyπ q₀).hom ((HomologicalComplex.cyclesMap g q₀).hom b) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g q₀) b
  have hz : (HomologicalComplex.homologyMap f q₀).hom ((C.homologyπ q₀).hom z) =
      (C.homologyπ q₀).hom ((HomologicalComplex.cyclesMap f q₀).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f q₀) z
  have hbi : cycleCochain C k ((HomologicalComplex.cyclesMap g q₀).hom b) =
      f.f q₀ ≫ cycleCochain C k b :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g q₀) b
  have hzi : (C.iCycles q₀).hom ((HomologicalComplex.cyclesMap f q₀).hom z) =
      (f.f q₀).hom ((C.iCycles q₀).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f q₀) z
  change coeval C k ((HomologicalComplex.homologyMap g q₀).hom (((F₀).homologyπ q₀).hom b))
      ((C.homologyπ q₀).hom z) =
    coeval C k (((F₀).homologyπ q₀).hom b)
      ((HomologicalComplex.homologyMap f q₀).hom ((C.homologyπ q₀).hom z))
  rw [hb, hz, coeval_homologyπ, coeval_homologyπ]
  change (cycleCochain C k ((HomologicalComplex.cyclesMap g q₀).hom b)).hom ((C.iCycles q₀).hom z) =
    (cycleCochain C k b).hom ((C.iCycles q₀).hom ((HomologicalComplex.cyclesMap f q₀).hom z))
  rw [hbi, hzi] <;> rfl

#print axioms coeval
#print axioms coeval_homologyπ
#print axioms coeval_injective
#print axioms coeval_natural

end Knot036.Membrane
end
