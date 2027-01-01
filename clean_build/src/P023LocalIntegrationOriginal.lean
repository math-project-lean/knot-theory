import P023LocalIntegrationValues
import P023OpenSmoothBridge
import P023LocalFormRestriction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open SC20Actual SC22 SC22R1 P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

def openIntoCap : C(O,SC01.Filled x d n) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Exactly the P013/SC20 preimage species, before any intrinsic presentation. -/
abbrev originalSpecies : SSet.{0} :=
  (P013Actual.localSmooth x d n hn (openIntoCap x d n O)).toSSet

abbrev originalPair : SSetPair.{0} :=
  P013Actual.localSmoothPair x d n hn (localFace x d n hn O) (openIntoCap x d n O)

/-- The sole bridge used by integration: the original ambient admissibility
certificate implies intrinsic smoothness on the same open carrier. -/
theorem originalSmoothWitness (k : ℕ) (s : (originalSpecies x d n hn O) _⦋k⦌) :
    letI := capFilledChartedSpace x d n hn
    hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact P023OpenSmooth.of_open_smooth O k s.val s.property

/-- Local SC01 integration on the literal original P013 admissible chains. -/
def originalAbsolute (k : ℕ) (a : DR01.localForms x d n hn O k) :
    Cochain (originalSpecies x d n hn O) k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact cochainOfValues (originalSpecies x d n hn O) k
    (fun s => simplexIntegral O k s.val (originalSmoothWitness x d n hn O k s) a)

theorem originalAbsolute_generator (k : ℕ) (a : DR01.localForms x d n hn O k)
    (s : (originalSpecies x d n hn O) _⦋k⦌) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (originalAbsolute x d n hn O k a).hom
      (((originalSpecies x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) =
      simplexIntegral O k s.val (originalSmoothWitness x d n hn O k s) a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact cochainOfValues_generator _ _ _ _

theorem originalAbsolute_stokes (k : ℕ) (a : DR01.localForms x d n hn O k) :
    cochainD (originalSpecies x d n hn O) k (originalAbsolute x d n hn O k a) =
      originalAbsolute x d n hn O (k+1) (DR01.localD x d n hn O k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply cochainOfValues_d
  intro s
  exact simplexIntegral_stokes O k s.val (originalSmoothWitness x d n hn O (k+1) s) a

theorem originalAbsolute_add (k : ℕ) (a b : DR01.localForms x d n hn O k) :
    originalAbsolute x d n hn O k (a+b) =
      originalAbsolute x d n hn O k a + originalAbsolute x d n hn O k b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [originalAbsolute,Preadditive.comp_add,ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral O k s.val _ (a+b) =
    q.down • simplexIntegral O k s.val _ a + q.down • simplexIntegral O k s.val _ b
  rw [simplexIntegral_add,smul_add]

theorem originalAbsolute_rat_smul (k : ℕ) (r : ℚ) (a : DR01.localForms x d n hn O k) :
    originalAbsolute x d n hn O k (r • a) = r • originalAbsolute x d n hn O k a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [originalAbsolute,Linear.comp_smul,ι_cochainOfValues]
  ext q
  change q.down • simplexIntegral O k s.val _ (r • a) =
    r • (q.down • simplexIntegral O k s.val _ a)
  rw [← IsScalarTower.algebraMap_smul ℂ r a,simplexIntegral_smul,IsScalarTower.algebraMap_smul]
  exact smul_comm _ _ _

def originalAbsoluteLinear (k : ℕ) :
    DR01.localForms x d n hn O k →ₗ[ℚ] Cochain (originalSpecies x d n hn O) k where
  toFun := originalAbsolute x d n hn O k
  map_add' := originalAbsolute_add x d n hn O k
  map_smul' := originalAbsolute_rat_smul x d n hn O k

theorem originalAbsolute_zero (k : ℕ) : originalAbsolute x d n hn O k 0 = 0 :=
  (originalAbsoluteLinear x d n hn O k).map_zero

theorem originalBoundary_generator_mem (k : ℕ)
    (s : (originalPair x d n hn O).left _⦋k⦌)
    (w : StdSimplex ℝ (Fin (k+1))) :
    (TopCat.toSSetObjEquiv (TopCat.of O) (Opposite.op ⦋k⦌)
      (((originalPair x d n hn O).hom.app _ s).val)) w ∈ localFace x d n hn O := by
  exact ((TopCat.toSSetObjEquiv (TopCat.of (localFace x d n hn O))
    (Opposite.op ⦋k⦌) s.val) w).property

theorem originalAbsolute_boundary_zero (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    (SSet.chainComplexMap (originalPair x d n hn O).hom rationalCoeff).f k ≫
      originalAbsolute x d n hn O k a.val = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply cochainOfValues_boundary_zero
  intro s
  exact relative_simplexIntegral_zero x d n hn O k
    (((originalPair x d n hn O).hom.app _ s).val)
    (originalSmoothWitness x d n hn O k ((originalPair x d n hn O).hom.app _ s)) a
    (originalBoundary_generator_mem x d n hn O k s)

/-- Descent uses precisely P013's original admissible relative quotient π. -/
def originalRelative (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    RelativeCochain (originalPair x d n hn O) k :=
  relativeDesc (originalPair x d n hn O) k
    (originalAbsolute x d n hn O k a.val) (originalAbsolute_boundary_zero x d n hn O k a)

theorem originalRelative_forget (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    relativeForget (originalPair x d n hn O) k (originalRelative x d n hn O k a) =
      originalAbsolute x d n hn O k a.val := relativeDesc_forget _ _ _ _

theorem originalRelative_stokes (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    relativeCochainD (originalPair x d n hn O) k (originalRelative x d n hn O k a) =
      originalRelative x d n hn O (k+1) (DR01.localRelativeD x d n hn O k a) := by
  apply relativeDesc_d
  exact originalAbsolute_stokes x d n hn O k a.val

theorem originalRelative_zero (k : ℕ) : originalRelative x d n hn O k 0 = 0 := by
  apply (cancel_epi ((originalPair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  change relativeForget _ k (originalRelative x d n hn O k 0) = _ ≫ 0
  rw [originalRelative_forget, comp_zero]
  exact originalAbsolute_zero x d n hn O k

theorem originalAbsolute_degreeZero (a : DR01.localForms x d n hn O 0)
    (s : (originalSpecies x d n hn O) _⦋0⦌) :
    (originalAbsolute x d n hn O 0 a).hom
      (((originalSpecies x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) =
      a.val ((TopCat.toSSetObjEquiv (TopCat.of O) (Opposite.op ⦋0⦌) s.val)
        (affineSimplexPoint 0 0 (by rw [affine_simplex_zero]; trivial)))
        (fun i => Fin.elim0 i) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  rw [originalAbsolute_generator]
  exact simplexIntegral_degreeZero O s.val (originalSmoothWitness x d n hn O 0 s) a

theorem originalAbsolute_constant (c : ℂ) (s : (originalSpecies x d n hn O) _⦋0⦌) :
    (originalAbsolute x d n hn O 0 (DR01.localConstantZeroForm x d n hn O c)).hom
      (((originalSpecies x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) = c := by
  rw [originalAbsolute_degreeZero]
  rfl

#print axioms originalSmoothWitness
#print axioms originalAbsolute_stokes
#print axioms originalAbsoluteLinear
#print axioms originalAbsolute_boundary_zero
#print axioms originalRelative_stokes
#print axioms originalAbsolute_constant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
