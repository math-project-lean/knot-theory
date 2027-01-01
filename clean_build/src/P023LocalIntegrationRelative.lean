import P023LocalIntegrationBoundary
import SC01ActualLocalEndpointValues

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open SC20Actual SC22 SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

/-- The intrinsic open-subtype presentation of the same SC20 smooth species.
The comparison to the original ambient preimage is supplied separately. -/
abbrev localIntrinsic : SSet.{0} :=
  letI := capFilledChartedSpace x d n hn
  actualSmoothSingular O

/-- Exact restriction of the original rational TopPair to the smooth species.
In particular its quotient is the existing SC20 cokernel construction. -/
abbrev localIntrinsicPair : SSetPair.{0} :=
  letI := capFilledChartedSpace x d n hn
  (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of O) (localFace x d n hn O))).restrict
    (smoothSingularSubcomplex (Y := O) (𝓡∂4))

def localAbsolute (k : ℕ) (a : DR01.localForms x d n hn O k) :
    Cochain (localIntrinsic x d n hn O) k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegration O k a

theorem localAbsolute_generator (k : ℕ) (a : DR01.localForms x d n hn O k)
    (s : (localIntrinsic x d n hn O) _⦋k⦌) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (localAbsolute x d n hn O k a).hom
      (((localIntrinsic x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) = simplexIntegral O k s.val s.property a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegration_generator O k a s

theorem localAbsolute_stokes (k : ℕ) (a : DR01.localForms x d n hn O k) :
    cochainD (localIntrinsic x d n hn O) k (localAbsolute x d n hn O k a) =
      localAbsolute x d n hn O (k+1) (DR01.localD x d n hn O k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegration_stokes O k a

theorem localAbsolute_zero (k : ℕ) : localAbsolute x d n hn O k 0 = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegration_zero O k

theorem localAbsolute_add (k : ℕ) (a b : DR01.localForms x d n hn O k) :
    localAbsolute x d n hn O k (a+b) =
      localAbsolute x d n hn O k a + localAbsolute x d n hn O k b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegration_add O k a b

theorem localBoundary_generator_mem (k : ℕ)
    (s : (localIntrinsicPair x d n hn O).left _⦋k⦌)
    (w : StdSimplex ℝ (Fin (k+1))) :
    (TopCat.toSSetObjEquiv (TopCat.of O) (Opposite.op ⦋k⦌)
      (((localIntrinsicPair x d n hn O).hom.app _ s).val)) w ∈ localFace x d n hn O := by
  exact ((TopCat.toSSetObjEquiv (TopCat.of (localFace x d n hn O))
    (Opposite.op ⦋k⦌) s.val) w).property

theorem localAbsolute_boundary_zero (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    (SSet.chainComplexMap (localIntrinsicPair x d n hn O).hom rationalCoeff).f k ≫
      localAbsolute x d n hn O k a.val = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply cochainOfValues_boundary_zero
  intro s
  exact relative_simplexIntegral_zero x d n hn O k
    (((localIntrinsicPair x d n hn O).hom.app _ s).val)
    (((localIntrinsicPair x d n hn O).hom.app _ s).property) a
    (localBoundary_generator_mem x d n hn O k s)

/-- Actual local simplex integration descended through the original π,
using the proved local tangential-trace vanishing. -/
def localRelative (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    RelativeCochain (localIntrinsicPair x d n hn O) k :=
  relativeDesc (localIntrinsicPair x d n hn O) k
    (localAbsolute x d n hn O k a.val) (localAbsolute_boundary_zero x d n hn O k a)

theorem localRelative_forget (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    relativeForget (localIntrinsicPair x d n hn O) k (localRelative x d n hn O k a) =
      localAbsolute x d n hn O k a.val :=
  relativeDesc_forget _ _ _ _

theorem localRelative_stokes (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    relativeCochainD (localIntrinsicPair x d n hn O) k (localRelative x d n hn O k a) =
      localRelative x d n hn O (k+1) (DR01.localRelativeD x d n hn O k a) := by
  apply relativeDesc_d
  exact localAbsolute_stokes x d n hn O k a.val

theorem localRelative_zero (k : ℕ) : localRelative x d n hn O k 0 = 0 := by
  apply (cancel_epi ((localIntrinsicPair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  change relativeForget _ k (localRelative x d n hn O k 0) = _ ≫ 0
  rw [localRelative_forget, comp_zero]
  exact localAbsolute_zero x d n hn O k

theorem localAbsolute_degreeZero
    (a : DR01.localForms x d n hn O 0)
    (s : (localIntrinsic x d n hn O) _⦋0⦌) :
    (localAbsolute x d n hn O 0 a).hom
      (((localIntrinsic x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) =
      a.val ((TopCat.toSSetObjEquiv (TopCat.of O) (Opposite.op ⦋0⦌) s.val)
        (affineSimplexPoint 0 0 (by rw [affine_simplex_zero]; trivial)))
        (fun i => Fin.elim0 i) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  rw [localAbsolute_generator]
  exact simplexIntegral_degreeZero O s.val s.property a

theorem localAbsolute_constant (c : ℂ)
    (s : (localIntrinsic x d n hn O) _⦋0⦌) :
    (localAbsolute x d n hn O 0 (DR01.localConstantZeroForm x d n hn O c)).hom
      (((localIntrinsic x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
        (ULift.up (1 : ℚ))) = c := by
  rw [localAbsolute_degreeZero]
  rfl

#print axioms localAbsolute_stokes
#print axioms localAbsolute_boundary_zero
#print axioms localRelative_stokes
#print axioms localAbsolute_constant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
