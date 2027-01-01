import P023LocalIntegrationCochainNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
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

def localAbsoluteLinear (k : ℕ) :
    DR01.localForms x d n hn O k →ₗ[ℚ] Cochain (localIntrinsic x d n hn O) k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact absoluteIntegrationLinear O k

theorem localAbsolute_rat_smul (k : ℕ) (r : ℚ) (a : DR01.localForms x d n hn O k) :
    localAbsolute x d n hn O k (r • a) = r • localAbsolute x d n hn O k a :=
  (localAbsoluteLinear x d n hn O k).map_smul r a

theorem localRelative_add (k : ℕ) (a b : DR01.localRelative x d n hn O k) :
    localRelative x d n hn O k (a+b) =
      localRelative x d n hn O k a + localRelative x d n hn O k b := by
  apply (cancel_epi ((localIntrinsicPair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Preadditive.comp_add]
  change relativeForget _ k (localRelative x d n hn O k (a+b)) =
    relativeForget _ k (localRelative x d n hn O k a) +
      relativeForget _ k (localRelative x d n hn O k b)
  rw [localRelative_forget,localRelative_forget,localRelative_forget]
  exact localAbsolute_add x d n hn O k a.val b.val

theorem localRelative_rat_smul (k : ℕ) (r : ℚ) (a : DR01.localRelative x d n hn O k) :
    localRelative x d n hn O k (r • a) = r • localRelative x d n hn O k a := by
  apply (cancel_epi ((localIntrinsicPair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Linear.comp_smul]
  change relativeForget _ k (localRelative x d n hn O k (r • a)) =
    r • relativeForget _ k (localRelative x d n hn O k a)
  rw [localRelative_forget,localRelative_forget]
  exact localAbsolute_rat_smul x d n hn O k r a.val

def localRelativeLinear (k : ℕ) :
    DR01.localRelative x d n hn O k →ₗ[ℚ] RelativeCochain (localIntrinsicPair x d n hn O) k where
  toFun := localRelative x d n hn O k
  map_add' := localRelative_add x d n hn O k
  map_smul' := localRelative_rat_smul x d n hn O k

/-- Evaluation after the literal local quotient projection. -/
theorem localRelative_generator (k : ℕ) (a : DR01.localRelative x d n hn O k)
    (s : (localIntrinsic x d n hn O) _⦋k⦌) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (localRelative x d n hn O k a).hom
      (((localIntrinsicPair x d n hn O).chainComplexπ rationalCoeff).f k |>.hom
        (((localIntrinsic x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
          (ULift.up (1 : ℚ)))) = simplexIntegral O k s.val s.property a.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have h := localRelative_forget x d n hn O k a
  have he := ConcreteCategory.congr_hom h
    (((localIntrinsic x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
      (ULift.up (1 : ℚ)))
  exact he.trans (localAbsolute_generator x d n hn O k a.val s)

/-- A genuine local primitive integrates to a primitive for the original
signed cochain differential, with no extra representative choice. -/
theorem localAbsolute_primitive (k : ℕ)
    (a : DR01.localForms x d n hn O (k+1)) (eta : DR01.localForms x d n hn O k)
    (h : DR01.localD x d n hn O k eta = a) :
    cochainD (localIntrinsic x d n hn O) k (localAbsolute x d n hn O k eta) =
      localAbsolute x d n hn O (k+1) a := by
  rw [localAbsolute_stokes,h]

theorem localRelative_primitive (k : ℕ)
    (a : DR01.localRelative x d n hn O (k+1)) (eta : DR01.localRelative x d n hn O k)
    (h : DR01.localRelativeD x d n hn O k eta = a) :
    relativeCochainD (localIntrinsicPair x d n hn O) k (localRelative x d n hn O k eta) =
      localRelative x d n hn O (k+1) a := by
  rw [localRelative_stokes,h]

#print axioms localAbsoluteLinear
#print axioms localRelativeLinear
#print axioms localRelative_generator
#print axioms localAbsolute_primitive
#print axioms localRelative_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
