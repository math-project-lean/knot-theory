import P023LocalIntegrationOriginal
import P023LocalCochains

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
open SC20Actual SC22 P023LocalIntegration P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

abbrev inclusion := openIntoCap x d n O
abbrev openFace := localFace x d n hn O
abbrev species := originalSpecies x d n hn O
abbrev pair := originalPair x d n hn O
abbrev absolute := originalAbsolute x d n hn O
abbrev relative := originalRelative x d n hn O
abbrev absoluteLinear := originalAbsoluteLinear x d n hn O

abbrev absolute_stokes := originalAbsolute_stokes x d n hn O
abbrev relative_stokes := originalRelative_stokes x d n hn O
abbrev relative_forget := originalRelative_forget x d n hn O
abbrev absolute_zero := originalAbsolute_zero x d n hn O
abbrev relative_zero := originalRelative_zero x d n hn O
abbrev absolute_add := originalAbsolute_add x d n hn O
abbrev absolute_rat_smul := originalAbsolute_rat_smul x d n hn O

/-- Exact evaluation at the same P013/SC20 admissible rational unit. -/
theorem absolute_zero_value (f : DR01.localForms x d n hn O 0) (p : O) :
    (absolute x d n hn O 0 f).hom
      (admissibleUnit0 x d n hn (inclusion x d n O) p) =
      f.val p (fun i => Fin.elim0 i) := by
  exact originalAbsolute_degreeZero x d n hn O f
    (admissibleConstantSimplex x d n hn (inclusion x d n O) p 0)

theorem absolute_constant (c : ℂ) (p : O) :
    (absolute x d n hn O 0 (DR01.localConstantZeroForm x d n hn O c)).hom
      (admissibleUnit0 x d n hn (inclusion x d n O) p) = c :=
  originalAbsolute_constant x d n hn O c
    (admissibleConstantSimplex x d n hn (inclusion x d n O) p 0)

theorem absolute_constant_cochain (c : ℂ) :
    absolute x d n hn O 0 (DR01.localConstantZeroForm x d n hn O c) =
      P023Cochain.constantCochain (species x d n hn O) 0 c := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  unfold absolute originalAbsolute P023Cochain.constantCochain
  apply cochainOfValues_congr
  intro s
  rw [simplexIntegral_degreeZero]
  rfl

theorem relative_add (k : ℕ) (a b : DR01.localRelative x d n hn O k) :
    relative x d n hn O k (a+b) =
      relative x d n hn O k a + relative x d n hn O k b := by
  apply (cancel_epi ((pair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Preadditive.comp_add]
  change relativeForget _ k (relative x d n hn O k (a+b)) =
    relativeForget _ k (relative x d n hn O k a) +
      relativeForget _ k (relative x d n hn O k b)
  rw [relative_forget,relative_forget,relative_forget]
  exact absolute_add x d n hn O k a.val b.val

theorem relative_rat_smul (k : ℕ) (r : ℚ) (a : DR01.localRelative x d n hn O k) :
    relative x d n hn O k (r • a) = r • relative x d n hn O k a := by
  apply (cancel_epi ((pair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Linear.comp_smul]
  change relativeForget _ k (relative x d n hn O k (r • a)) =
    r • relativeForget _ k (relative x d n hn O k a)
  rw [relative_forget,relative_forget]
  exact absolute_rat_smul x d n hn O k r a.val

def relativeLinear (k : ℕ) :
    DR01.localRelative x d n hn O k →ₗ[ℚ] RelativeCochain (pair x d n hn O) k where
  toFun := relative x d n hn O k
  map_add' := relative_add x d n hn O k
  map_smul' := relative_rat_smul x d n hn O k

/-- The relative cochain is evaluated on the literal quotient of the same
original generator, so the projection is not replaced by a presentation. -/
theorem relative_generator (k : ℕ) (a : DR01.localRelative x d n hn O k)
    (s : (species x d n hn O) _⦋k⦌) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (relative x d n hn O k a).hom
      (((pair x d n hn O).chainComplexπ rationalCoeff).f k |>.hom
        (((species x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
          (ULift.up (1 : ℚ)))) =
      simplexIntegral O k s.val (originalSmoothWitness x d n hn O k s) a.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have he := ConcreteCategory.congr_hom (relative_forget x d n hn O k a)
    (((species x d n hn O).ιChainComplex (R := rationalCoeff) s).hom
      (ULift.up (1 : ℚ)))
  exact he.trans (originalAbsolute_generator x d n hn O k a.val s)

#print axioms absolute_zero_value
#print axioms absolute_constant
#print axioms absolute_constant_cochain
#print axioms relativeLinear
#print axioms relative_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
