import SC22RelativeIntegration
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem relativeIntegration_add (k : ℕ) (a b : SC01.Erel x d n hn k) :
    relativeIntegration x d n hn k (a+b) =
      relativeIntegration x d n hn k a + relativeIntegration x d n hn k b := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Preadditive.comp_add]
  change relativeForget _ k (relativeIntegration x d n hn k (a+b)) =
    relativeForget _ k (relativeIntegration x d n hn k a) +
      relativeForget _ k (relativeIntegration x d n hn k b)
  rw [relativeIntegration_forget, relativeIntegration_forget, relativeIntegration_forget]
  exact absoluteIntegration_add x d n hn k a.val b.val

theorem relativeIntegration_rat_smul (k : ℕ) (r : ℚ) (a : SC01.Erel x d n hn k) :
    relativeIntegration x d n hn k (r • a) = r • relativeIntegration x d n hn k a := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f k)).mp
  rw [Linear.comp_smul]
  change relativeForget _ k (relativeIntegration x d n hn k (r • a)) =
    r • relativeForget _ k (relativeIntegration x d n hn k a)
  rw [relativeIntegration_forget, relativeIntegration_forget]
  exact absoluteIntegration_rat_smul x d n hn k r a.val

def relativeIntegrationLinear (k : ℕ) :
    SC01.Erel x d n hn k →ₗ[ℚ] RelativeCochain (filledSmoothBoundaryPair x d n hn) k where
  toFun := relativeIntegration x d n hn k
  map_add' := relativeIntegration_add x d n hn k
  map_smul' := relativeIntegration_rat_smul x d n hn k

theorem relativeIntegration_zero (k : ℕ) : relativeIntegration x d n hn k 0 = 0 :=
  (relativeIntegrationLinear x d n hn k).map_zero

theorem absoluteIntegration_closed (k : ℕ) (a : SC01.OmegaF x d n hn k)
    (ha : SC01.dFilled x d n hn k a = 0) :
    cochainD (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k a) = 0 := by
  rw [absoluteIntegration_stokes, ha, absoluteIntegration_zero]

theorem relativeIntegration_closed (k : ℕ) (a : SC01.Erel x d n hn k)
    (ha : SC01.dRel x d n hn k a = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k
      (relativeIntegration x d n hn k a) = 0 := by
  rw [relativeIntegration_stokes, ha, relativeIntegration_zero]

theorem relativeIntegration_boundary_evaluation (k : ℕ) (a : SC01.Erel x d n hn k)
    (ha : SC01.dRel x d n hn k a = 0)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X (k+1)) :
    (relativeIntegration x d n hn k a).hom
      (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (k+1) k |>.hom c) = 0 := by
  exact ConcreteCategory.congr_hom (relativeIntegration_closed x d n hn k a ha) c

#print axioms relativeIntegrationLinear
#print axioms relativeIntegration_boundary_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
