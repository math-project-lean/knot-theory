import P023OriginalLocalIntegrationInterior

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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))
variable (hEmpty : openFace x d n hn O = ∅)
include hEmpty

/-- The absolute/relative interior identification is an isomorphism of the
original chain complexes and its forward map is the original quotient π. -/
def interiorChainComplexIso :
    (pair x d n hn O).right.chainComplex rationalCoeff ≅
      (pair x d n hn O).chainComplex rationalCoeff where
  hom := (pair x d n hn O).chainComplexπ rationalCoeff
  inv := { f := interiorChainInverse x d n hn O hEmpty
           comm' := fun i j _ => interiorChainInverse_d x d n hn O hEmpty i j }
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext k
    exact interior_π_inverse x d n hn O hEmpty k
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext k
    exact interior_inverse_π x d n hn O hEmpty k

/-- Complex-valued, rational-linear cochains identify by precomposition with
the same original π; this is not an artificial vanishing result. -/
def interiorCochainEquiv (k : ℕ) :
    RelativeCochain (pair x d n hn O) k ≃ₗ[ℚ] Cochain (species x d n hn O) k where
  toFun := relativeForget (pair x d n hn O) k
  invFun := fun a => interiorChainInverse x d n hn O hEmpty k ≫ a
  left_inv := by
    intro a
    change interiorChainInverse x d n hn O hEmpty k ≫
      ((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫ a = a
    rw [← Category.assoc,interior_inverse_π,Category.id_comp]
  right_inv := by
    intro a
    change ((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫
      interiorChainInverse x d n hn O hEmpty k ≫ a = a
    erw [← Category.assoc,interior_π_inverse,Category.id_comp]
  map_add' := by
    intro a b
    simp only [relativeForget, Preadditive.comp_add]
  map_smul' := by
    intro r a
    change ((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫ (r • a) =
      r • (((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫ a)
    rw [Linear.comp_smul]

theorem interiorCochainEquiv_d (k : ℕ) (a : RelativeCochain (pair x d n hn O) k) :
    interiorCochainEquiv x d n hn O hEmpty (k+1)
      (relativeCochainD (pair x d n hn O) k a) =
      cochainD (species x d n hn O) k (interiorCochainEquiv x d n hn O hEmpty k a) :=
  relativeForget_d _ _ _

theorem interior_integral_equiv (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    interiorCochainEquiv x d n hn O hEmpty k (relative x d n hn O k a) =
      absolute x d n hn O k (interiorFormEquiv x d n hn O hEmpty k a) :=
  relative_forget x d n hn O k a

/-- The interior relative integral retains the complex coefficient c at the
quotient of the very same actual SC20 rational degree-zero unit. -/
theorem interior_relative_constant (c : ℂ) (p : O) :
    (relative x d n hn O 0 ((interiorFormEquiv x d n hn O hEmpty 0).symm
      (DR01.localConstantZeroForm x d n hn O c))).hom
      (((pair x d n hn O).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n O) p)) = c := by
  have he := ConcreteCategory.congr_hom
    (interior_integral_forget x d n hn O hEmpty 0 (DR01.localConstantZeroForm x d n hn O c))
    (admissibleUnit0 x d n hn (inclusion x d n O) p)
  exact he.trans (absolute_constant x d n hn O c p)

#print axioms interiorChainComplexIso
#print axioms interiorCochainEquiv
#print axioms interiorCochainEquiv_d
#print axioms interior_integral_equiv
#print axioms interior_relative_constant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
