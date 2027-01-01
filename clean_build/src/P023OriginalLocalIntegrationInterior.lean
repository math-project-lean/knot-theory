import P023OriginalLocalIntegrationNormalization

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
open SC20Actual SC22 SC22R1 P023LocalIntegration P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))
variable (hEmpty : openFace x d n hn O = ∅)
include hEmpty

/-- Empty actual boundary face implies the actual SC01 trace is zero.
No independent trace-zero assumption is introduced. -/
theorem interior_trace_zero (k : ℕ) (a : DR01.localForms x d n hn O k) :
    DR01.localTrace x d n hn O k a = 0 := by
  apply Subtype.ext
  funext p
  have hp : (⟨p.val.val,p.property⟩ : O) ∈ openFace x d n hn O := p.val.property
  rw [hEmpty] at hp
  exact False.elim hp

theorem interior_relative_eq_top (k : ℕ) :
    DR01.localRelative x d n hn O k = ⊤ := by
  apply top_unique
  intro a _
  exact interior_trace_zero x d n hn O hEmpty k a

/-- On an actual interior intersection the original relative form space is
identified with the absolute space by its unchanged underlying form. -/
def interiorFormEquiv (k : ℕ) :
    DR01.localRelative x d n hn O k ≃ₗ[ℂ] DR01.localForms x d n hn O k where
  toFun := Subtype.val
  invFun := fun a => ⟨a,interior_trace_zero x d n hn O hEmpty k a⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem interiorFormEquiv_d (k : ℕ) (a : DR01.localRelative x d n hn O k) :
    interiorFormEquiv x d n hn O hEmpty (k+1) (DR01.localRelativeD x d n hn O k a) =
      DR01.localD x d n hn O k (interiorFormEquiv x d n hn O hEmpty k a) := rfl

/-- The original boundary species has no simplices on an empty actual face. -/
theorem interior_boundary_simplex_false (k : ℕ) (s : (pair x d n hn O).left _⦋k⦌) : False := by
  have hzero : (0 : IF01.Coordinates k) ∈ IF01.coordinateSimplex k := by
    change (∀ i, (0 : IF01.Coordinates k) i ≥ 0) ∧ ∑ i, (0 : IF01.Coordinates k) i ≤ 1
    simp
  have hp := originalBoundary_generator_mem x d n hn O k s (affineSimplexPoint k 0 hzero)
  change _ ∈ openFace x d n hn O at hp
  rw [hEmpty] at hp
  exact hp

/-- The actual inclusion of the empty boundary chain complex is zero. -/
theorem interior_boundary_chain_zero (k : ℕ) :
    (SSet.chainComplexMap (pair x d n hn O).hom rationalCoeff).f k = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  exact False.elim (interior_boundary_simplex_false x d n hn O hEmpty k s)

/-- Inverse to the literal original relative projection on an interior open.
It is obtained from that projection's actual cokernel universal property. -/
def interiorChainInverse (k : ℕ) :
    ((pair x d n hn O).chainComplex rationalCoeff).X k ⟶
      ((pair x d n hn O).right.chainComplex rationalCoeff).X k :=
  ((pair x d n hn O).isColimitCokernelCoforkChainComplexX rationalCoeff k).desc
    (CokernelCofork.ofπ (𝟙 _) (by rw [interior_boundary_chain_zero x d n hn O hEmpty,zero_comp]))

theorem interior_π_inverse (k : ℕ) :
    ((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫
      interiorChainInverse x d n hn O hEmpty k = 𝟙 _ := by
  exact ((pair x d n hn O).isColimitCokernelCoforkChainComplexX rationalCoeff k).fac
    (CokernelCofork.ofπ (𝟙 _)
      (by rw [interior_boundary_chain_zero x d n hn O hEmpty,zero_comp])) WalkingParallelPair.one

theorem interior_inverse_π (k : ℕ) :
    interiorChainInverse x d n hn O hEmpty k ≫
      ((pair x d n hn O).chainComplexπ rationalCoeff).f k = 𝟙 _ := by
  apply (cancel_epi (((pair x d n hn O).chainComplexπ rationalCoeff).f k)).mp
  rw [← Category.assoc,interior_π_inverse]
  simp only [Category.id_comp,Category.comp_id]

/-- The isomorphism uses the existing π as its forward map. -/
def interiorChainIso (k : ℕ) :
    ((pair x d n hn O).right.chainComplex rationalCoeff).X k ≅
      ((pair x d n hn O).chainComplex rationalCoeff).X k where
  hom := ((pair x d n hn O).chainComplexπ rationalCoeff).f k
  inv := interiorChainInverse x d n hn O hEmpty k
  hom_inv_id := interior_π_inverse x d n hn O hEmpty k
  inv_hom_id := interior_inverse_π x d n hn O hEmpty k

theorem interiorChainInverse_d (i j : ℕ) :
    interiorChainInverse x d n hn O hEmpty i ≫
      ((pair x d n hn O).right.chainComplex rationalCoeff).d i j =
      ((pair x d n hn O).chainComplex rationalCoeff).d i j ≫
        interiorChainInverse x d n hn O hEmpty j := by
  apply (cancel_epi (((pair x d n hn O).chainComplexπ rationalCoeff).f i)).mp
  rw [← Category.assoc,interior_π_inverse,Category.id_comp]
  rw [← Category.assoc,((pair x d n hn O).chainComplexπ rationalCoeff).comm i j,
    Category.assoc,interior_π_inverse,Category.comp_id]

/-- Relative local SC22 agrees with absolute local SC22 under the same actual
projection, including in degree zero where the relative group is nonzero. -/
theorem interior_integral_forget (k : ℕ) (a : DR01.localForms x d n hn O k) :
    relativeForget (pair x d n hn O) k
      (relative x d n hn O k ((interiorFormEquiv x d n hn O hEmpty k).symm a)) =
      absolute x d n hn O k a :=
  relative_forget x d n hn O k ((interiorFormEquiv x d n hn O hEmpty k).symm a)

theorem interior_integral_inverse (k : ℕ) (a : DR01.localForms x d n hn O k) :
    relative x d n hn O k ((interiorFormEquiv x d n hn O hEmpty k).symm a) =
      interiorChainInverse x d n hn O hEmpty k ≫ absolute x d n hn O k a := by
  apply (cancel_epi (((pair x d n hn O).chainComplexπ rationalCoeff).f k)).mp
  refine (interior_integral_forget x d n hn O hEmpty k a).trans ?_
  calc
    absolute x d n hn O k a = (𝟙 _) ≫ absolute x d n hn O k a :=
      (Category.id_comp _).symm
    _ = (((pair x d n hn O).chainComplexπ rationalCoeff).f k ≫
        interiorChainInverse x d n hn O hEmpty k) ≫ absolute x d n hn O k a :=
      congrArg (fun f => f ≫ absolute x d n hn O k a)
        (interior_π_inverse x d n hn O hEmpty k).symm
    _ = _ := Category.assoc _ _ _

#print axioms interior_trace_zero
#print axioms interiorFormEquiv
#print axioms interiorChainIso
#print axioms interiorChainInverse_d
#print axioms interior_integral_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
