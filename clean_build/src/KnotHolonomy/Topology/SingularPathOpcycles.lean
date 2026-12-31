import KnotHolonomy.Topology.RationalHurewicz

/-!
# Actual degree-one path identities in actual singular opcycles

The object is the pinned singular C1/B1 quotient. Each relation is a literal
singular two-boundary, rather than an assumed homological identity.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.SingularPathOpcycles
open Geometry.SurfaceHomology SingularLoopClass SingularTrianglePi1 RationalHurewicz
variable {X : Type u} [TopologicalSpace X]

abbrev OpcyclesObject (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℚ :=
  (chainComplexQ X).opcycles 1

/-- The literal path edge projected to the actual C1/B1 quotient. -/
def pathOpclass {a b : X} (p : Path a b) : rationalCoefficient.{u} ⟶ OpcyclesObject X :=
  pathChain p ≫ (chainComplexQ X).pOpcycles 1

@[simp] theorem pathOpclass_refl (x : X) : pathOpclass (Path.refl x) = 0 := by
  unfold pathOpclass
  rw [pathChain, pathSimplex_refl, ← constantSimplex_boundary x]
  simp only [Category.assoc, HomologicalComplex.d_pOpcycles, Limits.comp_zero]

/-- Actual concatenation additivity for all composable paths, before taking cycles. -/
theorem pathOpclass_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathOpclass (p.trans q) = pathOpclass p + pathOpclass q := by
  have hz : (pathChain q - pathChain (p.trans q) + pathChain p) ≫
      (chainComplexQ X).pOpcycles 1 = 0 := by
    rw [← concatenationSimplex_boundary p q, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change pathOpclass q - pathOpclass (p.trans q) + pathOpclass p = 0 at hz
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    pathOpclass p + pathOpclass q - pathOpclass (p.trans q) =
      pathOpclass q - pathOpclass (p.trans q) + pathOpclass p := by abel
    _ = 0 := hz

/-- Actual based-loop homotopy invariance in opcycles, using the literal signed prism. -/
theorem pathOpclass_homotopy {x : X} {p q : Path x x} (H : Path.Homotopy p q) :
    pathOpclass p = pathOpclass q := by
  have hz : (pathChain q - pathChain p) ≫ (chainComplexQ X).pOpcycles 1 = 0 := by
    rw [← homotopyPrism_boundary H, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hz
  change pathOpclass q - pathOpclass p = 0 at hz
  exact (sub_eq_zero.mp hz).symm

/-- Actual reversal gives the additive negative, with no abstract Hurewicz assumption. -/
@[simp] theorem pathOpclass_symm {a b : X} (p : Path a b) : pathOpclass p.symm = -pathOpclass p := by
  have hz : pathOpclass p + pathOpclass p.symm = 0 := by
    rw [← pathOpclass_trans]
    exact (pathOpclass_homotopy (Path.Homotopy.reflTransSymm p)).symm.trans (pathOpclass_refl a)
  apply add_left_cancel (a := pathOpclass p)
  simpa using hz

/-- Closing an actual edge adds the actual source path and subtracts the actual target path. -/
theorem closedPath_opclass {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    pathOpclass ((η a).trans (p.trans (η b).symm)) =
      pathOpclass p + pathOpclass (η a) - pathOpclass (η b) := by
  rw [pathOpclass_trans, pathOpclass_trans, pathOpclass_symm]
  abel

/-- The actual groupoid closing operation is represented by this literal closed path. -/
theorem closePathClass_eq_path {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    closePathClass η p = FundamentalGroup.fromPath ⟦(η a).trans (p.trans (η b).symm)⟧ := by
  unfold closePathClass
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Literal basepoint normalization removes both closing paths on a based loop. -/
theorem closePathClass_loop {x : X} (η : ∀ y : X, Path x y)
    (hη : η x = Path.refl x) (p : Path x x) :
    closePathClass η p = FundamentalGroup.fromPath ⟦p⟧ := by
  rw [closePathClass_eq_path, hη, Path.refl_symm]
  change Path.Homotopic.Quotient.mk ((Path.refl x).trans (p.trans (Path.refl x))) =
    Path.Homotopic.Quotient.mk p
  apply Path.Homotopic.Quotient.eq.mpr
  exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl p)


/-- The literal continuous topological simplex underlying an actual path edge. -/
def pathContinuousSimplex {a b : X} (p : Path a b) : C(StdSimplex ℝ (Fin 2), X) :=
  p.toContinuousMap.comp (⟨oneSimplexHomeomorph, oneSimplexHomeomorph.continuous⟩ :
    C(StdSimplex ℝ (Fin 2), unitInterval))

/-- Decoding an actual path edge respects its actual endpoint casts when closing it. -/
theorem closedEdgeClass_path {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    closedEdgeClass η (pathContinuousSimplex p) = closePathClass η p := by
  have hs : pathContinuousSimplex p (StdSimplex.single (R := ℝ) 0) = a := by
    change p (oneSimplexHomeomorph (StdSimplex.single (R := ℝ) 0)) = a
    simp [oneSimplexHomeomorph]
  have ht : pathContinuousSimplex p (StdSimplex.single (R := ℝ) 1) = b := by
    change p (oneSimplexHomeomorph (StdSimplex.single (R := ℝ) 1)) = b
    simp [oneSimplexHomeomorph]
  have hp : edgePath (pathContinuousSimplex p) = p.cast hs ht := by
    ext t
    change p (oneSimplexHomeomorph (oneSimplexHomeomorph.symm t)) = p t
    rw [oneSimplexHomeomorph.apply_symm_apply]
  rw [closedEdgeClass, hp, closePathClass_cast]

@[simp] theorem decodedSimplex_pathSimplex {a b : X} (p : Path a b) :
    decodedSimplex (pathSimplex p) = pathContinuousSimplex p := by
  apply decodedSimplex_singularSimplex


/-- Actual morphisms out of the rank-one rational coefficient are determined by its generator. -/
theorem rationalCoefficient_hom_ext {A : ModuleCat.{u} ℚ}
    {f g : rationalCoefficient.{u} ⟶ A}
    (h : f.hom (ULift.up (1 : ℚ)) = g.hom (ULift.up (1 : ℚ))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = v.down • (ULift.up (1 : ℚ) : rationalCoefficient.{u}) := by
    apply ULift.ext
    change v.down = v.down * 1
    simp
  rw [hv, map_smul, map_smul, h]

/-- Actual chosen endpoint-path correction from singular zero-chains into actual opcycles. -/
def endpointOpcycles {x : X} (η : ∀ y : X, Path x y) : (chainComplexQ X).X 0 ⟶ OpcyclesObject X :=
  Limits.Sigma.desc (fun s ↦ pathOpclass (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))))

@[simp, reassoc] theorem endpointOpcycles_ι {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋0⦌) :
    (singularSet X).ιChainComplex s ≫ endpointOpcycles η =
      pathOpclass (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))) := by
  apply Limits.Sigma.ι_comp_desc

@[simp] theorem endpointOpcycles_constant {x : X} (η : ∀ y : X, Path x y) (y : X) :
    (singularSet X).ιChainComplex (constantSimplex 0 y) ≫ endpointOpcycles η = pathOpclass (η y) := by
  rw [endpointOpcycles_ι, constantSimplex, decodedSimplex_singularSimplex]
  rfl

/-- Actual d1=[target]-[source] gives the literal selected endpoint correction. -/
theorem pathChain_endpointOpcycles {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    pathChain p ≫ (chainComplexQ X).d 1 0 ≫ endpointOpcycles η =
      pathOpclass (η b) - pathOpclass (η a) := by
  rw [← Category.assoc, pathChain_boundary, Preadditive.sub_comp,
    endpointOpcycles_constant, endpointOpcycles_constant]

/-- The actual path decoded from a singular edge has precisely the same actual chain summand. -/
theorem pathChain_decodedSimplex (s : (singularSet X) _⦋1⦌) :
    pathChain (edgePath (decodedSimplex s)) = (singularSet X).ιChainComplex s := by
  rw [pathChain, pathSimplex_edgePath, singularSimplex_decodedSimplex]

/-- Actual cycle-to-opcycle normalization of the loop homology morphism. -/
theorem loopClassMap_homologyι {x : X} (γ : Path x x) :
    loopClassMap γ ≫ (chainComplexQ X).homologyι 1 = pathOpclass γ := by
  rw [loopClassMap, Category.assoc, HomologicalComplex.homology_π_ι,
    ← Category.assoc, loopCycle_iCycles]
  rfl

end KnotHolonomy.Topology.SingularPathOpcycles




