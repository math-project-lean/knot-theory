import KnotHolonomy.Handoff20261011.IntegralHurewiczLeftInverse

/-!
# Actual integral degree-one Hurewicz equivalence

All chains, cycles, opcycles and homology objects below belong to the unchanged
singular complex with the actual `ULift ℤ` coefficient object. The inverse on
arbitrary integer cycles follows from a literal endpoint correction on every
singular edge. The correction factors through the actual degree-one boundary
map, so it vanishes on cycles. No inverse law, basis or linking value is assumed.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularTrianglePi1
open KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Topology.SingularPathOpcycles
open IntegralSingularLoopClass IntegralHurewiczBackward IntegralHurewiczLeftInverse
variable {X : Type u} [TopologicalSpace X]

abbrev OpcyclesObjectZ (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ :=
  (chainComplexZ X).opcycles 1

/-- The genuine integer singular path edge projected to actual `C₁/B₁`. -/
def pathOpclassZ {a b : X} (p : Path a b) : integerCoefficient.{u} ⟶ OpcyclesObjectZ X :=
  pathChainZ p ≫ (chainComplexZ X).pOpcycles 1

@[simp] theorem pathOpclassZ_refl (x : X) : pathOpclassZ (Path.refl x) = 0 := by
  unfold pathOpclassZ
  rw [pathChainZ, IntegralSingularLoopClass.pathSimplex_refl, ← constantSimplex_boundaryZ x]
  simp only [Category.assoc, HomologicalComplex.d_pOpcycles, Limits.comp_zero]

/-- Every actual concatenation relation is a literal integral singular two-boundary. -/
theorem pathOpclassZ_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathOpclassZ (p.trans q) = pathOpclassZ p + pathOpclassZ q := by
  have hz : (pathChainZ q - pathChainZ (p.trans q) + pathChainZ p) ≫
      (chainComplexZ X).pOpcycles 1 = 0 := by
    rw [← concatenationSimplex_boundaryZ p q, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change pathOpclassZ q - pathOpclassZ (p.trans q) + pathOpclassZ p = 0 at hz
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    pathOpclassZ p + pathOpclassZ q - pathOpclassZ (p.trans q) =
      pathOpclassZ q - pathOpclassZ (p.trans q) + pathOpclassZ p := by abel
    _ = 0 := hz

/-- The actual signed integer prism proves based-loop homotopy invariance in opcycles. -/
theorem pathOpclassZ_homotopy {x : X} {p q : Path x x} (H : Path.Homotopy p q) :
    pathOpclassZ p = pathOpclassZ q := by
  have hz : (pathChainZ q - pathChainZ p) ≫ (chainComplexZ X).pOpcycles 1 = 0 := by
    rw [← homotopyPrismZ_boundary H, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hz
  change pathOpclassZ q - pathOpclassZ p = 0 at hz
  exact (sub_eq_zero.mp hz).symm

@[simp] theorem pathOpclassZ_symm {a b : X} (p : Path a b) :
    pathOpclassZ p.symm = -pathOpclassZ p := by
  have hz : pathOpclassZ p + pathOpclassZ p.symm = 0 := by
    rw [← pathOpclassZ_trans]
    exact (pathOpclassZ_homotopy (Path.Homotopy.reflTransSymm p)).symm.trans
      (pathOpclassZ_refl a)
  apply add_left_cancel (a := pathOpclassZ p)
  simpa using hz

/-- Closing a genuine path adds its source correction and subtracts its target correction. -/
theorem closedPath_opclassZ {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    pathOpclassZ ((η a).trans (p.trans (η b).symm)) =
      pathOpclassZ p + pathOpclassZ (η a) - pathOpclassZ (η b) := by
  rw [pathOpclassZ_trans, pathOpclassZ_trans, pathOpclassZ_symm]
  abel

/-- Morphisms from the actual lifted integer coefficient are determined by its literal `1`. -/
theorem integerCoefficient_hom_ext {A : ModuleCat.{u} ℤ}
    {f g : integerCoefficient.{u} ⟶ A}
    (h : f.hom (ULift.up (1 : ℤ)) = g.hom (ULift.up (1 : ℤ))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = v.down • (ULift.up (1 : ℤ) : integerCoefficient.{u}) := by
    apply ULift.ext
    change v.down = v.down * 1
    simp
  rw [hv, f.hom.map_smul, g.hom.map_smul, h]

/-- Actual endpoint-path correction from singular integer zero-chains to actual opcycles. -/
def endpointOpcyclesZ {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexZ X).X 0 ⟶ OpcyclesObjectZ X :=
  Limits.Sigma.desc (fun s ↦
    pathOpclassZ (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))))

@[simp] theorem endpointOpcyclesZ_ι {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋0⦌) :
    (singularSet X).ιChainComplex s ≫ endpointOpcyclesZ η =
      pathOpclassZ (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))) := by
  apply Limits.Sigma.ι_comp_desc

@[simp] theorem endpointOpcyclesZ_constant {x : X} (η : ∀ y : X, Path x y) (y : X) :
    (singularSet X).ιChainComplex (constantSimplex 0 y) ≫ endpointOpcyclesZ η =
      pathOpclassZ (η y) := by
  rw [endpointOpcyclesZ_ι, constantSimplex, decodedSimplex_singularSimplex]
  rfl

/-- The actual integer differential `d₁ = target - source` supplies the endpoint correction. -/
theorem pathChainZ_endpointOpcyclesZ {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) :
    pathChainZ p ≫ (chainComplexZ X).d 1 0 ≫ endpointOpcyclesZ η =
      pathOpclassZ (η b) - pathOpclassZ (η a) := by
  rw [← Category.assoc, pathChainZ_boundary, Preadditive.sub_comp,
    endpointOpcyclesZ_constant, endpointOpcyclesZ_constant]

/-- Decoding an actual singular edge preserves its literal coefficient summand. -/
theorem pathChainZ_decodedSimplex (s : (singularSet X) _⦋1⦌) :
    pathChainZ (edgePath (decodedSimplex s)) = (singularSet X).ιChainComplex s := by
  rw [pathChainZ, pathSimplex_edgePath, singularSimplex_decodedSimplex]

/-- The actual loop homology map has its literal path edge as its opcycle image. -/
theorem loopClassMapZ_homologyι {x : X} (γ : Path x x) :
    loopClassMapZ γ ≫ (chainComplexZ X).homologyι 1 = pathOpclassZ γ := by
  rw [loopClassMapZ, Category.assoc, HomologicalComplex.homology_π_ι,
    ← Category.assoc, loopCycleZ_iCycles]
  rfl

/-- The actual forward map as a morphism of the unchanged integer module objects. -/
def forwardAbelianMapZ (x : X) : AbelianLoopObjectZ x ⟶ H1ZObject X :=
  ModuleCat.ofHom (forwardAbelianZ x)

/-- The literal based loop closing a continuous singular edge with the chosen actual paths. -/
def closedEdgePathZ {x : X} (η : ∀ y : X, Path x y)
    (σ : C(StdSimplex ℝ (Fin 2), X)) : Path x x :=
  (η (σ (StdSimplex.single (R := ℝ) 0))).trans
    ((edgePath σ).trans (η (σ (StdSimplex.single (R := ℝ) 1))).symm)

theorem closedEdgeClass_eq_closedEdgePathZ {x : X} (η : ∀ y : X, Path x y)
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    closedEdgeClass η σ = FundamentalGroup.fromPath ⟦closedEdgePathZ η σ⟧ := by
  rw [closedEdgeClass, closePathClass_eq_path]
  rfl

theorem closedEdgePathZ_opclass {x : X} (η : ∀ y : X, Path x y)
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    pathOpclassZ (closedEdgePathZ η σ) = pathOpclassZ (edgePath σ) +
      pathOpclassZ (η (σ (StdSimplex.single (R := ℝ) 0))) -
        pathOpclassZ (η (σ (StdSimplex.single (R := ℝ) 1))) :=
  closedPath_opclassZ η (edgePath σ)

/-- Forward-after-backward on one genuine integer singular edge has its closed-edge opclass. -/
theorem edgeAbelianMapZ_forward_opcycles {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋1⦌) :
    edgeAbelianMapZ η s ≫ forwardAbelianMapZ x ≫ (chainComplexZ X).homologyι 1 =
      pathOpclassZ (closedEdgePathZ η (decodedSimplex s)) := by
  apply integerCoefficient_hom_ext
  change ((chainComplexZ X).homologyι 1).hom
      (forwardAbelianZ x ((edgeAbelianMapZ η s).hom (ULift.up (1 : ℤ)))) =
    (pathOpclassZ (closedEdgePathZ η (decodedSimplex s))).hom (ULift.up (1 : ℤ))
  rw [edgeAbelianMapZ_apply]
  simp only [one_smul]
  have hc : closedEdgeAbelian η (decodedSimplex s) =
      Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath ⟦closedEdgePathZ η (decodedSimplex s)⟧)) := by
    rw [closedEdgeAbelian, closedEdgeClass_eq_closedEdgePathZ]
  rw [hc, forwardAbelianZ_loop]
  exact congrArg (fun f : integerCoefficient.{u} ⟶ OpcyclesObjectZ X ↦
    f.hom (ULift.up (1 : ℤ)))
      (loopClassMapZ_homologyι (closedEdgePathZ η (decodedSimplex s)))

/-- Actual endpoint correction on all integer singular one-chains, by coproduct extensionality. -/
theorem inverseChainZ_forward_opcycles {x : X} (η : ∀ y : X, Path x y) :
    inverseChainZ η ≫ forwardAbelianMapZ x ≫ (chainComplexZ X).homologyι 1 =
      (chainComplexZ X).pOpcycles 1 - (chainComplexZ X).d 1 0 ≫ endpointOpcyclesZ η := by
  apply (singularSet X).chainComplex_hom_ext
  intro s
  simp only [Preadditive.comp_sub, ← Category.assoc, inverseChainZ_ι]
  rw [Category.assoc, edgeAbelianMapZ_forward_opcycles, ← pathChainZ_decodedSimplex s]
  simp only [Category.assoc]
  change pathOpclassZ (closedEdgePathZ η (decodedSimplex s)) =
    pathOpclassZ (edgePath (decodedSimplex s)) -
      (pathChainZ (edgePath (decodedSimplex s)) ≫ (chainComplexZ X).d 1 0 ≫
        endpointOpcyclesZ η)
  rw [closedEdgePathZ_opclass, pathChainZ_endpointOpcyclesZ]
  abel

/-- The actual degree-one boundary kills cycles, giving the genuine integer H₁-side inverse. -/
theorem inverseH1MapZ_forwardAbelianMapZ {x : X} (η : ∀ y : X, Path x y) :
    inverseH1MapZ η ≫ forwardAbelianMapZ x = 𝟙 (H1ZObject X) := by
  apply (cancel_mono ((chainComplexZ X).homologyι 1)).1
  apply (cancel_epi ((chainComplexZ X).homologyπ 1)).1
  simp only [← Category.assoc, homologyπ_inverseH1MapZ]
  rw [Category.assoc, Category.assoc, inverseChainZ_forward_opcycles, Preadditive.comp_sub]
  simp only [← Category.assoc, HomologicalComplex.iCycles_d, Limits.zero_comp, sub_zero]
  change (chainComplexZ X).iCycles 1 ≫ (chainComplexZ X).pOpcycles 1 =
    ((chainComplexZ X).homologyπ 1 ≫ 𝟙 ((chainComplexZ X).homology 1)) ≫
      (chainComplexZ X).homologyι 1
  rw [Category.comp_id, HomologicalComplex.homology_π_ι]

theorem forward_backwardAbelianZ [PathConnectedSpace X] (x : X) (h : H1Z X) :
    forwardAbelianZ x (backwardAbelianZ x h) = h := by
  exact congrArg (fun f : H1ZObject X ⟶ H1ZObject X ↦ f.hom h)
    (inverseH1MapZ_forwardAbelianMapZ (endpointPathsZ x))

/-- The actual integral degree-one Hurewicz equivalence, from both proved inverse identities. -/
def degreeOneHurewiczZ [PathConnectedSpace X] (x : X) :
    AbelianLoopModuleZ x ≃ₗ[ℤ] H1Z X :=
  { forwardAbelianZ x with
    invFun := backwardAbelianZ x
    left_inv := backward_forwardAbelianZ x
    right_inv := forward_backwardAbelianZ x }

/-- Exact positive integral normalization on a literal based loop. -/
@[simp] theorem degreeOneHurewiczZ_loop [PathConnectedSpace X] (x : X) (γ : Path x x) :
    degreeOneHurewiczZ x
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) = loopClassZ γ :=
  forwardAbelianZ_loop x γ

/-- The equivalence is exactly the original frozen abelianized loop-class map. -/
@[simp] theorem degreeOneHurewiczZ_abelianization [PathConnectedSpace X] (x : X)
    (a : Abelianization (FundamentalGroup X x)) :
    degreeOneHurewiczZ x (Additive.ofMul a) =
      Multiplicative.toAdd (abelianizedLoopClassZ x a) := rfl

end KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
