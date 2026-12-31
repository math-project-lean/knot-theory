import KnotHolonomy.Topology.SingularPathOpcycles

/-!
# Actual degree-one rational Hurewicz inverse laws

The frozen actual forward/backward maps are compared using genuine singular
opcycles and literal endpoint corrections. No inverse property is assumed.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.RationalHurewicz
open Geometry.SurfaceHomology SingularLoopClass SingularTrianglePi1 SingularPathOpcycles
variable {X : Type u} [TopologicalSpace X]

/-- The actual backward map on a literal loop class before endpoint-path normalization. -/
theorem inverseH1_loopClass {x : X} (η : ∀ y : X, Path x y) (γ : Path x x) :
    inverseH1 η (loopClass γ) = (1 : ℚ) ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.of (closePathClass η γ)) := by
  have h : loopClassMap γ ≫ inverseH1Map η = edgeTensorMap η (pathSimplex γ) := by
    rw [loopClassMap, Category.assoc, homologyπ_inverseH1Map, ← Category.assoc,
      loopCycle_iCycles, pathChain, inverseChain_ι]
  have hv := congrArg (fun f : rationalCoefficient.{u} ⟶ TensorObject x ↦
    f.hom (ULift.up (1 : ℚ))) h
  change inverseH1 η (loopClass γ) = (edgeTensorMap η (pathSimplex γ)).hom (ULift.up (1 : ℚ)) at hv
  rw [edgeTensorMap_apply, decodedSimplex_pathSimplex] at hv
  simpa [closedEdgeAbelian, closedEdgeClass_path] using hv

/-- Literal basepoint-refl normalization of the actual backward map on a loop generator. -/
@[simp] theorem backwardTensor_loop [PathConnectedSpace X] (x : X) (γ : Path x x) :
    backwardTensor x (loopClass γ) = (1 : ℚ) ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) := by
  change inverseH1 (selectedEndpointPaths x) (loopClass γ) = _
  rw [inverseH1_loopClass, closePathClass_loop (selectedEndpointPaths x) (selectedEndpointPaths_self x)]

/-- The actual tensor-side inverse law, by actual abelianization/path quotient and tensor induction. -/
theorem backward_forward [PathConnectedSpace X] (x : X) (z : ℚ ⊗[ℤ] AbelianLoopModule x) :
    backwardTensor x (forwardTensor x z) = z := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro q a
    change backwardTensor x (forwardTensor x (q ⊗ₜ[ℤ] Additive.ofMul (Additive.toMul a))) =
      q ⊗ₜ[ℤ] Additive.ofMul (Additive.toMul a)
    refine QuotientGroup.induction_on (Additive.toMul a) ?_
    intro p
    refine Quotient.inductionOn p ?_
    intro γ
    change backwardTensor x (forwardTensor x (q ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)))) =
      q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))
    rw [forwardTensor_loop, map_smul, backwardTensor_loop, TensorProduct.smul_tmul']
    simp
  · intro z w hz hw
    simp only [map_add, hz, hw]


/-- The actual forward linear map as a morphism of the unchanged H1 ModuleCat objects. -/
def forwardTensorMap (x : X) : TensorObject x ⟶ H1Object X := ModuleCat.ofHom (forwardTensor x)

/-- The literal based loop closing a continuous singular edge with actual endpoint paths. -/
def closedEdgePath {x : X} (η : ∀ y : X, Path x y) (σ : C(StdSimplex ℝ (Fin 2), X)) : Path x x :=
  (η (σ (StdSimplex.single (R := ℝ) 0))).trans
    ((edgePath σ).trans (η (σ (StdSimplex.single (R := ℝ) 1))).symm)

theorem closedEdgeClass_eq_closedEdgePath {x : X} (η : ∀ y : X, Path x y)
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    closedEdgeClass η σ = FundamentalGroup.fromPath ⟦closedEdgePath η σ⟧ := by
  rw [closedEdgeClass, closePathClass_eq_path]
  rfl

theorem closedEdgePath_opclass {x : X} (η : ∀ y : X, Path x y) (σ : C(StdSimplex ℝ (Fin 2), X)) :
    pathOpclass (closedEdgePath η σ) = pathOpclass (edgePath σ) +
      pathOpclass (η (σ (StdSimplex.single (R := ℝ) 0))) -
        pathOpclass (η (σ (StdSimplex.single (R := ℝ) 1))) :=
  closedPath_opclass η (edgePath σ)

/-- The actual forward/backward comparison on one genuine singular chain summand. -/
theorem edgeTensorMap_forward_opcycles {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋1⦌) :
    edgeTensorMap η s ≫ forwardTensorMap x ≫ (chainComplexQ X).homologyι 1 =
      pathOpclass (closedEdgePath η (decodedSimplex s)) := by
  apply rationalCoefficient_hom_ext
  change ((chainComplexQ X).homologyι 1).hom
      (forwardTensor x ((edgeTensorMap η s).hom (ULift.up (1 : ℚ)))) =
    (pathOpclass (closedEdgePath η (decodedSimplex s))).hom (ULift.up (1 : ℚ))
  rw [edgeTensorMap_apply]
  simp only [one_smul]
  have hc : closedEdgeAbelian η (decodedSimplex s) =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦closedEdgePath η (decodedSimplex s)⟧)) := by
    rw [closedEdgeAbelian, closedEdgeClass_eq_closedEdgePath]
  rw [hc, forwardTensor_loop]
  simp only [one_smul]
  exact congrArg (fun f : rationalCoefficient.{u} ⟶ OpcyclesObject X ↦
    f.hom (ULift.up (1 : ℚ))) (loopClassMap_homologyι (closedEdgePath η (decodedSimplex s)))

/-- Actual endpoint correction on all genuine singular 1-chains, proved by coproduct extensionality. -/
theorem inverseChain_forward_opcycles {x : X} (η : ∀ y : X, Path x y) :
    inverseChain η ≫ forwardTensorMap x ≫ (chainComplexQ X).homologyι 1 =
      (chainComplexQ X).pOpcycles 1 - (chainComplexQ X).d 1 0 ≫ endpointOpcycles η := by
  apply (singularSet X).chainComplex_hom_ext
  intro s
  simp only [Preadditive.comp_sub, ← Category.assoc, inverseChain_ι]
  rw [Category.assoc, edgeTensorMap_forward_opcycles, ← pathChain_decodedSimplex s]
  simp only [Category.assoc]
  change pathOpclass (closedEdgePath η (decodedSimplex s)) =
    pathOpclass (edgePath (decodedSimplex s)) -
      (pathChain (edgePath (decodedSimplex s)) ≫ (chainComplexQ X).d 1 0 ≫ endpointOpcycles η)
  rw [closedEdgePath_opclass, pathChain_endpointOpcycles]
  abel

/-- Actual H1-side inverse law: d1 annihilates genuine cycles, so the endpoint correction vanishes. -/
theorem inverseH1Map_forwardTensorMap {x : X} (η : ∀ y : X, Path x y) :
    inverseH1Map η ≫ forwardTensorMap x = 𝟙 (H1Object X) := by
  apply (cancel_mono ((chainComplexQ X).homologyι 1)).1
  apply (cancel_epi ((chainComplexQ X).homologyπ 1)).1
  simp only [← Category.assoc, homologyπ_inverseH1Map]
  rw [Category.assoc, Category.assoc, inverseChain_forward_opcycles, Preadditive.comp_sub]
  simp only [← Category.assoc, HomologicalComplex.iCycles_d, Limits.zero_comp, sub_zero]
  change (chainComplexQ X).iCycles 1 ≫ (chainComplexQ X).pOpcycles 1 =
    ((chainComplexQ X).homologyπ 1 ≫ 𝟙 ((chainComplexQ X).homology 1)) ≫ (chainComplexQ X).homologyι 1
  rw [Category.comp_id, HomologicalComplex.homology_π_ι]

/-- The actual H1-side function inverse law for the actual normalized backward map. -/
theorem forward_backward [PathConnectedSpace X] (x : X) (h : H1Q X) :
    forwardTensor x (backwardTensor x h) = h := by
  exact congrArg (fun f : H1Object X ⟶ H1Object X ↦ f.hom h)
    (inverseH1Map_forwardTensorMap (selectedEndpointPaths x))

/-- The actual degree-one rational Hurewicz linear equivalence, from the two proved inverse laws. -/
def degreeOneHurewiczQ [PathConnectedSpace X] (x : X) :
    (ℚ ⊗[ℤ] AbelianLoopModule x) ≃ₗ[ℚ] H1Q X :=
  { forwardTensor x with
    invFun := backwardTensor x
    left_inv := backward_forward x
    right_inv := forward_backward x }

/-- Exact positive coefficient/loop normalization of the actual equivalence. -/
@[simp] theorem degreeOneHurewiczQ_loop [PathConnectedSpace X] (x : X) (q : ℚ) (γ : Path x x) :
    degreeOneHurewiczQ x (q ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) = q • loopClass γ :=
  forwardTensor_loop x q γ

end KnotHolonomy.Topology.RationalHurewicz



