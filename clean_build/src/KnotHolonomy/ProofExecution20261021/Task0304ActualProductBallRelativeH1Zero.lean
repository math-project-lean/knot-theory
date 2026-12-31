import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Homotopy.Path

/-!
Standard local relative H1 vanishing for the literal M199 product-ball pair.
The only local inputs are its genuine positive-radius ProductBallData and the
actual whole-K zero-section equivalence. Neither an H0 comparison, a relative
vanishing fact, nor a homology provider is supplied as a premise.

Validation status is recorded by the separate strict-run receipts. This working
source does not itself assert independent review or canonical adoption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace unitInterval ContinuousMap

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallRelativeH1Zero

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304ActualSingularRelativePair
open Task0304ActualProductBallMeridianIso

/-- Canonical augmentation naturality, proved on actual vertex chains. This is
not a degree-zero chain isomorphism: cycles and the homology quotient are used. -/
private theorem simplicial_h0_augmentation_naturality
    {X Y : SSet.{u}} (f : X ⟶ Y) (R : ModuleCat.{u} ℤ) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).1
  apply SSet.chainComplex_hom_ext
  intro x
  have hx : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
    simp
  simp only [← Category.assoc, hx]
  simp only [Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    SSet.ι_chainComplexMap_f,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

private theorem actual_h0_augmentation_naturality
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y) :
    (HnFunctorZ 0).map f ≫
      (TopCat.of Y).singularHomology₀ε integerCoefficient.{u} =
      (TopCat.of X).singularHomology₀ε integerCoefficient.{u} := by
  change SSet.homologyMap (TopCat.toSSet.map f) integerCoefficient.{u} 0 ≫
      (TopCat.toSSet.obj (TopCat.of Y)).homology₀ε integerCoefficient.{u} =
      (TopCat.toSSet.obj (TopCat.of X)).homology₀ε integerCoefficient.{u}
  exact simplicial_h0_augmentation_naturality _ _

/-- This is the ACTUAL map of f, identified canonically by augmentation. An
abstract isomorphism of the two underlying groups would not prove this claim. -/
theorem actual_h0_map_isIso_of_pathConnected :
    ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      [PathConnectedSpace X] [PathConnectedSpace Y]
      (f : TopCat.of X ⟶ TopCat.of Y),
      IsIso ((HnFunctorZ 0).map f) := by
  intro X Y _ _ _ _ f
  exact IsIso.of_isIso_fac_right (actual_h0_augmentation_naturality f)

/-- Genuine homotopy equivalences preserve pathconnectedness. Nonemptiness is
transported by the actual inverse map; the homotopy provides the endpoint paths. -/
private theorem pathConnectedSpace_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  refine ⟨Nonempty.map e.invFun (inferInstance : Nonempty Y), ?_⟩
  intro x y
  exact (show Joined x (e.invFun (e.toFun x)) from ⟨(H.evalAt x).symm⟩).trans
    (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
      e.invFun.continuous).trans (show Joined (e.invFun (e.toFun y)) y from ⟨H.evalAt y⟩))

/-- Actual ambient H1 vanishing with the original universe-u coefficient object.
The proof uses a genuine contraction to the same-universe point. -/
private theorem actual_h1_isZero_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero (HnObjectZ 1 X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (ULift.{u} Unit)
  let f : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) := TopCat.ofHom e.toFun
  let g : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have hH : (HnFunctorZ 1).map (f ≫ g) =
      (HnFunctorZ 1).map (𝟙 (TopCat.of X)) := by
    exact (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) from H).congr_homologyMap_singularChainComplexFunctor integerCoefficient.{u} 1
  have hpoint : IsZero (HnObjectZ 1 (ULift.{u} Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℤ) 1 integerCoefficient.{u} (TopCat.of (ULift.{u} Unit)) (by decide)
  apply (IsZero.iff_id_eq_zero (HnObjectZ 1 X)).2
  calc
    𝟙 (HnObjectZ 1 X) =
        (HnFunctorZ 1).map (𝟙 (TopCat.of X)) := ((HnFunctorZ 1).map_id _).symm
    _ = (HnFunctorZ 1).map (f ≫ g) := hH.symm
    _ = (HnFunctorZ 1).map f ≫ (HnFunctorZ 1).map g :=
      (HnFunctorZ 1).map_comp f g
    _ = 0 := by rw [hpoint.eq_zero_of_tgt ((HnFunctorZ 1).map f), zero_comp]

/-- The unchanged standard LES H1(X) -> H1(X,U) -> H0(U) -> H0(X).
Its actual inclusion H0 map is proved invertible, not supplied as a premise. -/
theorem actual_relative_h1_isZero_of_contractible_pathConnected_subspace :
    ∀ (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
      (U : Set X) [PathConnectedSpace ↥U],
      IsZero ((actualSingularPair X U).homology integerCoefficient.{u} 1) := by
  intro X _ _ U _
  let : Subsingleton (HnZ 1 X) :=
    ModuleCat.subsingleton_of_isZero (actual_h1_isZero_of_contractible X)
  let P := actualSingularPair X U
  let δ : (P.homology integerCoefficient.{u} 1 : ModuleCat.{u} ℤ) ⟶
      HnObjectZ 0 ↥U := P.homologyδ integerCoefficient.{u} 1 0
  let i : HnObjectZ 0 ↥U ⟶ HnObjectZ 0 X :=
    (HnFunctorZ 0).map (actualSubsetInclusion X U)
  letI : IsIso i := actual_h0_map_isIso_of_pathConnected ↥U X
    (actualSubsetInclusion X U)
  have hi : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp inferInstance
  have hδi : δ ≫ i = 0 := P.homologyδ_comp integerCoefficient.{u} 1 0
  have hExact := P.homology_exact₃ integerCoefficient.{u} 1 0
  have hzero : ∀ y : (P.homology integerCoefficient.{u} 1 : ModuleCat.{u} ℤ),
      y = 0 := by
    intro y
    have hδy : δ.hom y = 0 := by
      apply hi
      simpa using congrArg
        (fun f : P.homology integerCoefficient.{u} 1 ⟶ HnObjectZ 0 X => f.hom y) hδi
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExact y hδy
    have hz0 : z = 0 := Subsingleton.elim (α := HnZ 1 X) z 0
    rw [← hz,hz0,map_zero]
  let : Subsingleton (P.homology integerCoefficient.{u} 1 : ModuleCat.{u} ℤ) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- A concrete nonempty witness is the physical inverse image of Circle's 1.
No empty-space connectedness convention is used. -/
theorem liftedPatchPuncture_nonempty :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
      (a : Plane) (D : ProductBallData c E a),
      Nonempty ↥(liftedPatchPunctureSet.{u} c E K a D) := by
  intro c E K hZero a D
  exact ⟨(liftedPatchPunctureHomeomorph.{u} c E K a D).symm
    (ULift.up ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1))⟩

/-- Genuine pathconnectedness of the literal subtype-of-ULift puncture. -/
theorem liftedPatchPuncture_pathConnected :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
      (a : Plane) (D : ProductBallData c E a),
      PathConnectedSpace ↥(liftedPatchPunctureSet.{u} c E K a D) := by
  intro c E K hZero a D
  letI : PathConnectedSpace (ULift.{u} Circle) :=
    (Homeomorph.ulift (X := Circle)).symm.pathConnectedSpace
  exact pathConnectedSpace_of_homotopyEquiv
    ((liftedPatchPunctureHomeomorph.{u} c E K a D).toHomotopyEquiv.trans
      (liftedPuncturedPatchCircleHomotopyEquiv.{u} c E K hZero a D))

/-- The H0 map of the literal inclusion of the actual local pair is invertible. -/
theorem patch_h0_inclusion_isIso :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
      (a : Plane) (D : ProductBallData c E a),
      IsIso ((HnFunctorZ 0).map
        (actualSubsetInclusion (ULift.{u} (Patch c E a D))
          (liftedPatchPunctureSet.{u} c E K a D))) := by
  intro c E K hZero a D
  letI := liftedPatchPuncture_pathConnected.{u} c E K hZero a D
  exact actual_h0_map_isIso_of_pathConnected _ _ _

/-- Main: standard relative H1 of the literal product-ball pair vanishes.
Only genuine geometric D and the actual K-zero-section equivalence are inputs. -/
theorem patch_relative_h1_isZero :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
      (a : Plane) (D : ProductBallData c E a),
      IsZero ((actualSingularPair (ULift.{u} (Patch c E a D))
        (liftedPatchPunctureSet.{u} c E K a D)).homology integerCoefficient.{u} 1) := by
  intro c E K hZero a D
  letI := liftedPatchPuncture_pathConnected.{u} c E K hZero a D
  exact actual_relative_h1_isZero_of_contractible_pathConnected_subspace _ _

end KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallRelativeH1Zero
