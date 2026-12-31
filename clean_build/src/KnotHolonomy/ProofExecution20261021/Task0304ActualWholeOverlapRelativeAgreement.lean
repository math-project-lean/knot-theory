import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativePatchBoundaryAgreement
import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2Generation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. This draft proves only the proposed equality
of the two original relative meridian functionals on the ENTIRE overlap pair.
The actual standard relative H2, coefficient object, chart sources, physical
points, genuine connecting morphisms and literal inclusion maps are retained.

An actual open cover of the overlap consists of the away-from-K region and
inverse images of genuine common product patches with the already established
relative patch agreement. The away pair has isomorphic inclusion and zero
relative homology. On a patch, literal pair-map triangles pull its agreement
back. Actual arbitrary-cover generation then detects equality on all H2.

The final packet consumer chooses ONE original M259 family and derives all
the local premises. No whole-overlap equality, gluing, generation oracle,
relative-inclusion Mono, general boundary isomorphism, global compactness,
connectedness, or Nonempty ambient-space premise is assumed. No global Thom
functional, W/framing, fixed Gauss, or new 03.04 core completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso Task0304ActualPatchMeridianAgreement
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualLocalPathReplacement Task0304ActualGeometricPathAvoidance
open Task0304ActualRelativePatchBoundaryAgreement
open Task0304ActualOpenCoverRelativeH2Generation

private abbrev Overlap
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane)) :
    Set SphereChart.E4 := Ep.source ∩ Eq.source

private def openAmbientToLocal (V : Set SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hVE : V ⊆ E.source) : C(ULift.{u} ↥V, ULift.{u} ↥E.source) :=
  ⟨fun x => ULift.up ⟨x.down.val, hVE x.down.property⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

private def openPunctureToLocal (V : Set SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hVE : V ⊆ E.source) :
    C(Subtype (fun x : ULift.{u} ↥V => x.down.val ∉ K),
      Subtype (fun x : ULift.{u} ↥E.source => x.down.val ∉ K)) :=
  ⟨fun x => ⟨openAmbientToLocal.{u} V E hVE x.val, x.property⟩,
    ((openAmbientToLocal.{u} V E hVE).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

private def relativeOpenToLocalPair (V : Set SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hVE : V ⊆ E.source) :
    actualSingularPair (ULift.{u} ↥V) (fun x : ULift.{u} ↥V => x.down.val ∉ K) ⟶
      actualSingularPair (ULift.{u} ↥E.source)
        (fun x : ULift.{u} ↥E.source => x.down.val ∉ K) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom (openPunctureToLocal.{u} V E K hVE)))
    (TopCat.toSSet.map (TopCat.ofHom (openAmbientToLocal.{u} V E hVE))) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- The two literal physical inclusions from the SAME ordered overlap. -/
def overlapToLocalPair
    (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hVE : Ep.source ∩ Eq.source ⊆ E.source) :
    actualSingularPair (ULift.{u} ↥(Ep.source ∩ Eq.source))
        (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) ⟶
      actualSingularPair (ULift.{u} ↥E.source)
        (fun x : ULift.{u} ↥E.source => x.down.val ∉ K) :=
  relativeOpenToLocalPair.{u} (Ep.source ∩ Eq.source) E K hVE

/-- Pull back the existing actual local relative functional along that map. -/
def overlapRelativeFunctional (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (hVE : Ep.source ∩ Eq.source ⊆ E.source) :
    actualRelativeH2Z (ULift.{u} ↥(Ep.source ∩ Eq.source))
      (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) →ₗ[ℤ] ℤ :=
  (localRelativeMeridianFunctional.{u} c E K hZero).comp
    (SSetPair.homologyMap (overlapToLocalPair.{u} Ep Eq E K hVE)
      integerCoefficient.{u} 2).hom

/-- Complete actual DATA type, with no equality of functionals as a premise. -/
theorem native_data_full_type_00 :
    ((@overlapToLocalPair.{u} :
      ∀ (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
        (K : Set SphereChart.E4) (hVE : Ep.source ∩ Eq.source ⊆ E.source),
        actualSingularPair (ULift.{u} ↥(Ep.source ∩ Eq.source))
            (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) ⟶
          actualSingularPair (ULift.{u} ↥E.source)
            (fun x : ULift.{u} ↥E.source => x.down.val ∉ K)) =
      @overlapToLocalPair.{u}) := rfl

/-- Complete type of the actual pulled-back functional. -/
theorem native_data_full_type_01 :
    ((@overlapRelativeFunctional.{u} :
      ∀ (c : Plane ≃L[ℝ] ℂ)
        (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
        (K : Set SphereChart.E4)
        (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
        (hVE : Ep.source ∩ Eq.source ⊆ E.source),
        actualRelativeH2Z (ULift.{u} ↥(Ep.source ∩ Eq.source))
          (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) →ₗ[ℤ] ℤ) =
      @overlapRelativeFunctional.{u}) := rfl

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf, hg, h]
  · exact h

/-- A pair with whole left subset is literally the cokernel of an isomorphism. -/
private theorem actualRelativeHomology_isZero_of_forall_mem
    (Y : Type u) [TopologicalSpace Y] (U : Set Y)
    (hU : ∀ y : Y, y ∈ U) (n : ℕ) :
    IsZero ((actualSingularPair Y U).homology integerCoefficient.{u} n) := by
  let e : ↥U ≃ₜ Y :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, hU y⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  letI : IsIso (actualSubsetInclusion Y U) := by
    change IsIso (TopCat.isoOfHomeo
      (X := TopCat.of ↥U) (Y := TopCat.of Y) e).hom
    infer_instance
  haveI : IsIso (actualSingularPair Y U).hom := by
    change IsIso (TopCat.toSSet.map (actualSubsetInclusion Y U))
    infer_instance
  exact (HomologicalComplex.homologyFunctor
    (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map_isZero
      ((actualSingularPair Y U).isZero_chainComplex integerCoefficient.{u})

private theorem away_subset_relative_homology_isZero
    (X : Type u) [TopologicalSpace X] (A B : Set X)
    (hBA : B ⊆ A) (n : ℕ) :
    IsZero ((actualSubsetSourcePair X B A).homology integerCoefficient.{u} n) := by
  change IsZero ((actualSingularPair ↥B
    (actualIntersectionInU X B A)).homology integerCoefficient.{u} n)
  exact actualRelativeHomology_isZero_of_forall_mem
    ↥B (actualIntersectionInU X B A) (fun y => hBA y.property) n

private def patchInOverlap (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c Ep a) :
    Set (ULift.{u} ↥(Ep.source ∩ Eq.source)) :=
  fun x => x.down.val ∈ patchSet c Ep a D

private def patchRestrictionAmbient (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c Ep a) :
    C(↥(patchInOverlap.{u} c Ep Eq a D), ULift.{u} (Patch c Ep a D)) :=
  ⟨fun x => ULift.up ⟨x.val.down.val, x.property⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp
        (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)⟩

private def patchRestrictionPuncture (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a) :
    C(↥(actualIntersectionInU (ULift.{u} ↥(Ep.source ∩ Eq.source))
        (patchInOverlap.{u} c Ep Eq a D)
        (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K)),
      ↥(liftedPatchPunctureSet.{u} c Ep K a D)) :=
  ⟨fun x => ⟨patchRestrictionAmbient.{u} c Ep Eq a D x.val, x.property⟩,
    ((patchRestrictionAmbient.{u} c Ep Eq a D).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

/-- A literal physical inclusion into the full patch; no inverse is required. -/
private def patchRestrictionToPatch (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a) :
    actualSubsetSourcePair (ULift.{u} ↥(Ep.source ∩ Eq.source))
        (patchInOverlap.{u} c Ep Eq a D)
        (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) ⟶
      actualSingularPair (ULift.{u} (Patch c Ep a D))
        (liftedPatchPunctureSet.{u} c Ep K a D) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      (patchRestrictionPuncture.{u} c Ep Eq K a D)))
    (TopCat.toSSet.map (TopCat.ofHom
      (patchRestrictionAmbient.{u} c Ep Eq a D))) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- Both composites forget only subtype/ULift parentheses of the SAME point. -/
private theorem patch_restriction_triangle (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hVE : Ep.source ∩ Eq.source ⊆ E.source)
    (hDE : patchSet c Ep a D ⊆ E.source) :
    actualSubsetPairMap (ULift.{u} ↥(Ep.source ∩ Eq.source))
        (patchInOverlap.{u} c Ep Eq a D)
        (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K) ≫
        overlapToLocalPair.{u} Ep Eq E K hVE =
      patchRestrictionToPatch.{u} c Ep Eq K a D ≫
        relativePatchToLocalPair.{u} c Ep E K a D hDE := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
    TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem patch_restriction_functionals (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
    (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
    (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source)
    (hAgree : (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
        (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
          integerCoefficient.{u} 2).hom =
      (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
        (SSetPair.homologyMap
          (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
          integerCoefficient.{u} 2).hom) :
    (overlapRelativeFunctional.{u} c Ep Eq Eq K hZeroQ (fun _ hx => hx.2)).comp
        (SSetPair.homologyMap
          (actualSubsetPairMap (ULift.{u} ↥(Ep.source ∩ Eq.source))
            (patchInOverlap.{u} c Ep Eq a D)
            (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K))
          integerCoefficient.{u} 2).hom =
      (overlapRelativeFunctional.{u} c Ep Eq Ep K hZeroP (fun _ hx => hx.1)).comp
        (SSetPair.homologyMap
          (actualSubsetPairMap (ULift.{u} ↥(Ep.source ∩ Eq.source))
            (patchInOverlap.{u} c Ep Eq a D)
            (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K))
          integerCoefficient.{u} 2).hom := by
  have tq := congrArg (fun f => SSetPair.homologyMap f integerCoefficient.{u} 2)
    (patch_restriction_triangle.{u} c Ep Eq Eq K a D (fun _ hx => hx.2) hDq)
  have tp := congrArg (fun f => SSetPair.homologyMap f integerCoefficient.{u} 2)
    (patch_restriction_triangle.{u} c Ep Eq Ep K a D
      (fun _ hx => hx.1) (fun _ hx => hx.1))
  simp only [SSetPair.homologyMap_comp] at tq tp
  apply LinearMap.ext
  intro z
  have tqz := congrArg (fun f => f.hom z) tq
  have tpz := congrArg (fun f => f.hom z) tp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at tqz tpz
  change localRelativeMeridianFunctional c Eq K hZeroQ
      ((SSetPair.homologyMap (overlapToLocalPair Ep Eq Eq K (fun _ hx => hx.2))
        integerCoefficient.{u} 2).hom
        ((SSetPair.homologyMap
          (actualSubsetPairMap (ULift.{u} ↥(Ep.source ∩ Eq.source))
            (patchInOverlap c Ep Eq a D)
            (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K))
          integerCoefficient.{u} 2).hom z)) = _
  have hFull := congrArg (fun f => f
    ((SSetPair.homologyMap (patchRestrictionToPatch c Ep Eq K a D)
      integerCoefficient.{u} 2).hom z)) hAgree
  exact (congrArg (localRelativeMeridianFunctional c Eq K hZeroQ) tqz).trans
    (hFull.trans (congrArg (localRelativeMeridianFunctional c Ep K hZeroP) tpz).symm)

private theorem linearMap_list_image_eq {M : Type u} [AddCommGroup M] [Module ℤ M]
    {α : Type*} (f g : M →ₗ[ℤ] ℤ) (l : List α) (t : α → M)
    (h : ∀ a ∈ l, f (t a) = g (t a)) :
    f ((l.map t).sum) = g ((l.map t).sum) := by
  revert h
  induction l with
  | nil => intro h; simp
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, map_add]
    rw [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Actual open-cover H2 generation detects equality of the ORIGINAL maps. -/
private theorem relative_h2_linearMap_eq_of_cover
    (X : Type u) [TopologicalSpace X] (A : Set X)
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A)
    (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
    (f g : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)
      →ₗ[ℤ] ℤ)
    (hRestrict : ∀ B ∈ F,
      f.comp (SSetPair.homologyMap (actualSubsetPairMap X B A)
        integerCoefficient.{u} 2).hom =
      g.comp (SSetPair.homologyMap (actualSubsetPairMap X B A)
        integerCoefficient.{u} 2).hom) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨l, hl, hs⟩ := actual_open_cover_relative_h2_generation_of_basis
    X A hA hB F hF hopen hcover z
  let t := fun p : Σ B : Set X,
      ((actualSubsetSourcePair X B A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) =>
    (SSetPair.homologyMap (actualSubsetPairMap X p.1 A) integerCoefficient.{u} 2).hom p.2
  have hpoint : ∀ p ∈ l, f (t p) = g (t p) := by
    intro p hp
    exact congrArg (fun h => h p.2) (hRestrict p.1 (hl p hp))
  calc
    f z = f ((l.map t).sum) := congrArg f hs.symm
    _ = g ((l.map t).sum) := linearMap_list_image_eq f g l t hpoint
    _ = g z := congrArg g hs

/-- Honest local-germ input is the already established equality on a genuine
full patch near every K point. The conclusion is equality on ENTIRE overlap H2. -/
theorem actual_whole_overlap_relative_agreement_of_patch_germs :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
      (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
      (hK : IsClosed K)
      (hB : PuncturedContractibleBasis
        (fun x : ULift.{u} ↥(Ep.source ∩ Eq.source) => x.down.val ∉ K))
      (hGerms : ∀ x : SphereChart.E4,
        x ∈ K → x ∈ Ep.source → x ∈ Eq.source →
        let a := (Ep x).1
        ∃ D : ProductBallData c Ep a,
          ∃ hDq : patchSet c Ep a D ⊆ Eq.source,
            x ∈ patchSet c Ep a D ∧
            (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
              (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
                integerCoefficient.{u} 2).hom =
            (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
              (SSetPair.homologyMap
                (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
                integerCoefficient.{u} 2).hom),
      overlapRelativeFunctional.{u} c Ep Eq Eq K hZeroQ (fun _ hx => hx.2) =
        overlapRelativeFunctional.{u} c Ep Eq Ep K hZeroP (fun _ hx => hx.1) := by
  intro c Ep Eq K hZeroP hZeroQ hK hB hGerms
  classical
  let X := ULift.{u} ↥(Ep.source ∩ Eq.source)
  let A : Set X := fun x => x.down.val ∉ K
  have hA : IsOpen A := hK.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_uliftDown)
  let F : Set (Set X) := fun B => B = A ∨
    ∃ (a : Plane) (D : ProductBallData c Ep a)
      (hDq : patchSet c Ep a D ⊆ Eq.source),
      B = patchInOverlap.{u} c Ep Eq a D ∧
        (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
          (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
            integerCoefficient.{u} 2).hom =
        (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
          (SSetPair.homologyMap
            (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
            integerCoefficient.{u} 2).hom
  have hF : F.Nonempty := ⟨A, Or.inl rfl⟩
  have hopen : ∀ B ∈ F, IsOpen B := by
    intro B hBF
    rcases hBF with rfl | ⟨a,D,hDq,rfl,hAgree⟩
    · exact hA
    · exact (patchSet_isOpen c Ep a D).preimage
        (continuous_subtype_val.comp continuous_uliftDown)
  have hcover : ⋃₀ F = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      by_cases hx : x ∈ A
      · exact Set.mem_sUnion.mpr ⟨A, Or.inl rfl, hx⟩
      · have hxK : x.down.val ∈ K := not_not.mp hx
        obtain ⟨D,hDq,hxD,hAgree⟩ := hGerms x.down.val hxK
          x.down.property.1 x.down.property.2
        exact Set.mem_sUnion.mpr
          ⟨patchInOverlap c Ep Eq (Ep x.down.val).1 D,
            Or.inr ⟨(Ep x.down.val).1,D,hDq,rfl,hAgree⟩,hxD⟩
  apply relative_h2_linearMap_eq_of_cover X A hA hB F hF hopen hcover
  intro B hBF
  rcases hBF with rfl | ⟨a,D,hDq,rfl,hAgree⟩
  · have h0 := away_subset_relative_homology_isZero X A A (fun _ hx => hx) 2
    letI : Subsingleton
        ((actualSubsetSourcePair X A A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) :=
      ModuleCat.subsingleton_of_isZero h0
    apply LinearMap.ext
    intro z
    have hz : z = 0 := Subsingleton.elim _ _
    simp only [LinearMap.comp_apply, hz, map_zero]
  · exact patch_restriction_functionals c Ep Eq K hZeroP hZeroQ a D hDq hAgree

/-- ONE original positive family supplies every patch germ. All broad
witnesses and every SAME original P retain the SAME actual overlap pair. -/
theorem ball_safe_packet_actual_whole_overlap_relative_agreements :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      ∃ cSigma : ChartedSpace Plane P.Sigma,
        letI : ChartedSpace Plane P.Sigma := cSigma
        ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
          letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
          ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
          (∀ p : P.Sigma, Injective
            (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
          ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
            (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
            C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
            (∀ d1 ∈ C, ∀ d2 ∈ C,
              ∀ y ∈ (d1.symm.trans d2).source,
                0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
            ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
              ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                  y ∈ P.K ↔ ((A p).E y).2 = 0,
                ∀ p q : P.Sigma,
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                    (hZero q) (fun _ hx => hx.2) =
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                    (hZero p) (fun _ hx => hx.1) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hGerms⟩ :=
    ball_safe_packet_actual_relative_patch_agreements e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hK := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  intro p q
  exact actual_whole_overlap_relative_agreement_of_patch_germs c (A p).E (A q).E
    P.K (hZero p) (hZero q) hK
    (actualPuncturedContractibleBasisA c P.K hK hCharts
      ((A p).E.source ∩ (A q).E.source)
      ((A p).E.open_source.inter (A q).E.open_source))
    (hGerms p q)

end KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
