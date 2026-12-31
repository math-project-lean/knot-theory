import KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2FunctionalGluing
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. This draft actually assembles a compatible local
meridian family from the SAME oriented original chart family. Its open cover
contains away subsets with zero value and chart-contained subsets with the
literal pullback of the existing chart-relative functional. The whole-overlap
agreement proves compatibility and independence of chart/source choices.

M271 remains a separately kernel-unchecked SOURCE_ONLY dependency. Its native
work is outside this draft. No registration, Lean or canonical claim is made here. No W, framing, Gauss or new core credit is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso Task0304ActualPatchMeridianAgreement
open Task0304ActualRelativePatchBoundaryAgreement Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualContractibleRelativeBoundary Task0304ActualLocalPathReplacement
open Task0304ActualGeometricPathAvoidance Task0304ActualOpenCoverRelativeH2FunctionalGluing

private abbrev Ambient := ULift.{u} ↥(Set.univ : Set SphereChart.E4)
private def complement (K : Set SphereChart.E4) : Set Ambient.{u} :=
  fun x => x.down.val ∉ K
private def liftedOpen (V : Set SphereChart.E4) : Set Ambient.{u} :=
  fun x => x.down.val ∈ V
private abbrev RH (K : Set SphereChart.E4) (B : Set Ambient.{u}) : ModuleCat.{u} ℤ :=
  (actualSubsetSourcePair Ambient.{u} B (complement K)).homology integerCoefficient.{u} 2
private abbrev GH (K : Set SphereChart.E4) : ModuleCat.{u} ℤ :=
  (actualSingularPair Ambient.{u} (complement K)).homology integerCoefficient.{u} 2
private abbrev Functional (K : Set SphereChart.E4) (B : Set Ambient.{u}) :=
  RH K B →ₗ[ℤ] ℤ

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf,hg,h]
  · exact h

private def subsetToOpenAmbient (B : Set Ambient.{u}) (V : Set SphereChart.E4)
    (hBV : ∀ x ∈ B, x.down.val ∈ V) : C(↥B, ULift.{u} ↥V) :=
  ⟨fun x => ULift.up ⟨x.val.down.val,hBV x.val x.property⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp
        (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)⟩

private def subsetToOpenPuncture (K : Set SphereChart.E4)
    (B : Set Ambient.{u}) (V : Set SphereChart.E4)
    (hBV : ∀ x ∈ B, x.down.val ∈ V) :
    C(↥(actualIntersectionInU Ambient.{u} B (complement K)),
      Subtype (fun y : ULift.{u} ↥V => y.down.val ∉ K)) :=
  ⟨fun x => ⟨subsetToOpenAmbient B V hBV x.val,x.property⟩,
    ((subsetToOpenAmbient B V hBV).continuous.comp continuous_subtype_val).subtype_mk _⟩

private def subsetToOpenPair (K : Set SphereChart.E4)
    (B : Set Ambient.{u}) (V : Set SphereChart.E4)
    (hBV : ∀ x ∈ B, x.down.val ∈ V) :
    actualSubsetSourcePair Ambient.{u} B (complement K) ⟶
      actualSingularPair (ULift.{u} ↥V) (fun y : ULift.{u} ↥V => y.down.val ∉ K) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom (subsetToOpenPuncture K B V hBV)))
    (TopCat.toSSet.map (TopCat.ofHom (subsetToOpenAmbient B V hBV))) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp,← Functor.map_comp]
      congr 1)

private theorem subset_open_triangle (K : Set SphereChart.E4)
    (B C : Set Ambient.{u}) (V : Set SphereChart.E4)
    (hBC : B ⊆ C) (hCV : ∀ x ∈ C, x.down.val ∈ V) :
    Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} B C (complement K) hBC ≫
        subsetToOpenPair K C V hCV =
      subsetToOpenPair K B V (fun x hx => hCV x (hBC hx)) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem subset_overlap_triangle (K : Set SphereChart.E4)
    (B : Set Ambient.{u})
    (Ep Eq E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hBP : ∀ x ∈ B, x.down.val ∈ Ep.source)
    (hBQ : ∀ x ∈ B, x.down.val ∈ Eq.source)
    (hVE : Ep.source ∩ Eq.source ⊆ E.source) :
    subsetToOpenPair K B (Ep.source ∩ Eq.source)
        (fun x hx => ⟨hBP x hx,hBQ x hx⟩) ≫
        overlapToLocalPair.{u} Ep Eq E K hVE =
      subsetToOpenPair K B E.source
        (fun x hx => hVE ⟨hBP x hx,hBQ x hx⟩) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private def chartValue (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (B : Set Ambient.{u}) (hBE : ∀ x ∈ B, x.down.val ∈ E.source) : Functional K B :=
  (localRelativeMeridianFunctional.{u} c E K hZero).comp
    (SSetPair.homologyMap (subsetToOpenPair K B E.source hBE) integerCoefficient.{u} 2).hom

private theorem chartValue_restrict (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (B C : Set Ambient.{u}) (hBC : B ⊆ C)
    (hCE : ∀ x ∈ C, x.down.val ∈ E.source) :
    (chartValue c K E hZero C hCE).comp
        (SSetPair.homologyMap
          (Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} B C (complement K) hBC)
          integerCoefficient.{u} 2).hom =
      chartValue c K E hZero B (fun x hx => hCE x (hBC hx)) := by
  apply LinearMap.ext
  intro z
  have ht := congrArg (fun f => (SSetPair.homologyMap f integerCoefficient.{u} 2).hom z)
    (subset_open_triangle K B C E.source hBC hCE)
  simpa only [SSetPair.homologyMap_comp,ModuleCat.hom_comp,LinearMap.comp_apply,
    chartValue] using congrArg (localRelativeMeridianFunctional c E K hZero) ht

private theorem chartValue_agree (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
    (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
    (hAgree : overlapRelativeFunctional.{u} c Ep Eq Eq K hZeroQ (fun _ hx => hx.2) =
      overlapRelativeFunctional.{u} c Ep Eq Ep K hZeroP (fun _ hx => hx.1))
    (B : Set Ambient.{u})
    (hBP : ∀ x ∈ B, x.down.val ∈ Ep.source)
    (hBQ : ∀ x ∈ B, x.down.val ∈ Eq.source) :
    chartValue c K Ep hZeroP B hBP = chartValue c K Eq hZeroQ B hBQ := by
  let f := subsetToOpenPair K B (Ep.source ∩ Eq.source)
    (fun x hx => ⟨hBP x hx,hBQ x hx⟩)
  have hp := congrArg (fun g => SSetPair.homologyMap g integerCoefficient.{u} 2)
    (subset_overlap_triangle K B Ep Eq Ep hBP hBQ (fun _ hx => hx.1))
  have hq := congrArg (fun g => SSetPair.homologyMap g integerCoefficient.{u} 2)
    (subset_overlap_triangle K B Ep Eq Eq hBP hBQ (fun _ hx => hx.2))
  simp only [SSetPair.homologyMap_comp] at hp hq
  apply LinearMap.ext
  intro z
  have hz := congrArg (fun g => g ((SSetPair.homologyMap f integerCoefficient.{u} 2).hom z)) hAgree
  have hpz := congrArg (fun g => g.hom z) hp
  have hqz := congrArg (fun g => g.hom z) hq
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at hpz hqz
  change localRelativeMeridianFunctional c Ep K hZeroP _ =
    localRelativeMeridianFunctional c Eq K hZeroQ _
  exact (congrArg (localRelativeMeridianFunctional c Ep K hZeroP) hpz).symm.trans
    (hz.symm.trans (congrArg (localRelativeMeridianFunctional c Eq K hZeroQ) hqz))

private theorem actualRelativeHomology_isZero_of_forall_mem
    (Y : Type u) [TopologicalSpace Y] (U : Set Y) (hU : ∀ y, y ∈ U) (n : ℕ) :
    IsZero ((actualSingularPair Y U).homology integerCoefficient.{u} n) := by
  let e : ↥U ≃ₜ Y :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y,hU y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  letI : IsIso (actualSubsetInclusion Y U) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of ↥U) (Y := TopCat.of Y) e).hom
    infer_instance
  haveI : IsIso (actualSingularPair Y U).hom := by
    change IsIso (TopCat.toSSet.map (actualSubsetInclusion Y U))
    infer_instance
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map_isZero
    ((actualSingularPair Y U).isZero_chainComplex integerCoefficient.{u})

private theorem away_intersection_isZero (K : Set SphereChart.E4)
    (B C : Set Ambient.{u}) (hBA : B ⊆ complement K) :
    IsZero (RH K (B ∩ C)) := by
  change IsZero ((actualSingularPair ↥(B ∩ C)
    (actualIntersectionInU Ambient.{u} (B ∩ C) (complement K))).homology integerCoefficient.{u} 2)
  exact actualRelativeHomology_isZero_of_forall_mem ↥(B ∩ C)
    (actualIntersectionInU Ambient.{u} (B ∩ C) (complement K)) (fun y => hBA y.property.1) 2

private def Good {I : Type u} (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (E : I → OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ i, ∀ y ∈ (E i).source, y ∈ K ↔ (E i y).2 = 0)
    (B : Set Ambient.{u}) (f : Functional K B) : Prop :=
  (B ⊆ complement K ∧ f = 0) ∨
    ∃ (i : I) (hBE : ∀ x ∈ B, x.down.val ∈ (E i).source),
      f = chartValue c K (E i) (hZero i) B hBE

private theorem good_compatible {I : Type u} (c : Plane ≃L[ℝ] ℂ)
    (K : Set SphereChart.E4)
    (E : I → OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ i, ∀ y ∈ (E i).source, y ∈ K ↔ (E i y).2 = 0)
    (hAgree : ∀ i j,
      overlapRelativeFunctional.{u} c (E i) (E j) (E j) K (hZero j) (fun _ hx => hx.2) =
        overlapRelativeFunctional.{u} c (E i) (E j) (E i) K (hZero i) (fun _ hx => hx.1))
    (B C : Set Ambient.{u}) (f : Functional K B) (g : Functional K C)
    (hf : Good c K E hZero B f) (hg : Good c K E hZero C g) :
    f.comp (SSetPair.homologyMap
        (Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} (B ∩ C) B (complement K) Set.inter_subset_left)
        integerCoefficient.{u} 2).hom =
      g.comp (SSetPair.homologyMap
        (Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} (B ∩ C) C (complement K) Set.inter_subset_right)
        integerCoefficient.{u} 2).hom := by
  rcases hf with ⟨hBA,rfl⟩ | ⟨i,hBE,rfl⟩
  · letI : Subsingleton (RH K (B ∩ C)) :=
      ModuleCat.subsingleton_of_isZero (away_intersection_isZero K B C hBA)
    apply LinearMap.ext
    intro z
    have hz : z = 0 := Subsingleton.elim _ _
    simp only [LinearMap.comp_apply,hz,map_zero]
  · rcases hg with ⟨hCA,rfl⟩ | ⟨j,hCE,rfl⟩
    · have h0 : IsZero (RH K (B ∩ C)) := by
        change IsZero ((actualSingularPair ↥(B ∩ C)
          (actualIntersectionInU Ambient.{u} (B ∩ C) (complement K))).homology integerCoefficient.{u} 2)
        exact actualRelativeHomology_isZero_of_forall_mem ↥(B ∩ C)
          (actualIntersectionInU Ambient.{u} (B ∩ C) (complement K)) (fun y => hCA y.property.2) 2
      letI : Subsingleton (RH K (B ∩ C)) := ModuleCat.subsingleton_of_isZero h0
      apply LinearMap.ext
      intro z
      have hz : z = 0 := Subsingleton.elim _ _
      simp only [LinearMap.comp_apply,hz,map_zero]
    · rw [chartValue_restrict,chartValue_restrict]
      exact chartValue_agree c K (E i) (E j) (hZero i) (hZero j) (hAgree i j)
        (B ∩ C) (fun x hx => hBE x hx.1) (fun x hx => hCE x hx.2)

private theorem subset_self_map (K : Set SphereChart.E4) (B : Set Ambient.{u}) :
    Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} B B (complement K) (fun _ hx => hx) =
      𝟙 (actualSubsetSourcePair Ambient.{u} B (complement K)) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map (𝟙 _) = 𝟙 _
  exact CategoryTheory.Functor.map_id _ _

private theorem good_unique {I : Type u} (c : Plane ≃L[ℝ] ℂ)
    (K : Set SphereChart.E4)
    (E : I → OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ i, ∀ y ∈ (E i).source, y ∈ K ↔ (E i y).2 = 0)
    (hAgree : ∀ i j,
      overlapRelativeFunctional.{u} c (E i) (E j) (E j) K (hZero j) (fun _ hx => hx.2) =
        overlapRelativeFunctional.{u} c (E i) (E j) (E i) K (hZero i) (fun _ hx => hx.1))
    (B : Set Ambient.{u}) (f g : Functional K B)
    (hf : Good c K E hZero B f) (hg : Good c K E hZero B g) : f = g := by
  rcases hf with ⟨hBA,rfl⟩ | ⟨i,hBE,rfl⟩
  · letI : Subsingleton (RH K B) := ModuleCat.subsingleton_of_isZero
      (actualRelativeHomology_isZero_of_forall_mem ↥B
        (actualIntersectionInU Ambient.{u} B (complement K)) (fun y => hBA y.property) 2)
    apply LinearMap.ext
    intro z
    have hz : z = 0 := Subsingleton.elim _ _
    simp only [hz,map_zero]
  · rcases hg with ⟨hBA,rfl⟩ | ⟨j,hCE,rfl⟩
    · letI : Subsingleton (RH K B) := ModuleCat.subsingleton_of_isZero
        (actualRelativeHomology_isZero_of_forall_mem ↥B
          (actualIntersectionInU Ambient.{u} B (complement K)) (fun y => hBA y.property) 2)
      apply LinearMap.ext
      intro z
      have hz : z = 0 := Subsingleton.elim _ _
      simp only [hz,map_zero]
    · exact chartValue_agree c K (E i) (E j) (hZero i) (hZero j) (hAgree i j) B hBE hCE

/-- The family is selected from genuine lower local formulas. Its membership
never contains the existence/value of a global functional. -/
private theorem global_relative_of_chart_family {I : Type u}
    (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4) (hK : IsClosed K)
    (E : I → OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (hZero : ∀ i, ∀ y ∈ (E i).source, y ∈ K ↔ (E i y).2 = 0)
    (hCover : ∀ x ∈ K, ∃ i, x ∈ (E i).source)
    (hAgree : ∀ i j,
      overlapRelativeFunctional.{u} c (E i) (E j) (E j) K (hZero j) (fun _ hx => hx.2) =
        overlapRelativeFunctional.{u} c (E i) (E j) (E i) K (hZero i) (fun _ hx => hx.1))
    (hBasis : PuncturedContractibleBasis (complement.{u} K)) :
    ∃ ell : GH K →ₗ[ℤ] ℤ,
      ∀ (i : I) (B : Set Ambient.{u}) (hB : IsOpen B)
        (hBE : ∀ x ∈ B, x.down.val ∈ (E i).source),
        ell.comp (SSetPair.homologyMap
            (actualSubsetPairMap Ambient.{u} B (complement K)) integerCoefficient.{u} 2).hom =
          chartValue c K (E i) (hZero i) B hBE := by
  classical
  have hA : IsOpen (complement.{u} K) := hK.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_uliftDown)
  let F : Set (Set Ambient.{u}) := fun B => IsOpen B ∧ ∃ f : Functional K B, Good c K E hZero B f
  have hF : F.Nonempty := ⟨complement K,hA,0,Or.inl ⟨fun _ hx => hx,rfl⟩⟩
  have hopen : ∀ B ∈ F, IsOpen B := fun B hB => hB.1
  have hcover : ⋃₀ F = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      by_cases hx : x ∈ complement K
      · exact Set.mem_sUnion.mpr ⟨complement K,⟨hA,0,Or.inl ⟨fun _ hx => hx,rfl⟩⟩,hx⟩
      · have hxK : x.down.val ∈ K := not_not.mp hx
        obtain ⟨i,hxi⟩ := hCover x.down.val hxK
        let B := liftedOpen.{u} (E i).source
        have hB : IsOpen B := (E i).open_source.preimage
          (continuous_subtype_val.comp continuous_uliftDown)
        let hBE : ∀ x ∈ B, x.down.val ∈ (E i).source := fun _ hx => hx
        exact Set.mem_sUnion.mpr
          ⟨B,⟨hB,chartValue c K (E i) (hZero i) B hBE,Or.inr ⟨i,hBE,rfl⟩⟩,hxi⟩
  let lambda : ∀ B : F, Functional K B.val := fun B => Classical.choose B.property.2
  have hGood : ∀ B : F, Good c K E hZero B.val (lambda B) :=
    fun B => Classical.choose_spec B.property.2
  have hc : ∀ B C : F,
      (lambda B).comp (SSetPair.homologyMap
          (Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} (B.val ∩ C.val) B.val (complement K)
            Set.inter_subset_left) integerCoefficient.{u} 2).hom =
        (lambda C).comp (SSetPair.homologyMap
          (Task0304ActualRelativeMayerVietoris.actualRelativeSubsetMap Ambient.{u} (B.val ∩ C.val) C.val (complement K)
            Set.inter_subset_right) integerCoefficient.{u} 2).hom := by
    intro B C
    exact good_compatible c K E hZero hAgree B.val C.val (lambda B) (lambda C) (hGood B) (hGood C)
  obtain ⟨ell,hell,hUnique⟩ := actual_open_cover_relative_h2_functional_gluing_of_basis
    Ambient.{u} (complement K) hA hBasis F hF hopen hcover lambda hc
  refine ⟨ell,?_⟩
  intro i B hB hBE
  let f := chartValue c K (E i) (hZero i) B hBE
  have hf : Good c K E hZero B f := Or.inr ⟨i,hBE,rfl⟩
  have hBF : B ∈ F := ⟨hB,f,hf⟩
  exact (hell ⟨B,hBF⟩).trans
    (good_unique c K E hZero hAgree B (lambda ⟨B,hBF⟩) f (hGood ⟨B,hBF⟩) hf)

-- Minimal private copies: canonical M259 helpers are intentionally PRIVATE.
private def localPunctureHomeomorph
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) :
    Subtype (fun y : ULift.{u} ↥E.source => y.down.val ∉ K) ≃ₜ
      ULift.{u} (localCarrier E K) where
  toFun y := ULift.up ⟨y.val.down.val,y.val.down.property,y.property⟩
  invFun y := ⟨ULift.up ⟨y.down.val,y.down.property.1⟩,y.down.property.2⟩
  left_inv y := by cases y with | mk y hy => cases y; rfl
  right_inv y := by cases y with | up y => cases y; rfl
  continuous_toFun := continuous_uliftUp.comp
    ((continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _

private def patchAmbientToLocal (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    C(ULift.{u} (Patch c Ep a D), ULift.{u} ↥Eq.source) :=
  ⟨fun y => ULift.up ⟨y.down.val,hDq y.down.property⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

private def patchPunctureToLocal (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    C(↥(liftedPatchPunctureSet.{u} c Ep K a D),
      Subtype (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)) :=
  ⟨fun y => ⟨patchAmbientToLocal.{u} c Ep Eq a D hDq y.val,y.property⟩,
    ((patchAmbientToLocal.{u} c Ep Eq a D hDq).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

private def relativeChainRowMap {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    P.chainComplexShortComplex integerCoefficient.{u} ⟶
      Q.chainComplexShortComplex integerCoefficient.{u} where
  τ₁ := SSet.chainComplexMap f.left integerCoefficient.{u}
  τ₂ := SSet.chainComplexMap f.right integerCoefficient.{u}
  τ₃ := SSetPair.chainComplexMap f integerCoefficient.{u}
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    simpa only [← Functor.map_comp, Functor.id_map] using congrArg F.map f.w
  comm₂₃ := by
    exact ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app
      integerCoefficient.{u}).naturality f

private theorem actual_boundary_naturality {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    P.homologyδ integerCoefficient.{u} 2 1 ≫
        SSet.homologyMap f.left integerCoefficient.{u} 1 =
      SSetPair.homologyMap f integerCoefficient.{u} 2 ≫
        Q.homologyδ integerCoefficient.{u} 2 1 := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (relativeChainRowMap f) (P.shortExact_chainComplexShortComplex integerCoefficient.{u})
      (Q.shortExact_chainComplexShortComplex integerCoefficient.{u}) 2 1 (by simp)

/-- The square only changes subtype parentheses, preserving each physical point. -/
private theorem puncture_h1_triangle (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    SSet.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq).left
        integerCoefficient.{u} 1 ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom
          (localPunctureHomeomorph.{u} Eq K).toContinuousMap) =
      (H1ZFunctor.{u}).map (TopCat.ofHom
        (liftedPatchPunctureHomeomorph.{u} c Ep K a D).toContinuousMap) ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom
          (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq)) := by
  change (H1ZFunctor.{u}).map (TopCat.ofHom
      (patchPunctureToLocal.{u} c Ep Eq K a D hDq)) ≫
      (H1ZFunctor.{u}).map (TopCat.ofHom
        (localPunctureHomeomorph.{u} Eq K).toContinuousMap) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- Naturality gives the actual outgoing functional after the SAME patch delta. -/
private theorem local_relative_pullback (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
    (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
        (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
          integerCoefficient.{u} 2).hom =
      ((localMeridianFunctional c Eq K hZeroQ).comp
        ((H1ZFunctor.{u}).map (TopCat.ofHom
          (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq))).hom).comp
        (patchRelativeBoundaryLinearEquiv.{u} c Ep K a D).toLinearMap := by
  let f := relativePatchToLocalPair.{u} c Ep Eq K a D hDq
  have hn := actual_boundary_naturality f
  have ht := puncture_h1_triangle.{u} c Ep Eq K a D hDq
  apply LinearMap.ext
  intro z
  have hnz := congrArg (fun g => g.hom z) hn
  have htz := congrArg (fun g => g.hom
    ((actualRelativeBoundaryZ (ULift.{u} (Patch c Ep a D))
      (liftedPatchPunctureSet.{u} c Ep K a D)).hom z)) ht
  change localMeridianFunctional c Eq K hZeroQ
      (((H1ZFunctor.{u}).map (TopCat.ofHom
        (localPunctureHomeomorph.{u} Eq K).toContinuousMap)).hom
        ((actualRelativeBoundaryZ (ULift.{u} ↥Eq.source)
          (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)).hom
          ((SSetPair.homologyMap f integerCoefficient.{u} 2).hom z))) = _
  change ((SSet.homologyMap f.left integerCoefficient.{u} 1).hom
      ((actualRelativeBoundaryZ (ULift.{u} (Patch c Ep a D))
        (liftedPatchPunctureSet.{u} c Ep K a D)).hom z)) =
    (actualRelativeBoundaryZ (ULift.{u} ↥Eq.source)
      (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)).hom
      ((SSetPair.homologyMap f integerCoefficient.{u} 2).hom z) at hnz
  rw [← hnz]
  exact congrArg (localMeridianFunctional c Eq K hZeroQ) htz

/-- For incoming Ep the pullback is exactly the EXISTING patch equivalence's
forward map, rather than a newly chosen relative evaluation. -/
private theorem incoming_relative_pullback (c : Plane ≃L[ℝ] ℂ)
    (Ep : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
    (a : Plane) (D : ProductBallData c Ep a) :
    (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
        (SSetPair.homologyMap
          (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
          integerCoefficient.{u} 2).hom =
      (patchRelativeMeridianLinearEquiv.{u} c Ep K hZeroP a D).toLinearMap := by
  rw [local_relative_pullback,patchRelativeMeridianLinearEquiv_forward]
  rfl



/-- Literal physical inclusion of an original patch pair into the global pair. -/
def globalPatchPairMap (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    actualSingularPair (ULift.{u} (Patch c E a D))
        (liftedPatchPunctureSet.{u} c E K a D) ⟶
      actualSingularPair (ULift.{u} ↥(Set.univ : Set SphereChart.E4))
        (fun x : ULift.{u} ↥(Set.univ : Set SphereChart.E4) => x.down.val ∉ K) := by
  let f : C(ULift.{u} (Patch c E a D), Ambient.{u}) :=
    ⟨fun x => ULift.up ⟨x.down.val,Set.mem_univ _⟩,
      continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩
  let g : C(↥(liftedPatchPunctureSet.{u} c E K a D), ↥(complement K)) :=
    ⟨fun x => ⟨f x.val,x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact SSetPair.homMk (TopCat.toSSet.map (TopCat.ofHom g))
    (TopCat.toSSet.map (TopCat.ofHom f)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp,← Functor.map_comp]
      congr 1)

/-- Literal physical punctured-patch inclusion into the ORIGINAL complement. -/
def globalPuncturedPatchInclusion (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    C(ULift.{u} (PuncturedPatch c E K a D), ULift.{u} {x : SphereChart.E4 // x ∉ K}) :=
  ⟨fun x => ULift.up ⟨x.down.val,x.down.property.2⟩,
    continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

private def globalPunctureHomeomorph (K : Set SphereChart.E4) :
    ↥(complement.{u} K) ≃ₜ ULift.{u} {x : SphereChart.E4 // x ∉ K} where
  toFun x := ULift.up ⟨x.val.down.val,x.property⟩
  invFun x := ⟨ULift.up ⟨x.down.val,Set.mem_univ _⟩,x.down.property⟩
  left_inv x := by cases x with | mk x hx => cases x; rfl
  right_inv x := by cases x with | up x => cases x; rfl
  continuous_toFun := continuous_uliftUp.comp
    ((continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _

private instance ambient_contractible : ContractibleSpace Ambient.{u} :=
  ((Homeomorph.ulift (X := ↥(Set.univ : Set SphereChart.E4))).trans
    (Homeomorph.Set.univ SphereChart.E4)).contractibleSpace

/-- Genuine global delta equivalence: contractible ambient, then literal flattening. -/
def globalRelativeBoundaryEquiv (K : Set SphereChart.E4) :
    actualRelativeH2Z (ULift.{u} ↥(Set.univ : Set SphereChart.E4))
        (fun x : ULift.{u} ↥(Set.univ : Set SphereChart.E4) => x.down.val ∉ K) ≃ₗ[ℤ]
      H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) :=
  (LinearEquiv.ofBijective (actualRelativeBoundaryZ Ambient.{u} (complement K)).hom
    (actual_relative_boundary_bijective_of_contractible Ambient.{u} (complement K))).trans
    (((H1ZFunctor.{u}).mapIso (TopCat.isoOfHomeo
      (X := TopCat.of ↥(complement K))
      (Y := TopCat.of (ULift.{u} {x : SphereChart.E4 // x ∉ K}))
      (globalPunctureHomeomorph.{u} K))).toLinearEquiv)

private def patchToChartSubsetAmbient (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) :
    C(ULift.{u} (Patch c E a D), ↥(liftedOpen.{u} E.source)) :=
  ⟨fun x => ⟨ULift.up ⟨x.down.val,Set.mem_univ _⟩,x.down.property.1⟩,
    (continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _⟩

private def patchToChartSubsetPair (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    actualSingularPair (ULift.{u} (Patch c E a D)) (liftedPatchPunctureSet.{u} c E K a D) ⟶
      actualSubsetSourcePair Ambient.{u} (liftedOpen.{u} E.source) (complement K) := by
  let f := patchToChartSubsetAmbient.{u} c E a D
  let g : C(↥(liftedPatchPunctureSet.{u} c E K a D),
      ↥(actualIntersectionInU Ambient.{u} (liftedOpen E.source) (complement K))) :=
    ⟨fun x => ⟨f x.val,x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact SSetPair.homMk (TopCat.toSSet.map (TopCat.ofHom g))
    (TopCat.toSSet.map (TopCat.ofHom f)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp,← Functor.map_comp]
      congr 1)

private theorem patch_global_triangle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    patchToChartSubsetPair.{u} c E K a D ≫
        actualSubsetPairMap Ambient.{u} (liftedOpen.{u} E.source) (complement K) =
      globalPatchPairMap.{u} c E K a D := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem patch_chart_triangle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    patchToChartSubsetPair.{u} c E K a D ≫
        subsetToOpenPair K (liftedOpen.{u} E.source) E.source (fun _ hx => hx) =
      relativePatchToLocalPair.{u} c E E K a D (fun _ hy => hy.1) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem global_patch_restriction (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (ell : GH.{u} K →ₗ[ℤ] ℤ)
    (hRestr : ell.comp (SSetPair.homologyMap
        (actualSubsetPairMap Ambient.{u} (liftedOpen E.source) (complement K))
        integerCoefficient.{u} 2).hom =
      chartValue c K E hZero (liftedOpen E.source) (fun _ hx => hx))
    (a : Plane) (D : ProductBallData c E a) :
    ell.comp (SSetPair.homologyMap (globalPatchPairMap.{u} c E K a D)
      integerCoefficient.{u} 2).hom =
      (patchRelativeMeridianLinearEquiv.{u} c E K hZero a D).toLinearMap := by
  rw [← patch_global_triangle]
  rw [SSetPair.homologyMap_comp]
  change (ell.comp (SSetPair.homologyMap
    (actualSubsetPairMap Ambient.{u} (liftedOpen E.source) (complement K))
      integerCoefficient.{u} 2).hom).comp
        (SSetPair.homologyMap (patchToChartSubsetPair.{u} c E K a D)
          integerCoefficient.{u} 2).hom = _
  rw [hRestr]
  change (localRelativeMeridianFunctional c E K hZero).comp
    (((SSetPair.homologyMap (subsetToOpenPair K (liftedOpen E.source) E.source
      (fun _ hx => hx)) integerCoefficient.{u} 2).hom).comp
        (SSetPair.homologyMap (patchToChartSubsetPair.{u} c E K a D)
          integerCoefficient.{u} 2).hom) = _
  rw [← ModuleCat.hom_comp,← SSetPair.homologyMap_comp,patch_chart_triangle]
  exact incoming_relative_pullback c E K hZero a D

private theorem global_puncture_h1_triangle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    SSet.homologyMap (globalPatchPairMap.{u} c E K a D).left integerCoefficient.{u} 1 ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom (globalPunctureHomeomorph.{u} K).toContinuousMap) =
      (H1ZFunctor.{u}).map (TopCat.ofHom
        (liftedPatchPunctureHomeomorph.{u} c E K a D).toContinuousMap) ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom (globalPuncturedPatchInclusion.{u} c E K a D)) := by
  change (H1ZFunctor.{u}).map _ ≫ (H1ZFunctor.{u}).map _ = _
  rw [← Functor.map_comp,← Functor.map_comp]
  congr 1

private theorem global_boundary_patch_naturality (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a)
    (z : actualRelativeH2Z (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D)) :
    globalRelativeBoundaryEquiv.{u} K
        ((SSetPair.homologyMap (globalPatchPairMap.{u} c E K a D)
          integerCoefficient.{u} 2).hom z) =
      ((H1ZFunctor.{u}).map (TopCat.ofHom (globalPuncturedPatchInclusion.{u} c E K a D))).hom
        (patchRelativeBoundaryLinearEquiv.{u} c E K a D z) := by
  have hn := congrArg (fun g => g.hom z)
    (actual_boundary_naturality (globalPatchPairMap.{u} c E K a D))
  have ht := congrArg (fun g => g.hom
    ((actualRelativeBoundaryZ (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D)).hom z))
      (global_puncture_h1_triangle.{u} c E K a D)
  change (SSet.homologyMap (globalPatchPairMap.{u} c E K a D).left
      integerCoefficient.{u} 1).hom
      ((actualRelativeBoundaryZ (ULift.{u} (Patch c E a D))
        (liftedPatchPunctureSet.{u} c E K a D)).hom z) =
    (actualRelativeBoundaryZ Ambient.{u} (complement K)).hom
      ((SSetPair.homologyMap (globalPatchPairMap.{u} c E K a D)
        integerCoefficient.{u} 2).hom z) at hn
  change ((H1ZFunctor.{u}).map (TopCat.ofHom
      (globalPunctureHomeomorph.{u} K).toContinuousMap)).hom
    ((actualRelativeBoundaryZ Ambient.{u} (complement K)).hom
      ((SSetPair.homologyMap (globalPatchPairMap.{u} c E K a D)
        integerCoefficient.{u} 2).hom z)) = _
  rw [← hn]
  exact ht

/-- Every SAME original packet has an actual global relative functional and its
canonical-delta complement functional. All product-ball restrictions retain the
existing positive normalization. No global-functional provider is an input. -/
theorem ball_safe_packet_actual_global_meridian_functional :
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
                (∀ p q : P.Sigma,
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                    (hZero q) (fun _ hx => hx.2) =
                  overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                    (hZero p) (fun _ hx => hx.1)) ∧
                ∃ ell : ((actualSingularPair
                    (ULift.{u} ↥(Set.univ : Set SphereChart.E4))
                    (fun x : ULift.{u} ↥(Set.univ : Set SphereChart.E4) => x.down.val ∉ P.K)).homology
                    integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ,
                  ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                    mu.comp (globalRelativeBoundaryEquiv.{u} P.K).toLinearMap = ell ∧
                    ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                      ell.comp (SSetPair.homologyMap
                          (globalPatchPairMap.{u} c (A p).E P.K a D)
                          integerCoefficient.{u} 2).hom =
                        (patchRelativeMeridianLinearEquiv.{u} c (A p).E P.K (hZero p) a D).toLinearMap ∧
                      ell ((SSetPair.homologyMap
                          (globalPatchPairMap.{u} c (A p).E P.K a D)
                          integerCoefficient.{u} 2).hom
                        (relativePositiveBoundaryClass.{u} c (A p).E P.K (hZero p) a D)) = 1 ∧
                      mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                          (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                        (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 := by
  intro e c m hm h2 w P
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree⟩ :=
    ball_safe_packet_actual_whole_overlap_relative_agreements e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hK := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  have hActualCover : ∀ x ∈ P.K, ∃ p : P.Sigma, x ∈ (A p).E.source := by
    intro x hx
    let p : P.Sigma := ULift.up (⟨x,hx⟩ : ↥P.K)
    exact ⟨p,by simpa only [show P.iSigma p = x from rfl] using (A p).ambient_source⟩
  obtain ⟨ell,hRestr⟩ := global_relative_of_chart_family c P.K hK
    (fun p => (A p).E) hZero hActualCover hAgree
    (actualPuncturedContractibleBasisA.{u} c P.K hK hCharts Set.univ isOpen_univ)
  let mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ :=
    ell.comp (globalRelativeBoundaryEquiv.{u} P.K).symm.toLinearMap
  have hmu : mu.comp (globalRelativeBoundaryEquiv.{u} P.K).toLinearMap = ell := by
    ext z
    exact congrArg ell ((globalRelativeBoundaryEquiv.{u} P.K).symm_apply_apply z)
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,ell,mu,hmu,?_⟩
  intro p a D
  have hOpen : IsOpen (liftedOpen.{u} (A p).E.source) :=
    (A p).E.open_source.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hp := global_patch_restriction c (A p).E P.K (hZero p) ell
    (hRestr p (liftedOpen (A p).E.source) hOpen (fun _ hx => hx)) a D
  have hpos : ell ((SSetPair.homologyMap (globalPatchPairMap.{u} c (A p).E P.K a D)
      integerCoefficient.{u} 2).hom
      (relativePositiveBoundaryClass.{u} c (A p).E P.K (hZero p) a D)) = 1 := by
    have hz := congrArg (fun f => f (relativePositiveBoundaryClass.{u} c (A p).E P.K (hZero p) a D)) hp
    exact hz.trans (patchRelativeMeridian_positive c (A p).E P.K (hZero p) a D)
  refine ⟨hp,hpos,?_⟩
  let z := relativePositiveBoundaryClass.{u} c (A p).E P.K (hZero p) a D
  have hn := global_boundary_patch_naturality.{u} c (A p).E P.K a D z
  have hz : patchRelativeBoundaryLinearEquiv.{u} c (A p).E P.K a D z =
      loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D) :=
    (patchRelativeBoundaryLinearEquiv.{u} c (A p).E P.K a D).apply_symm_apply _
  rw [hz] at hn
  rw [← hn]
  change ell ((globalRelativeBoundaryEquiv.{u} P.K).symm
    ((globalRelativeBoundaryEquiv.{u} P.K) _)) = 1
  rw [LinearEquiv.symm_apply_apply]
  exact hpos

-- Complete bare-type guards for each public DATA declaration, without an
-- implicit surrounding chart, topology, homology-object or packet context.
theorem native_data_full_type_00 : ((@globalPatchPairMap.{u} :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a),
      actualSingularPair (ULift.{u} (Patch c E a D))
          (liftedPatchPunctureSet.{u} c E K a D) ⟶
        actualSingularPair (ULift.{u} ↥(Set.univ : Set SphereChart.E4))
          (fun x : ULift.{u} ↥(Set.univ : Set SphereChart.E4) => x.down.val ∉ K)) =
      @globalPatchPairMap.{u}) := rfl

theorem native_data_full_type_01 : ((@globalPuncturedPatchInclusion.{u} :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a),
      C(ULift.{u} (PuncturedPatch c E K a D), ULift.{u} {x : SphereChart.E4 // x ∉ K})) =
      @globalPuncturedPatchInclusion.{u}) := rfl

theorem native_data_full_type_02 : ((@globalRelativeBoundaryEquiv.{u} :
    ∀ K : Set SphereChart.E4,
      actualRelativeH2Z (ULift.{u} ↥(Set.univ : Set SphereChart.E4))
          (fun x : ULift.{u} ↥(Set.univ : Set SphereChart.E4) => x.down.val ∉ K) ≃ₗ[ℤ]
        H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K})) =
      @globalRelativeBoundaryEquiv.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
