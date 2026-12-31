import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.Topology.Category.TopCat.EpiMono

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open private actual_relative_cokernel_comparison actual_relative_cokernel_comparison_quotient
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

open private M669H3Internal.actual_small_full_h3_comparison
  M669MVInternal.m669_actual_two_subset_small_shortExact
  from KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
open private actualSubsetToSubset
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness

namespace M691QuotientRowSupport

universe v691 u691

variable {K : Type u691} [Category.{v691} K] [Abelian K]

/-- The absolute row with the stipulated signs. -/
private def absoluteRow
    {A B D S : K} (a : D ⟶ A) (b : D ⟶ B)
    (u : A ⟶ S) (v : B ⟶ S) (hcomm : a ≫ u = b ≫ v) :
    ShortComplex K :=
  ShortComplex.mk (biprod.lift a (-b)) (biprod.desc u v)
    (by simp [biprod.lift_desc, hcomm])

/-- This is the actual map from C ⊞ C to the two literal quotients. -/
private def quotientMiddleMap {A B C : K} (iA : A ⟶ C) (iB : B ⟶ C) :
    C ⊞ C ⟶ cokernel iA ⊞ cokernel iB :=
  biprod.map (cokernel.π iA) (cokernel.π iB)

private theorem quotientMiddle_condition
    {A B C : K} (iA : A ⟶ C) (iB : B ⟶ C) :
    biprod.map iA (-iB) ≫ quotientMiddleMap iA iB = 0 := by
  ext <;> simp [quotientMiddleMap, Category.assoc]

/-- A genuine universal property, not an exactness provider.
The minus sign in the B vertical map does not change its cokernel. -/
private def quotientMiddleIsCokernel
    {A B C : K} (iA : A ⟶ C) (iB : B ⟶ C) :
    IsColimit (CokernelCofork.ofπ (quotientMiddleMap iA iB)
      (quotientMiddle_condition iA iB)) := by
  letI : Epi (quotientMiddleMap iA iB) := by
    dsimp [quotientMiddleMap]
    infer_instance
  refine CokernelCofork.IsColimit.ofπ' _ _ ?_
  intro Z k hk
  have hA : iA ≫ (biprod.inl ≫ k) = 0 := by
    have h := congrArg (fun t => (biprod.inl : A ⟶ A ⊞ B) ≫ t) hk
    simpa [Category.assoc] using h
  have hB : iB ≫ (biprod.inr ≫ k) = 0 := by
    have h := congrArg (fun t => (biprod.inr : B ⟶ A ⊞ B) ≫ t) hk
    simpa [Category.assoc] using h
  refine ⟨biprod.desc
    (cokernel.desc iA (biprod.inl ≫ k) hA)
    (cokernel.desc iB (biprod.inr ≫ k) hB), ?_⟩
  apply biprod.hom_ext' _ _ <;>
    simp [quotientMiddleMap, Category.assoc]

/-- Literal quotient Mayer-Vietoris row from an absolute intersection/sum SES.

No relative-row exactness is a premise. The factor maps into the ambient
object are defined literally as u ≫ s, v ≫ s and a ≫ u ≫ s. The proof does
not require a separate mono assumption on A → C or B → C.

When the consumer has separately named inclusion morphisms, its actual
component-factor equations rewrite those morphisms to these definitions.
-/
private theorem relativeQuotientRow
    {A B D S C : K}
    (a : D ⟶ A) (b : D ⟶ B)
    (u : A ⟶ S) (v : B ⟶ S)
    (s : S ⟶ C) [Mono s]
    (hcomm : a ≫ u = b ≫ v)
    (hAbs : (absoluteRow a b u v hcomm).ShortExact) :
    let iA := u ≫ s
    let iB := v ≫ s
    let d := a ≫ iA
    ∃ (f : cokernel d ⟶ cokernel iA ⊞ cokernel iB)
      (g : cokernel iA ⊞ cokernel iB ⟶ cokernel s)
      (w : f ≫ g = 0),
      (cokernel.π d ≫ f =
        biprod.lift (cokernel.π iA) (cokernel.π iB)) ∧
      (cokernel.π iA ≫ biprod.inl ≫ g = cokernel.π s) ∧
      (cokernel.π iB ≫ biprod.inr ≫ g = -cokernel.π s) ∧
      (ShortComplex.mk f g w).ShortExact := by
  dsimp only
  let iA : A ⟶ C := u ≫ s
  let iB : B ⟶ C := v ≫ s
  let d : D ⟶ C := a ≫ iA
  have hdB : d = b ≫ iB := by
    dsimp [d, iA, iB]
    simpa only [Category.assoc] using congrArg (fun t => t ≫ s) hcomm

  have hDqA : d ≫ cokernel.π iA = 0 := by
    simp [d, Category.assoc]
  have hDqB : d ≫ cokernel.π iB = 0 := by
    rw [hdB]
    simp [Category.assoc]
  have hDf : d ≫ biprod.lift (cokernel.π iA) (cokernel.π iB) = 0 := by
    apply biprod.hom_ext _ _
    · simpa [Category.assoc] using hDqA
    · simpa [Category.assoc] using hDqB
  let f : cokernel d ⟶ cokernel iA ⊞ cokernel iB :=
    cokernel.desc d _ hDf
  have hf : cokernel.π d ≫ f =
      biprod.lift (cokernel.π iA) (cokernel.π iB) := by
    simp [f]

  have hAqS : iA ≫ cokernel.π s = 0 := by
    simp [iA, Category.assoc]
  have hBqS : iB ≫ cokernel.π s = 0 := by
    simp [iB, Category.assoc]
  let gA : cokernel iA ⟶ cokernel s :=
    cokernel.desc iA (cokernel.π s) hAqS
  let gB : cokernel iB ⟶ cokernel s :=
    cokernel.desc iB (cokernel.π s) hBqS
  let g : cokernel iA ⊞ cokernel iB ⟶ cokernel s :=
    biprod.desc gA (-gB)
  have hgA : cokernel.π iA ≫ biprod.inl ≫ g = cokernel.π s := by
    simp [g, gA, Category.assoc]
  have hgB : cokernel.π iB ≫ biprod.inr ≫ g = -cokernel.π s := by
    simp [g, gB, Category.assoc]
  have hfg : f ≫ g = 0 := by
    apply (cancel_epi (cokernel.π d)).1
    rw [← Category.assoc, hf]
    simp [g, gA, gB, biprod.lift_desc, Category.assoc]

  let top : ShortComplex K := absoluteRow a b u v hcomm
  let bottom : ShortComplex K :=
    ShortComplex.mk (biprod.lift (𝟙 C) (𝟙 C))
      (biprod.desc (𝟙 C) (-𝟙 C))
      (by simp [biprod.lift_desc])
  have hBottom : bottom.ShortExact := by
    let split : bottom.Splitting :=
      { r := biprod.fst
        s := -biprod.inr
        f_r := by simp [bottom]
        s_g := by simp [bottom]
        id := by
          ext <;> simp [bottom, Category.assoc,
            Preadditive.comp_add, Preadditive.add_comp] }
    exact split.shortExact

  let m : A ⊞ B ⟶ C ⊞ C := biprod.map iA (-iB)
  let v12 : top ⟶ bottom :=
    { τ₁ := d
      τ₂ := m
      τ₃ := s
      comm₁₂ := by
        apply biprod.hom_ext _ _
        · simp [top, absoluteRow, bottom, m, d, Category.assoc]
        · simp [top, absoluteRow, bottom, m, hdB, Category.assoc]
      comm₂₃ := by
        apply biprod.hom_ext' _ _
        · simp [top, absoluteRow, bottom, m, iA, Category.assoc]
        · simp [top, absoluteRow, bottom, m, iB, Category.assoc] }

  let relative : ShortComplex K := ShortComplex.mk f g hfg
  let p : C ⊞ C ⟶ cokernel iA ⊞ cokernel iB :=
    quotientMiddleMap iA iB
  let v23 : bottom ⟶ relative :=
    { τ₁ := cokernel.π d
      τ₂ := p
      τ₃ := cokernel.π s
      comm₁₂ := by
        change cokernel.π d ≫ f = bottom.f ≫ p
        rw [hf]
        ext <;> simp [bottom, p, quotientMiddleMap, Category.assoc]
      comm₂₃ := by
        apply biprod.hom_ext' _ _
        · simpa [bottom, p, quotientMiddleMap, Category.assoc] using hgA
        · simpa [bottom, p, quotientMiddleMap, Category.assoc] using hgB }
  have w13 : v12 ≫ v23 = 0 := by
    apply ShortComplex.hom_ext _ _
    · exact cokernel.condition d
    · exact quotientMiddle_condition iA iB
    · exact cokernel.condition s

  have h3 : IsColimit (CokernelCofork.ofπ v23 w13) := by
    apply ShortComplex.isColimitOfIsColimitπ
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (cokernelIsCokernel d)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (quotientMiddleIsCokernel iA iB)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (cokernelIsCokernel s)

  let sn : ShortComplex.SnakeInput K :=
    { L₀ := kernel v12
      L₁ := top
      L₂ := bottom
      L₃ := relative
      v₀₁ := kernel.ι v12
      v₁₂ := v12
      v₂₃ := v23
      w₀₂ := kernel.condition v12
      w₁₃ := w13
      h₀ := kernelIsKernel v12
      h₃ := h3
      L₁_exact := hAbs.exact
      epi_L₁_g := hAbs.epi_g
      L₂_exact := hBottom.exact
      mono_L₂_f := hBottom.mono_f }
  letI : Mono sn.v₁₂.τ₃ := by
    change Mono s
    infer_instance
  have hz : IsZero sn.L₀.X₃ :=
    KernelFork.IsLimit.isZero_of_mono sn.h₀τ₃
  have hδ : sn.δ = 0 := hz.eq_of_src _ _
  have hMono : Mono f := by
    have h := sn.L₂'_exact.mono_g hδ
    change Mono f at h
    exact h
  letI : Epi sn.L₂.g := hBottom.epi_g
  have hEpi : Epi g := by
    change Epi sn.L₃.g
    infer_instance
  have hRelative : relative.ShortExact :=
    { exact := sn.L₃_exact
      mono_f := hMono
      epi_g := hEpi }
  exact ⟨f, g, hfg, hf, hgA, hgB, hRelative⟩

end M691QuotientRowSupport

namespace M691SumComplementSupport

private def nestedSubsetHomeo
    (X : Type u) [TopologicalSpace X] (U O : Set X) (hU : U ⊆ O) :
    ↥U ≃ₜ ↥{o : ↥O | o.val ∈ U} where
  toFun x := ⟨⟨x.val, hU x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk
      (fun x : ↥U => hU x.property)).subtype_mk
        (fun x : ↥U => x.property)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x : ↥{o : ↥O | o.val ∈ U} => x.property)

private theorem actual_union_small_image_factor_h2_h3
    (X : Type u) [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let O : Set X := A ∪ B
    let iA : TopCat.of ↥A ⟶ TopCat.of X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let iB : TopCat.of ↥B ⟶ TopCat.of X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let iO : TopCat.of ↥O ⟶ TopCat.of X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let fX : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ⟶
        C.obj (TopCat.of X) := biprod.desc (C.map iA) (C.map iB)
    ∃ iSO : image fX ⟶ C.obj (TopCat.of ↥O),
      iSO ≫ C.map iO = image.ι fX ∧
      IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
        (ComplexShape.down ℕ) 2).map iSO) ∧
      IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
        (ComplexShape.down ℕ) 3).map iSO) := by
  classical
  dsimp only
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let O : Set X := A ∪ B
  let AO : Set ↥O := {o | o.val ∈ A}
  let BO : Set ↥O := {o | o.val ∈ B}
  let iA : TopCat.of ↥A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iB : TopCat.of ↥B ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iO : TopCat.of ↥O ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iAO : TopCat.of ↥AO ⟶ TopCat.of ↥O :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iBO : TopCat.of ↥BO ⟶ TopCat.of ↥O :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let c := C.map iO
  let fX : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ⟶
      C.obj (TopCat.of X) := biprod.desc (C.map iA) (C.map iB)
  let g : C.obj (TopCat.of ↥AO) ⊞ C.obj (TopCat.of ↥BO) ⟶
      C.obj (TopCat.of ↥O) := biprod.desc (C.map iAO) (C.map iBO)
  change ∃ iSO : image fX ⟶ C.obj (TopCat.of ↥O),
    iSO ≫ c = image.ι fX ∧
    IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 2).map iSO) ∧
    IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 3).map iSO)

  let eA : ↥A ≃ₜ ↥AO :=
    nestedSubsetHomeo X A O (by
      intro x hx
      exact Or.inl hx)
  let eB : ↥B ≃ₜ ↥BO :=
    nestedSubsetHomeo X B O (by
      intro x hx
      exact Or.inr hx)
  let aI : TopCat.of ↥A ≅ TopCat.of ↥AO := TopCat.isoOfHomeo eA
  let bI : TopCat.of ↥B ≅ TopCat.of ↥BO := TopCat.isoOfHomeo eB
  let dI : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ≅
      C.obj (TopCat.of ↥AO) ⊞ C.obj (TopCat.of ↥BO) :=
    biprod.mapIso (C.mapIso aI) (C.mapIso bI)
  have acomm : aI.hom ≫ iAO ≫ iO = iA := by
    ext x
    rfl
  have bcomm : bI.hom ≫ iBO ≫ iO = iB := by
    ext x
    rfl
  have hcomm : dI.hom ≫ g ≫ c = fX := by
    apply biprod.hom_ext'
    · change
        biprod.inl ≫
          (biprod.map (C.map aI.hom) (C.map bI.hom) ≫
            biprod.desc (C.map iAO) (C.map iBO) ≫ C.map iO) =
          biprod.inl ≫ biprod.desc (C.map iA) (C.map iB)
      simp only [Category.assoc, biprod.inl_map_assoc,
        biprod.inl_desc_assoc, biprod.inl_desc]
      change C.map aI.hom ≫ C.map iAO ≫ C.map iO = C.map iA
      rw [← C.map_comp, ← C.map_comp, acomm]
    · change
        biprod.inr ≫
          (biprod.map (C.map aI.hom) (C.map bI.hom) ≫
            biprod.desc (C.map iAO) (C.map iBO) ≫ C.map iO) =
          biprod.inr ≫ biprod.desc (C.map iA) (C.map iB)
      simp only [Category.assoc, biprod.inr_map_assoc,
        biprod.inr_desc_assoc, biprod.inr_desc]
      change C.map bI.hom ≫ C.map iBO ≫ C.map iO = C.map iB
      rw [← C.map_comp, ← C.map_comp, bcomm]

  letI : Mono iO := by
    apply (TopCat.mono_iff_injective iO).2
    intro x y h
    exact Subtype.ext h
  letI : Mono c := by
    dsimp only [c]
    infer_instance
  let e : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ⟶ image g :=
    dI.hom ≫ factorThruImage g
  let m : image g ⟶ C.obj (TopCat.of X) := image.ι g ≫ c
  letI : StrongEpi e := by
    dsimp only [e]
    infer_instance
  letI : Mono m := by
    dsimp only [m]
    infer_instance
  have hfac : e ≫ m = fX := by
    calc
      e ≫ m = dI.hom ≫ ((factorThruImage g ≫ image.ι g) ≫ c) := by
        simp only [e, m, Category.assoc]
      _ = dI.hom ≫ g ≫ c := by rw [image.fac]
      _ = fX := hcomm
  let φ : image g ≅ image fX := image.isoStrongEpiMono e m hfac

  have hAO : IsOpen AO := hA.preimage continuous_subtype_val
  have hBO : IsOpen BO := hB.preimage continuous_subtype_val
  have hcover : AO ∪ BO = Set.univ := by
    ext o
    change (o.val ∈ A ∨ o.val ∈ B) ↔ True
    exact ⟨fun _ => trivial, fun _ => o.property⟩
  letI : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 2).map (image.ι g)) := by
    exact KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison.actual_small_full_h2_comparison
      (↥O) AO BO hAO hBO hcover
  letI : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 3).map (image.ι g)) := by
    exact M669H3Internal.actual_small_full_h3_comparison
      (↥O) AO BO hAO hBO hcover

  refine ⟨φ.inv ≫ image.ι g, ?_, ?_, ?_⟩
  · simpa only [φ, m, Category.assoc] using
      (image.isoStrongEpiMono_inv_comp_mono e m hfac)
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp]
    infer_instance

end M691SumComplementSupport

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH3Gluing

/-- Changing the denominator at fixed ambient complex.  The H3 surjection
and H2 isomorphism are distinct genuine hypotheses of this private algebra. -/
private theorem denominator_h3_cokernel_comparison
    (A B X : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (a : A ⟶ X) (b : B ⟶ X) (i : A ⟶ B)
    (w : i ≫ b = a) [Mono a] [Mono b]
    (h3 : Epi (HomologicalComplex.homologyMap i 3))
    (h2 : IsIso (HomologicalComplex.homologyMap i 2)) :
    ∃ q : cokernel a ⟶ cokernel b,
      cokernel.π a ≫ q = cokernel.π b ∧
        IsIso (HomologicalComplex.homologyMap q 3) := by
  have hkill : a ≫ cokernel.π b = 0 := by
    rw [← w, Category.assoc, cokernel.condition, CategoryTheory.Limits.comp_zero]
  let q : cokernel a ⟶ cokernel b :=
    cokernel.desc a (cokernel.π b) hkill
  have hπq : cokernel.π a ≫ q = cokernel.π b := by
    simpa only [q] using (cokernel.π_desc a (cokernel.π b) hkill)
  let S1 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  let S2 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk b (cokernel.π b) (cokernel.condition b)
  have hS1 : S1.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S1 (cokernelIsCokernel a)
      mono_f := by change Mono a; infer_instance
      epi_g := by change Epi (cokernel.π a); infer_instance }
  have hS2 : S2.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S2 (cokernelIsCokernel b)
      mono_f := by change Mono b; infer_instance
      epi_g := by change Epi (cokernel.π b); infer_instance }
  let φ : S1 ⟶ S2 :=
    { τ₁ := i
      τ₂ := 𝟙 X
      τ₃ := q
      comm₁₂ := by
        change i ≫ b = a ≫ 𝟙 X
        simpa only [Category.comp_id] using w
      comm₂₃ := by
        change (𝟙 X) ≫ cokernel.π b = cokernel.π a ≫ q
        simpa only [Category.id_comp] using hπq.symm }
  have hqIso : IsIso (HomologicalComplex.homologyMap q 3) := by
    change IsIso (HomologicalComplex.homologyMap φ.τ₃ 3)
    apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
      φ hS1 hS2 (3 : ℕ)
    · simpa only [φ] using h3
    · change IsIso (HomologicalComplex.homologyMap (𝟙 X) 3)
      infer_instance
    · intro j hij
      have hj : j = 2 := by
        change Nat.succ j = Nat.succ 2 at hij
        exact Nat.succ.inj hij
      subst j
      simpa only [φ] using h2
    · intro j _hij
      change Mono (HomologicalComplex.homologyMap (𝟙 X) j)
      infer_instance
  exact ⟨q, hπq, hqIso⟩

/-- The terminal LES step, once the actual relative quotient row has been built. -/
private theorem h3_lift_from_actual_shortExact
    (S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ))
    (hSE : S.ShortExact)
    (z : S.X₂.homology (C := ModuleCat.{u} ℚ) 3)
    (hz : (HomologicalComplex.homologyMap S.g 3).hom z = 0) :
    ∃ t : S.X₁.homology (C := ModuleCat.{u} ℚ) 3,
      (HomologicalComplex.homologyMap S.f 3).hom t = z := by
  let T : ShortComplex (ModuleCat.{u} ℚ) :=
    ShortComplex.mk (HomologicalComplex.homologyMap S.f 3)
      (HomologicalComplex.homologyMap S.g 3)
      (by rw [← HomologicalComplex.homologyMap_comp,
        S.zero, HomologicalComplex.homologyMap_zero])
  have hT : T.Exact := hSE.homology_exact₂ (3 : ℕ)
  exact (ShortComplex.moduleCat_exact_iff T).mp hT z hz

private theorem homology_comp_apply
    {A B D : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : A ⟶ B) (g : B ⟶ D)
    (z : A.homology (C := ModuleCat.{u} ℚ) 3) :
    (HomologicalComplex.homologyMap (f ≫ g) 3).hom z =
      (HomologicalComplex.homologyMap g 3).hom
        ((HomologicalComplex.homologyMap f 3).hom z) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

/-- Raw biproduct classes are assembled using the actual induced inclusion maps,
without treating homology of a biproduct as a definitional product. -/
private theorem h3_biprod_lift_from_actual_shortExact
    (D A B Q : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (f : D ⟶ A ⊞ B) (g : A ⊞ B ⟶ Q)
    (hzero : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hzero).ShortExact)
    (zA : A.homology (C := ModuleCat.{u} ℚ) 3)
    (zB : B.homology (C := ModuleCat.{u} ℚ) 3)
    (hAgree :
      (HomologicalComplex.homologyMap ((biprod.inl : A ⟶ A ⊞ B) ≫ g) 3).hom zA +
        (HomologicalComplex.homologyMap ((biprod.inr : B ⟶ A ⊞ B) ≫ g) 3).hom zB = 0) :
    ∃ z : D.homology (C := ModuleCat.{u} ℚ) 3,
      (HomologicalComplex.homologyMap (f ≫ (biprod.fst : A ⊞ B ⟶ A)) 3).hom z = zA ∧
      (HomologicalComplex.homologyMap (f ≫ (biprod.snd : A ⊞ B ⟶ B)) 3).hom z = zB := by
  let w : (A ⊞ B).homology (C := ModuleCat.{u} ℚ) 3 :=
    (HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) 3).hom zA +
      (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) 3).hom zB
  have hw : (HomologicalComplex.homologyMap g 3).hom w = 0 := by
    dsimp only [w]
    rw [map_add,
      ← homology_comp_apply (biprod.inl : A ⟶ A ⊞ B) g zA,
      ← homology_comp_apply (biprod.inr : B ⟶ A ⊞ B) g zB]
    exact hAgree
  obtain ⟨z,hz⟩ := h3_lift_from_actual_shortExact
    (ShortComplex.mk f g hzero) hSE w hw
  have hfst :
      (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) 3).hom w = zA := by
    dsimp only [w]
    rw [map_add,
      ← homology_comp_apply (biprod.inl : A ⟶ A ⊞ B) biprod.fst zA,
      ← homology_comp_apply (biprod.inr : B ⟶ A ⊞ B) biprod.fst zB]
    simp only [biprod.inl_fst, biprod.inr_fst,
      HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero,
      ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply,
      LinearMap.zero_apply, add_zero]
  have hsnd :
      (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) 3).hom w = zB := by
    dsimp only [w]
    rw [map_add,
      ← homology_comp_apply (biprod.inl : A ⟶ A ⊞ B) biprod.snd zA,
      ← homology_comp_apply (biprod.inr : B ⟶ A ⊞ B) biprod.snd zB]
    simp only [biprod.inl_snd, biprod.inr_snd,
      HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero,
      ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply,
      LinearMap.zero_apply, zero_add]
  refine ⟨z, ?_, ?_⟩
  · calc
      (HomologicalComplex.homologyMap (f ≫ (biprod.fst : A ⊞ B ⟶ A)) 3).hom z =
          (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) 3).hom
            ((HomologicalComplex.homologyMap f 3).hom z) :=
        homology_comp_apply f biprod.fst z
      _ = (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) 3).hom w := by rw [hz]
      _ = zA := hfst
  · calc
      (HomologicalComplex.homologyMap (f ≫ (biprod.snd : A ⊞ B ⟶ B)) 3).hom z =
          (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) 3).hom
            ((HomologicalComplex.homologyMap f 3).hom z) :=
        homology_comp_apply f biprod.snd z
      _ = (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) 3).hom w := by rw [hz]
      _ = zB := hsnd

/-- The concrete cokernel row produces all four maps and element gluing.
The geometric caller supplies the row and the denominator comparison internally. -/
private theorem h3_gluing_of_concrete_cokernel_row
    (D A B O S X : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (d : D ⟶ X) (a : A ⟶ X) (b : B ⟶ X) (o : O ⟶ X) (s : S ⟶ X)
    (f : cokernel d ⟶ cokernel a ⊞ cokernel b)
    (g : cokernel a ⊞ cokernel b ⟶ cokernel s)
    (hzero : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hzero).ShortExact)
    (hπf : cokernel.π d ≫ f = biprod.lift (cokernel.π a) (cokernel.π b))
    (hπgA : cokernel.π a ≫ biprod.inl ≫ g = cokernel.π s)
    (hπgB : cokernel.π b ≫ biprod.inr ≫ g = -cokernel.π s)
    (q : cokernel s ⟶ cokernel o)
    (hπq : cokernel.π s ≫ q = cokernel.π o)
    (hq : IsIso (HomologicalComplex.homologyMap q 3)) :
    ∃ rA : cokernel d ⟶ cokernel a,
      ∃ rB : cokernel d ⟶ cokernel b,
        ∃ tA : cokernel a ⟶ cokernel o,
          ∃ tB : cokernel b ⟶ cokernel o,
            cokernel.π d ≫ rA = cokernel.π a ∧
            cokernel.π d ≫ rB = cokernel.π b ∧
            cokernel.π a ≫ tA = cokernel.π o ∧
            cokernel.π b ≫ tB = cokernel.π o ∧
            rA ≫ tA = rB ≫ tB ∧
            ∀ zA : (cokernel a).homology (C := ModuleCat.{u} ℚ) 3,
              ∀ zB : (cokernel b).homology (C := ModuleCat.{u} ℚ) 3,
                (HomologicalComplex.homologyMap tA 3).hom zA =
                  (HomologicalComplex.homologyMap tB 3).hom zB →
                ∃ z : (cokernel d).homology (C := ModuleCat.{u} ℚ) 3,
                  (HomologicalComplex.homologyMap rA 3).hom z = zA ∧
                  (HomologicalComplex.homologyMap rB 3).hom z = zB := by
  let rA : cokernel d ⟶ cokernel a := f ≫ biprod.fst
  let rB : cokernel d ⟶ cokernel b := f ≫ biprod.snd
  let tA : cokernel a ⟶ cokernel o := biprod.inl ≫ g ≫ q
  let tB : cokernel b ⟶ cokernel o := -(biprod.inr ≫ g ≫ q)
  have hrA : cokernel.π d ≫ rA = cokernel.π a := by
    change cokernel.π d ≫ (f ≫ biprod.fst) = cokernel.π a
    rw [← Category.assoc, hπf, biprod.lift_fst]
  have hrB : cokernel.π d ≫ rB = cokernel.π b := by
    change cokernel.π d ≫ (f ≫ biprod.snd) = cokernel.π b
    rw [← Category.assoc, hπf, biprod.lift_snd]
  have htA : cokernel.π a ≫ tA = cokernel.π o := by
    calc
      cokernel.π a ≫ tA = (cokernel.π a ≫ biprod.inl ≫ g) ≫ q := by
        simp only [tA, Category.assoc]
      _ = cokernel.π s ≫ q := by rw [hπgA]
      _ = cokernel.π o := hπq
  have htB : cokernel.π b ≫ tB = cokernel.π o := by
    calc
      cokernel.π b ≫ tB = -((cokernel.π b ≫ biprod.inr ≫ g) ≫ q) := by
        simp only [tB, Preadditive.comp_neg, Category.assoc]
      _ = -((-cokernel.π s) ≫ q) := by rw [hπgB]
      _ = cokernel.π o := by rw [Preadditive.neg_comp, neg_neg, hπq]
  have hcomm : rA ≫ tA = rB ≫ tB := by
    apply (cancel_epi (cokernel.π d)).1
    calc
      cokernel.π d ≫ (rA ≫ tA) = (cokernel.π d ≫ rA) ≫ tA :=
        (Category.assoc _ _ _).symm
      _ = cokernel.π o := by rw [hrA, htA]
      _ = (cokernel.π d ≫ rB) ≫ tB := by rw [hrB, htB]
      _ = cokernel.π d ≫ (rB ≫ tB) := Category.assoc _ _ _
  refine ⟨rA,rB,tA,tB,hrA,hrB,htA,htB,hcomm,?_⟩
  intro zA zB hAgree
  letI : IsIso (HomologicalComplex.homologyMap q 3) := hq
  have hInjective : Function.Injective (HomologicalComplex.homologyMap q 3).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hA :
      (HomologicalComplex.homologyMap tA 3).hom zA =
        (HomologicalComplex.homologyMap q 3).hom
          ((HomologicalComplex.homologyMap (biprod.inl ≫ g) 3).hom zA) := by
    simpa only [tA, Category.assoc] using
      (homology_comp_apply (biprod.inl ≫ g) q zA)
  have hB :
      (HomologicalComplex.homologyMap tB 3).hom zB =
        -(HomologicalComplex.homologyMap q 3).hom
          ((HomologicalComplex.homologyMap (biprod.inr ≫ g) 3).hom zB) := by
    rw [show tB = -((biprod.inr ≫ g) ≫ q) by simp only [tB, Category.assoc]]
    rw [HomologicalComplex.homologyMap_neg, ModuleCat.hom_neg, LinearMap.neg_apply,
      homology_comp_apply]
  have hImage :
      (HomologicalComplex.homologyMap q 3).hom
          ((HomologicalComplex.homologyMap (biprod.inl ≫ g) 3).hom zA) +
        (HomologicalComplex.homologyMap q 3).hom
          ((HomologicalComplex.homologyMap (biprod.inr ≫ g) 3).hom zB) = 0 := by
    calc
      _ = (HomologicalComplex.homologyMap tA 3).hom zA -
          (HomologicalComplex.homologyMap tB 3).hom zB := by
            rw [hA,hB,sub_neg_eq_add]
      _ = 0 := sub_eq_zero.mpr hAgree
  have hRaw :
      (HomologicalComplex.homologyMap (biprod.inl ≫ g) 3).hom zA +
        (HomologicalComplex.homologyMap (biprod.inr ≫ g) 3).hom zB = 0 := by
    apply hInjective
    rw [map_add,map_zero]
    exact hImage
  obtain ⟨z,hzA,hzB⟩ := h3_biprod_lift_from_actual_shortExact
    (cokernel d) (cokernel a) (cokernel b) (cokernel s)
    f g hzero hSE zA zB hRaw
  exact ⟨z,hzA,hzB⟩

private abbrev coefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj coefficient.{u}
private abbrev chains (X : Type u) [TopologicalSpace X] :=
  chainFunctor.{u}.obj (TopCat.of X)
private abbrev inclusion (X : Type u) [TopologicalSpace X] (U : Set X) :
    chains ↥U ⟶ chains X :=
  chainFunctor.{u}.map
    (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X U)
private abbrev pair (X : Type u) [TopologicalSpace X] (U : Set X) :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X U

/-- Transport uses the canonical relative-cokernel isomorphisms and their actual
quotient equations, rather than identifying two relative models by coercion. -/
private theorem actual_pair_gluing_transport
    (X : Type u) [TopologicalSpace X] (D A B O : Set X)
    (rA : cokernel (inclusion X D) ⟶ cokernel (inclusion X A))
    (rB : cokernel (inclusion X D) ⟶ cokernel (inclusion X B))
    (tA : cokernel (inclusion X A) ⟶ cokernel (inclusion X O))
    (tB : cokernel (inclusion X B) ⟶ cokernel (inclusion X O))
    (hrA : cokernel.π (inclusion X D) ≫ rA = cokernel.π (inclusion X A))
    (hrB : cokernel.π (inclusion X D) ≫ rB = cokernel.π (inclusion X B))
    (htA : cokernel.π (inclusion X A) ≫ tA = cokernel.π (inclusion X O))
    (htB : cokernel.π (inclusion X B) ≫ tB = cokernel.π (inclusion X O))
    (hglue :
      ∀ zA : (cokernel (inclusion X A)).homology (C := ModuleCat.{u} ℚ) 3,
        ∀ zB : (cokernel (inclusion X B)).homology (C := ModuleCat.{u} ℚ) 3,
          (HomologicalComplex.homologyMap tA 3).hom zA =
            (HomologicalComplex.homologyMap tB 3).hom zB →
          ∃ z : (cokernel (inclusion X D)).homology (C := ModuleCat.{u} ℚ) 3,
            (HomologicalComplex.homologyMap rA 3).hom z = zA ∧
            (HomologicalComplex.homologyMap rB 3).hom z = zB) :
    ∃ rPA : (pair X D).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
          (pair X A).chainComplex (C := ModuleCat.{u} ℚ) coefficient,
      ∃ rPB : (pair X D).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
            (pair X B).chainComplex (C := ModuleCat.{u} ℚ) coefficient,
        ∃ tPA : (pair X A).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
              (pair X O).chainComplex (C := ModuleCat.{u} ℚ) coefficient,
          ∃ tPB : (pair X B).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
                (pair X O).chainComplex (C := ModuleCat.{u} ℚ) coefficient,
            (pair X D).chainComplexπ coefficient ≫ rPA = (pair X A).chainComplexπ coefficient ∧
            (pair X D).chainComplexπ coefficient ≫ rPB = (pair X B).chainComplexπ coefficient ∧
            (pair X A).chainComplexπ coefficient ≫ tPA = (pair X O).chainComplexπ coefficient ∧
            (pair X B).chainComplexπ coefficient ≫ tPB = (pair X O).chainComplexπ coefficient ∧
            rPA ≫ tPA = rPB ≫ tPB ∧
            ∀ zA : ((pair X A).chainComplex coefficient).homology (C := ModuleCat.{u} ℚ) 3,
              ∀ zB : ((pair X B).chainComplex coefficient).homology (C := ModuleCat.{u} ℚ) 3,
                (HomologicalComplex.homologyMap tPA 3).hom zA =
                  (HomologicalComplex.homologyMap tPB 3).hom zB →
                ∃ z : ((pair X D).chainComplex coefficient).homology (C := ModuleCat.{u} ℚ) 3,
                  (HomologicalComplex.homologyMap rPA 3).hom z = zA ∧
                  (HomologicalComplex.homologyMap rPB 3).hom z = zB := by
  let eD := actual_relative_cokernel_comparison X D coefficient.{u}
  let eA := actual_relative_cokernel_comparison X A coefficient.{u}
  let eB := actual_relative_cokernel_comparison X B coefficient.{u}
  let eO := actual_relative_cokernel_comparison X O coefficient.{u}
  have hD := actual_relative_cokernel_comparison_quotient X D coefficient.{u}
  have hA := actual_relative_cokernel_comparison_quotient X A coefficient.{u}
  have hB := actual_relative_cokernel_comparison_quotient X B coefficient.{u}
  have hO := actual_relative_cokernel_comparison_quotient X O coefficient.{u}
  let rPA := eD.hom ≫ rA ≫ eA.inv
  let rPB := eD.hom ≫ rB ≫ eB.inv
  let tPA := eA.hom ≫ tA ≫ eO.inv
  let tPB := eB.hom ≫ tB ≫ eO.inv
  have hAinv : cokernel.π (inclusion X A) ≫ eA.inv = (pair X A).chainComplexπ coefficient := by
    rw [← hA, Category.assoc, eA.hom_inv_id, Category.comp_id]
  have hBinv : cokernel.π (inclusion X B) ≫ eB.inv = (pair X B).chainComplexπ coefficient := by
    rw [← hB, Category.assoc, eB.hom_inv_id, Category.comp_id]
  have hOinv : cokernel.π (inclusion X O) ≫ eO.inv = (pair X O).chainComplexπ coefficient := by
    rw [← hO, Category.assoc, eO.hom_inv_id, Category.comp_id]
  have hrPA : (pair X D).chainComplexπ coefficient ≫ rPA =
      (pair X A).chainComplexπ coefficient := by
    calc
      _ = ((pair X D).chainComplexπ coefficient ≫ eD.hom) ≫ rA ≫ eA.inv := by
        exact (Category.assoc _ _ _).symm
      _ = (cokernel.π (inclusion X D) ≫ rA) ≫ eA.inv := by rw [hD]; rfl
      _ = (pair X A).chainComplexπ coefficient := by rw [hrA,hAinv]
  have hrPB : (pair X D).chainComplexπ coefficient ≫ rPB =
      (pair X B).chainComplexπ coefficient := by
    calc
      _ = ((pair X D).chainComplexπ coefficient ≫ eD.hom) ≫ rB ≫ eB.inv := by
        exact (Category.assoc _ _ _).symm
      _ = (cokernel.π (inclusion X D) ≫ rB) ≫ eB.inv := by rw [hD]; rfl
      _ = (pair X B).chainComplexπ coefficient := by rw [hrB,hBinv]
  have htPA : (pair X A).chainComplexπ coefficient ≫ tPA =
      (pair X O).chainComplexπ coefficient := by
    calc
      _ = ((pair X A).chainComplexπ coefficient ≫ eA.hom) ≫ tA ≫ eO.inv := by
        exact (Category.assoc _ _ _).symm
      _ = (cokernel.π (inclusion X A) ≫ tA) ≫ eO.inv := by rw [hA]; rfl
      _ = (pair X O).chainComplexπ coefficient := by rw [htA,hOinv]
  have htPB : (pair X B).chainComplexπ coefficient ≫ tPB =
      (pair X O).chainComplexπ coefficient := by
    calc
      _ = ((pair X B).chainComplexπ coefficient ≫ eB.hom) ≫ tB ≫ eO.inv := by
        exact (Category.assoc _ _ _).symm
      _ = (cokernel.π (inclusion X B) ≫ tB) ≫ eO.inv := by rw [hB]; rfl
      _ = (pair X O).chainComplexπ coefficient := by rw [htB,hOinv]
  have hcomm : rPA ≫ tPA = rPB ≫ tPB := by
    apply (cancel_epi ((pair X D).chainComplexπ coefficient)).1
    calc
      _ = ((pair X D).chainComplexπ coefficient ≫ rPA) ≫ tPA :=
        (Category.assoc _ _ _).symm
      _ = (pair X O).chainComplexπ coefficient := by rw [hrPA,htPA]
      _ = ((pair X D).chainComplexπ coefficient ≫ rPB) ≫ tPB := by rw [hrPB,htPB]
      _ = _ := Category.assoc _ _ _
  refine ⟨rPA,rPB,tPA,tPB,hrPA,hrPB,htPA,htPB,hcomm,?_⟩
  intro xA xB hAgree
  let yA := (HomologicalComplex.homologyMap eA.hom 3).hom xA
  let yB := (HomologicalComplex.homologyMap eB.hom 3).hom xB
  have hAcomp : eA.hom ≫ tA = tPA ≫ eO.hom := by simp only [tPA, Category.assoc, eO.inv_hom_id, Category.comp_id]
  have hBcomp : eB.hom ≫ tB = tPB ≫ eO.hom := by simp only [tPB, Category.assoc, eO.inv_hom_id, Category.comp_id]
  have hAgreeQ : (HomologicalComplex.homologyMap tA 3).hom yA =
      (HomologicalComplex.homologyMap tB 3).hom yB := by
    dsimp only [yA,yB]
    rw [← homology_comp_apply eA.hom tA xA,
      ← homology_comp_apply eB.hom tB xB, hAcomp,hBcomp,
      homology_comp_apply tPA eO.hom xA,
      homology_comp_apply tPB eO.hom xB]
    exact congrArg (HomologicalComplex.homologyMap eO.hom 3).hom hAgree
  obtain ⟨z,hzA,hzB⟩ := hglue yA yB hAgreeQ
  refine ⟨(HomologicalComplex.homologyMap eD.inv 3).hom z,?_,?_⟩
  · calc
      _ = (HomologicalComplex.homologyMap (eD.inv ≫ rPA) 3).hom z :=
        (homology_comp_apply eD.inv rPA z).symm
      _ = (HomologicalComplex.homologyMap (rA ≫ eA.inv) 3).hom z := by
        simp only [rPA, Category.assoc, eD.inv_hom_id_assoc]
      _ = (HomologicalComplex.homologyMap eA.inv 3).hom yA := by
        rw [homology_comp_apply,hzA]
      _ = xA := by
        dsimp only [yA]
        rw [← homology_comp_apply eA.hom eA.inv xA, eA.hom_inv_id,
          HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply]
  · calc
      _ = (HomologicalComplex.homologyMap (eD.inv ≫ rPB) 3).hom z :=
        (homology_comp_apply eD.inv rPB z).symm
      _ = (HomologicalComplex.homologyMap (rB ≫ eB.inv) 3).hom z := by
        simp only [rPB, Category.assoc, eD.inv_hom_id_assoc]
      _ = (HomologicalComplex.homologyMap eB.inv 3).hom yB := by
        rw [homology_comp_apply,hzB]
      _ = xB := by
        dsimp only [yB]
        rw [← homology_comp_apply eB.hom eB.inv xB, eB.hom_inv_id,
          HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- The new relative row is constructed from the existing actual absolute
intersection/sum row. No relative exactness is an input to this theorem. -/
private theorem actual_quotient_row
    (X : Type u) [TopologicalSpace X] (A B : Set X) :
    let sumMap : chains ↥A ⊞ chains ↥B ⟶ chains X :=
      biprod.desc (inclusion X A) (inclusion X B)
    ∃ (f : cokernel (inclusion X (A ∩ B)) ⟶
          cokernel (inclusion X A) ⊞ cokernel (inclusion X B))
      (g : cokernel (inclusion X A) ⊞ cokernel (inclusion X B) ⟶
          cokernel (image.ι sumMap))
      (w : f ≫ g = 0),
      cokernel.π (inclusion X (A ∩ B)) ≫ f =
        biprod.lift (cokernel.π (inclusion X A)) (cokernel.π (inclusion X B)) ∧
      cokernel.π (inclusion X A) ≫ biprod.inl ≫ g = cokernel.π (image.ι sumMap) ∧
      cokernel.π (inclusion X B) ≫ biprod.inr ≫ g = -cokernel.π (image.ι sumMap) ∧
      (ShortComplex.mk f g w).ShortExact := by
  classical
  dsimp only
  let kA : TopCat.of ↥(A ∩ B) ⟶ TopCat.of ↥A :=
    actualSubsetToSubset X (A ∩ B) A (fun _ hx => hx.1)
  let kB : TopCat.of ↥(A ∩ B) ⟶ TopCat.of ↥B :=
    actualSubsetToSubset X (A ∩ B) B (fun _ hx => hx.2)
  let a : chains ↥(A ∩ B) ⟶ chains ↥A := chainFunctor.map kA
  let b : chains ↥(A ∩ B) ⟶ chains ↥B := chainFunctor.map kB
  let sumMap : chains ↥A ⊞ chains ↥B ⟶ chains X :=
    biprod.desc (inclusion X A) (inclusion X B)
  let σ : chains ↥A ⊞ chains ↥B ⟶ image sumMap := factorThruImage sumMap
  let uA : chains ↥A ⟶ image sumMap := biprod.inl ≫ σ
  let uB : chains ↥B ⟶ image sumMap := biprod.inr ≫ σ
  let jS : image sumMap ⟶ chains X := image.ι sumMap
  have huA : uA ≫ jS = inclusion X A := by
    simp only [uA,jS,σ,Category.assoc,image.fac,sumMap,biprod.inl_desc]
  have huB : uB ≫ jS = inclusion X B := by
    simp only [uB,jS,σ,Category.assoc,image.fac,sumMap,biprod.inr_desc]
  have ha : a ≫ inclusion X A = inclusion X (A ∩ B) := by
    change chainFunctor.map kA ≫ chainFunctor.map _ = chainFunctor.map _
    rw [← chainFunctor.map_comp]
    congr 1
  have hb : b ≫ inclusion X B = inclusion X (A ∩ B) := by
    change chainFunctor.map kB ≫ chainFunctor.map _ = chainFunctor.map _
    rw [← chainFunctor.map_comp]
    congr 1
  have hcomm : a ≫ uA = b ≫ uB := by
    apply (cancel_mono jS).1
    rw [Category.assoc,huA,Category.assoc,huB,ha,hb]
  have hσ : biprod.desc uA uB = σ := by
    apply biprod.hom_ext' <;> simp only [uA,uB,biprod.inl_desc,biprod.inr_desc]
  obtain ⟨hzero,hAbs⟩ :=
    M669MVInternal.m669_actual_two_subset_small_shortExact X A B
  change (ShortComplex.mk (biprod.lift a (-b)) σ hzero).ShortExact at hAbs
  have hAbs' :
      (M691QuotientRowSupport.absoluteRow a b uA uB hcomm).ShortExact := by
    simpa only [M691QuotientRowSupport.absoluteRow,hσ] using hAbs
  have result := M691QuotientRowSupport.relativeQuotientRow a b uA uB jS hcomm hAbs'
  dsimp only at result
  rw [huA,huB,ha] at result
  exact result

theorem actual_closed_support_h3_gluing :
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (X : Type u) [TopologicalSpace X] (K L : Set X),
  IsClosed K → IsClosed L →
  let PUnion :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X (K ∪ L)ᶜ
  let PK :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X Kᶜ
  let PL :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X Lᶜ
  let PInter :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X (K ∩ L)ᶜ
  ∃ rK : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        PK.chainComplex (C := ModuleCat.{u} ℚ) R,
    ∃ rL : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
          PL.chainComplex (C := ModuleCat.{u} ℚ) R,
      ∃ sK : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            PInter.chainComplex (C := ModuleCat.{u} ℚ) R,
        ∃ sL : PL.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
              PInter.chainComplex (C := ModuleCat.{u} ℚ) R,
          PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rK =
            PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rL =
            PL.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ sK =
            PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          PL.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ sL =
            PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          rK ≫ sK = rL ≫ sL ∧
          ∀ zK : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
              (C := ModuleCat.{u} ℚ) 3,
            ∀ zL : (PL.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                (C := ModuleCat.{u} ℚ) 3,
              (HomologicalComplex.homologyMap sK 3).hom zK =
                (HomologicalComplex.homologyMap sL 3).hom zL →
              ∃ z : (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                  (C := ModuleCat.{u} ℚ) 3,
                (HomologicalComplex.homologyMap rK 3).hom z = zK ∧
                (HomologicalComplex.homologyMap rL 3).hom z = zL := by
  classical
  dsimp only
  intro X instX K L hK hL
  let A : Set X := Kᶜ
  let B : Set X := Lᶜ
  let O : Set X := A ∪ B
  have hA : IsOpen A := hK.isOpen_compl
  have hB : IsOpen B := hL.isOpen_compl
  let sumMap : chains ↥A ⊞ chains ↥B ⟶ chains X :=
    biprod.desc (inclusion X A) (inclusion X B)
  obtain ⟨iSO,hiSO,h2,h3⟩ :=
    M691SumComplementSupport.actual_union_small_image_factor_h2_h3 X A B hA hB
  change iSO ≫ inclusion X O = image.ι sumMap at hiSO
  change IsIso (HomologicalComplex.homologyMap iSO 2) at h2
  change IsIso (HomologicalComplex.homologyMap iSO 3) at h3
  letI : IsIso (HomologicalComplex.homologyMap iSO 3) := h3
  letI : Mono (inclusion X O) := by
    dsimp only [inclusion]
    infer_instance
  obtain ⟨q,hπq,hq⟩ := denominator_h3_cokernel_comparison
    (image sumMap) (chains ↥O) (chains X)
    (image.ι sumMap) (inclusion X O) iSO hiSO
    (inferInstance : Epi (HomologicalComplex.homologyMap iSO 3)) h2
  obtain ⟨f,g,w,hπf,hπgA,hπgB,hSE⟩ := actual_quotient_row X A B
  obtain ⟨rA,rB,tA,tB,hrA,hrB,htA,htB,_hcomm,hglue⟩ :=
    h3_gluing_of_concrete_cokernel_row
      (chains ↥(A ∩ B)) (chains ↥A) (chains ↥B) (chains ↥O)
      (image sumMap) (chains X)
      (inclusion X (A ∩ B)) (inclusion X A) (inclusion X B)
      (inclusion X O) (image.ι sumMap)
      f g w hSE hπf hπgA hπgB q hπq hq
  have result := actual_pair_gluing_transport X (A ∩ B) A B O
    rA rB tA tB hrA hrB htA htB hglue
  rw [Set.compl_union,Set.compl_inter]
  simpa only [pair,coefficient,A,B,O] using result

end KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH3Gluing
