import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereFullH2Generator
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual rational local relative H3 of lifted Euclidean 3-space.
The relative complex below is literally the cokernel of the actual inclusion.
Its canonical-pair comparison and LES sign are explicit. SOURCE ONLY. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M661RadialSource

open scoped ContinuousMap

private def actualRadialDown (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : ULift.{u} E // x.down ≠ 0} ≃ₜ ({0}ᶜ : Set E) :=
  (Homeomorph.ulift : ULift.{u} E ≃ₜ E).subtype (fun x => by
    change x.down ≠ 0 ↔ x.down ≠ 0
    exact Iff.rfl)

/-- Every homotopy and inverse is constructed from the actual radial homeomorphism. -/
private def actualRadialHomotopyEquiv (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : ULift.{u} E // x.down ≠ 0} ≃ₕ
      ULift.{u} ↥(Metric.sphere (0 : E) 1) := by
  letI : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).contractibleSpace
      ⟨(1 : ℝ), (by change (0 : ℝ) < 1; exact zero_lt_one)⟩
  let eRay : Set.Ioi (0 : ℝ) ≃ₕ Unit :=
    Classical.choice (ContractibleSpace.hequiv_unit (Set.Ioi (0 : ℝ)))
  let eProd : (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) ≃ₕ
      Metric.sphere (0 : E) 1 :=
    ((ContinuousMap.HomotopyEquiv.refl (Metric.sphere (0 : E) 1)).prodCongr eRay).trans
      (Homeomorph.prodUnique (Metric.sphere (0 : E) 1) Unit).toHomotopyEquiv
  exact (((actualRadialDown E).trans (homeomorphUnitSphereProd E)).toHomotopyEquiv.trans
    eProd).trans
      (Homeomorph.ulift : ULift.{u} ↥(Metric.sphere (0 : E) 1) ≃ₜ
        Metric.sphere (0 : E) 1).symm.toHomotopyEquiv

private theorem actualRadialHomotopyEquiv_forward (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : {x : ULift.{u} E // x.down ≠ 0}) :
    ((actualRadialHomotopyEquiv E) a).down.val = ‖a.val.down‖⁻¹ • a.val.down := by
  change (1 : ℝ) • (‖a.val.down‖⁻¹ • a.val.down) = ‖a.val.down‖⁻¹ • a.val.down
  exact one_smul ℝ _

end M661RadialSource

namespace M661RelativeComparison

private noncomputable def actual_relative_cokernel_comparison
    (X : Type u) [TopologicalSpace X] (A : Set X) (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplex R ≅
      cokernel (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (actualSubsetInclusion X A)) :=
  ((actualSingularPair X A).isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso
    (colimit.isColimit
      (parallelPair
        (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
          (actualSubsetInclusion X A)) 0))

private theorem actual_relative_cokernel_comparison_quotient
    (X : Type u) [TopologicalSpace X] (A : Set X) (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexπ R ≫
        (actual_relative_cokernel_comparison X A R).hom =
      cokernel.π (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (actualSubsetInclusion X A)) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((actualSingularPair X A).isColimitCokernelCoforkChainComplex R)
    (colimit.isColimit
      (parallelPair
        (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
          (actualSubsetInclusion X A)) 0))
    WalkingParallelPair.one

private theorem actual_relative_delta_literal_cokernel
    (X : Type u) [TopologicalSpace X] (A : Set X) (R : ModuleCat.{u} ℚ)
    (hSE : (ShortComplex.mk
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (actualSubsetInclusion X A))
      (cokernel.π (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (actualSubsetInclusion X A)))
      (cokernel.condition
        (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
          (actualSubsetInclusion X A)))).ShortExact) :
    HomologicalComplex.homologyMap
        (actual_relative_cokernel_comparison X A R).hom 3 ≫
        hSE.δ 3 2 (by simp) =
      (actualSingularPair X A).homologyδ R 3 2 := by
  let P : SSetPair.{u} := actualSingularPair X A
  let j : P.left.chainComplex R ⟶ P.right.chainComplex R :=
    ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
      (actualSubsetInclusion X A)
  let S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hquot : P.chainComplexπ R ≫
      (actual_relative_cokernel_comparison X A R).hom = cokernel.π j :=
    actual_relative_cokernel_comparison_quotient X A R
  let φ : P.chainComplexShortComplex R ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (actual_relative_cokernel_comparison X A R).hom
      comm₁₂ := by
        change (𝟙 (P.left.chainComplex R)) ≫ j =
          j ≫ 𝟙 (P.right.chainComplex R)
        exact (Category.id_comp j).trans ((Category.comp_id j).symm)
      comm₂₃ := by
        change (𝟙 (P.right.chainComplex R)) ≫ cokernel.π j =
          P.chainComplexπ R ≫ (actual_relative_cokernel_comparison X A R).hom
        rw [Category.id_comp]
        exact hquot.symm }
  have hNat := HomologicalComplex.HomologySequence.δ_naturality φ
    (P.shortExact_chainComplexShortComplex R) hSE 3 2 (by simp)
  change P.homologyδ R 3 2 ≫
      HomologicalComplex.homologyMap (𝟙 (P.left.chainComplex R)) 2 =
    HomologicalComplex.homologyMap
        (actual_relative_cokernel_comparison X A R).hom 3 ≫
      hSE.δ 3 2 (by simp) at hNat
  rw [HomologicalComplex.homologyMap_id, Category.comp_id] at hNat
  exact hNat.symm

end M661RelativeComparison

namespace M661Internal

private theorem actual_higher_homology_zero_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)).homology n) := by
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
    (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (ULift.{u} Unit)
  let f : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) := TopCat.ofHom e.toFun
  let g : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have hH : F.map (f ≫ g) = F.map (𝟙 (TopCat.of X)) :=
    (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) from H).congr_homologyMap_singularChainComplexFunctor R n
  have hpoint : IsZero (F.obj (TopCat.of (ULift.{u} Unit))) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) n R (TopCat.of (ULift.{u} Unit)) hn
  apply (IsZero.iff_id_eq_zero (F.obj (TopCat.of X))).2
  calc
    𝟙 (F.obj (TopCat.of X)) = F.map (𝟙 (TopCat.of X)) := (F.map_id _).symm
    _ = F.map (f ≫ g) := hH.symm
    _ = F.map f ≫ F.map g := F.map_comp f g
    _ = 0 := by rw [hpoint.eq_zero_of_tgt (F.map f), zero_comp]

private theorem actual_homology_isIso_of_homotopyEquiv
    (n : ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).map (TopCat.ofHom e.toFun)) := by
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
    (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨HL⟩ := e.left_inv
  obtain ⟨HR⟩ := e.right_inv
  have hleft : F.map (f ≫ g) = F.map (𝟙 (TopCat.of X)) :=
    (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) from HL).congr_homologyMap_singularChainComplexFunctor R n
  have hright : F.map (g ≫ f) = F.map (𝟙 (TopCat.of Y)) :=
    (show TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) from HR).congr_homologyMap_singularChainComplexFunctor R n
  let eH : F.obj (TopCat.of X) ≅ F.obj (TopCat.of Y) :=
    { hom := F.map f
      inv := F.map g
      hom_inv_id := by rw [← F.map_comp, hleft, F.map_id]
      inv_hom_id := by rw [← F.map_comp, hright, F.map_id] }
  exact eH.isIso_hom

private theorem actual_generator_pull
    {M N : Type u}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (e : M ≃ₗ[ℚ] N) (gN : N) (hgN : gN ≠ 0)
    (hgen : ∀ z : N, ∃ q : ℚ, z = q • gN) :
    e.symm gN ≠ 0 ∧
      (∀ z : M, ∃ q : ℚ, z = q • e.symm gN) ∧
      e (e.symm gN) = gN := by
  refine ⟨(e.symm.map_ne_zero_iff).2 hgN, ?_, e.apply_symm_apply gN⟩
  intro z
  obtain ⟨q, hq⟩ := hgen (e z)
  refine ⟨q, ?_⟩
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (q • gN) := congrArg e.symm hq
    _ = q • e.symm gN := e.symm.map_smul q gN

end M661Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
open M661Internal M661RadialSource M661RelativeComparison

theorem actual_euclidean_relative_h3_generator :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let A : Set X := {x | x.down ≠ 0}
let Y : Type u := ULift.{u} ↥(Metric.sphere (0 : E) 1)
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
let iA : TopCat.of ↥A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
let CA := C.obj (TopCat.of ↥A)
let CX := C.obj (TopCat.of X)
let CY := C.obj (TopCat.of Y)
let j : CA ⟶ CX := C.map iA
let Rel : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.cokernel j
let P := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
∃ hSE : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact,
  ∃ η : P.chainComplex R ≅ Rel,
    P.chainComplexπ R ≫ η.hom = cokernel.π j ∧
    HomologicalComplex.homologyMap η.hom 3 ≫ hSE.δ 3 2 (by decide) =
      P.homologyδ R 3 2 (by decide) ∧
    IsZero (CX.homology 3) ∧ IsZero (CX.homology 2) ∧
    IsIso (hSE.δ 3 2 (by decide)) ∧
    ∃ ρ : TopCat.of ↥A ⟶ TopCat.of Y,
      (∀ a : ↥A, (ρ a).down.val = ‖a.val.down‖⁻¹ • a.val.down) ∧
      let Hρ : CA.homology 2 ⟶ CY.homology 2 :=
        HomologicalComplex.homologyMap (C.map ρ) 2
      IsIso Hρ ∧
      ∃ gSphere : CY.homology 2,
        gSphere ≠ 0 ∧ (∀ z : CY.homology 2, ∃ q : ℚ, z = q • gSphere) ∧
        ∃ gPunctured : CA.homology 2,
          Hρ.hom gPunctured = gSphere ∧ gPunctured ≠ 0 ∧
          (∀ z : CA.homology 2, ∃ q : ℚ, z = q • gPunctured) ∧
          ∃ gRelative : Rel.homology 3,
            (hSE.δ 3 2 (by decide)).hom gRelative = gPunctured ∧
            gRelative ≠ 0 ∧ (∀ z : Rel.homology 3, ∃ q : ℚ, z = q • gRelative) ∧
            Hρ.hom ((hSE.δ 3 2 (by decide)).hom gRelative) = gSphere := by
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let A : Set X := {x | x.down ≠ 0}
  let Y : Type u := ULift.{u} ↥(Metric.sphere (0 : E) 1)
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iA : TopCat.of ↥A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let CY := C.obj (TopCat.of Y)
  let j : CA ⟶ CX := C.map iA
  let Rel : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.cokernel j
  let P := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
  classical
  haveI : Mono j := by
    change Mono (SSet.chainComplexMap (actualSingularPair X A).hom R)
    infer_instance
  have hSE : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j)
      mono_f := inferInstance
      epi_g := inferInstance }
  let η : P.chainComplex R ≅ Rel := actual_relative_cokernel_comparison X A R
  have hηq : P.chainComplexπ R ≫ η.hom = cokernel.π j :=
    actual_relative_cokernel_comparison_quotient X A R
  have hηδ : HomologicalComplex.homologyMap η.hom 3 ≫ hSE.δ 3 2 (by decide) =
      P.homologyδ R 3 2 (by decide) :=
    actual_relative_delta_literal_cokernel X A R hSE
  letI : ContractibleSpace X :=
    (Homeomorph.ulift : X ≃ₜ E).contractibleSpace
  have hX3 : IsZero (CX.homology 3) :=
    actual_higher_homology_zero_of_contractible.{u} X 3 (by decide)
  have hX2 : IsZero (CX.homology 2) :=
    actual_higher_homology_zero_of_contractible.{u} X 2 (by decide)
  have hδ : IsIso (hSE.δ 3 2 (by decide)) :=
    hSE.isIso_δ 3 2 (by decide) hX3 hX2
  letI : IsIso (hSE.δ 3 2 (by decide)) := hδ
  let eRad := actualRadialHomotopyEquiv.{u} E
  let ρ : TopCat.of ↥A ⟶ TopCat.of Y := TopCat.ofHom eRad.toFun
  have hρ : ∀ a : ↥A, (ρ a).down.val = ‖a.val.down‖⁻¹ • a.val.down :=
    actualRadialHomotopyEquiv_forward E
  let Hρ : CA.homology 2 ⟶ CY.homology 2 :=
    HomologicalComplex.homologyMap (C.map ρ) 2
  have hHρ : IsIso Hρ := by
    change IsIso (((singularHomologyFunctor (ModuleCat.{u} ℚ) 2).obj R).map
      (TopCat.ofHom eRad.toFun))
    exact actual_homology_isIso_of_homotopyEquiv.{u} 2 eRad
  letI : IsIso Hρ := hHρ
  obtain ⟨_hsmallzero, _hsmallSE, _hB2, _hB1, _eSmall, _hESmall,
      _gOverlap, _hgOverlap, _hgenOverlap, _g2, _hg2, _hNZ2, _hgen2,
      _himage2, _hdelta2, _hJ, gSphere, _hFullImage, hgSphere, hspanSphere⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereFullH2Generator.actual_sphere_full_h2_generator.{u}
  let eρ : CA.homology 2 ≃ₗ[ℚ] CY.homology 2 := (asIso Hρ).toLinearEquiv
  let eδ : Rel.homology 3 ≃ₗ[ℚ] CA.homology 2 :=
    (asIso (hSE.δ 3 2 rfl)).toLinearEquiv
  obtain ⟨hgP, hspanP, himageP⟩ := actual_generator_pull eρ gSphere hgSphere hspanSphere
  obtain ⟨hgR, hspanR, himageR⟩ :=
    actual_generator_pull eδ (eρ.symm gSphere) hgP hspanP
  change Hρ.hom (eρ.symm gSphere) = gSphere at himageP
  change (hSE.δ 3 2 (by decide)).hom (eδ.symm (eρ.symm gSphere)) =
    eρ.symm gSphere at himageR
  refine ⟨hSE, η, hηq, hηδ, hX3, hX2, hδ, ρ, hρ, hHρ,
    gSphere, hgSphere, hspanSphere, eρ.symm gSphere, himageP, hgP, hspanP,
    eδ.symm (eρ.symm gSphere), himageR, hgR, hspanR, ?_⟩
  rw [himageR]
  exact himageP

end KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
