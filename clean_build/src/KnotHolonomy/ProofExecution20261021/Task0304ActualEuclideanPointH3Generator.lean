import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

/-! Actual point-relative H3 generators and their literal translation field.
This is a source-only dependency. Positive coordinate-change invariance and
W fundamental-class/boundary-span statements are not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanPointH3Generator

private abbrev m775E := EuclideanSpace ℝ (Fin 3)
private abbrev m775Y : Type u := ULift.{u} m775E
private abbrev m775R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev m775C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj m775R.{u}
private abbrev m775Origin : m775Y.{u} := ULift.up (0 : m775E)
private abbrev m775P (x : m775Y.{u}) : SSetPair.{u} :=
  actualSingularPair m775Y.{u} (Set.ofPred (fun y : m775Y.{u} => y ≠ x))
private abbrev m775Q (x : m775Y.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (m775P.{u} x).chainComplex (C := ModuleCat.{u} ℚ) m775R.{u}
private abbrev m775H (x : m775Y.{u}) : ModuleCat.{u} ℚ :=
  (m775Q.{u} x).homology (C := ModuleCat.{u} ℚ) 3
private def m775Tau (x : m775Y.{u}) : TopCat.of m775Y.{u} ⟶ TopCat.of m775Y.{u} :=
  TopCat.ofHom
    ⟨fun y : m775Y.{u} => ULift.up (x.down + y.down),
      continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩

/-- M687 supplies an actual ball-to-puncture chain map. Its image, rather than
an identification of the two relative objects, selects the origin generator. -/
private theorem m775_origin_generator :
    ∃ g0 : m775H.{u} m775Origin.{u},
      g0 ≠ 0 ∧ ∀ z : m775H.{u} m775Origin.{u}, ∃ a : ℚ, z = a • g0 := by
  classical
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3.actual_euclidean_ball_relative_h3_local_generators.{u}
  rcases hParent with
    ⟨hSE, eta, hEtaPi, hEtaDelta, hX3, hX2, hDelta,
      rho, hRho, hHRho, gSphere, hgSphere, hspanSphere,
      gPunctured, hImageP, hgPunctured, hspanPunctured,
      gRelative, hImageRelative, hgRelative, hspanRelative, hSphere, hBalls⟩
  obtain ⟨hClosed, hCompact, FK0, hFK0Pi, hFK0Iso,
    gK, hImageK, hgK, hspanK, hPoints⟩ := hBalls 1 zero_lt_one
  have hOrigin : ‖m775Origin.{u}.down‖ ≤ (1 : ℝ) := by
    change ‖(0 : m775E)‖ ≤ (1 : ℝ)
    simp only [norm_zero, zero_le_one]
  obtain ⟨F, hFPi, hFIso, hImageNZ, hImageSpan⟩ := hPoints m775Origin.{u} hOrigin
  refine ⟨(HomologicalComplex.homologyMap F 3).hom gK, ?_, ?_⟩
  · exact hImageNZ
  · exact hImageSpan

private theorem m775_generator_push
    (V W : ModuleCat.{u} ℚ) (e : V ≃ₗ[ℚ] W)
    (g : V) (hg : g ≠ 0) (hspan : ∀ z : V, ∃ a : ℚ, z = a • g) :
    e g ≠ 0 ∧ ∀ z : W, ∃ a : ℚ, z = a • e g := by
  constructor
  · intro hz
    exact hg (e.injective (hz.trans e.map_zero.symm))
  · intro z
    obtain ⟨a, ha⟩ := hspan (e.symm z)
    refine ⟨a, ?_⟩
    calc
      z = e (e.symm z) := (e.apply_symm_apply z).symm
      _ = e (a • g) := congrArg e ha
      _ = a • e g := e.map_smul a g

private abbrev m775Inc (x : m775Y.{u}) :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
    m775Y.{u} (Set.ofPred (fun y : m775Y.{u} => y ≠ x))

private def m775TranslationHomeomorph (x : m775Y.{u}) : m775Y.{u} ≃ₜ m775Y.{u} where
  toFun y := ULift.up (x.down + y.down)
  invFun y := ULift.up (-x.down + y.down)
  left_inv y := by
    apply ULift.ext
    change -x.down + (x.down + y.down) = y.down
    simp only [← add_assoc, neg_add_cancel, zero_add]
  right_inv y := by
    apply ULift.ext
    change x.down + (-x.down + y.down) = y.down
    simp only [← add_assoc, add_neg_cancel, zero_add]
  continuous_toFun :=
    continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)
  continuous_invFun :=
    continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)

private theorem m775TranslationHomeomorph_hom (x : m775Y.{u}) :
    (TopCat.isoOfHomeo (m775TranslationHomeomorph.{u} x)).hom = m775Tau.{u} x := rfl

private theorem m775_translate_ne (x y : m775Y.{u}) (hy : y ≠ m775Origin.{u}) :
    (ULift.up (x.down + y.down) : m775Y.{u}) ≠ x := by
  intro h
  apply hy
  apply ULift.ext
  change y.down = (0 : m775E)
  have he : x.down + y.down = x.down + 0 := by
    simpa only [add_zero] using congrArg (fun z : m775Y.{u} => z.down) h
  exact add_left_cancel he

private theorem m775_untranslate_ne (x y : m775Y.{u}) (hy : y ≠ x) :
    (ULift.up (-x.down + y.down) : m775Y.{u}) ≠ m775Origin.{u} := by
  intro h
  apply hy
  apply ULift.ext
  have he : -x.down + y.down = (0 : m775E) :=
    congrArg (fun z : m775Y.{u} => z.down) h
  have he' := congrArg (fun z : m775E => x.down + z) he
  simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using he'

private def m775PunctureTranslationHomeomorph (x : m775Y.{u}) :
    {y : m775Y.{u} // y ≠ m775Origin.{u}} ≃ₜ {y : m775Y.{u} // y ≠ x} where
  toFun y := ⟨m775TranslationHomeomorph.{u} x y.val,
    m775_translate_ne.{u} x y.val y.property⟩
  invFun y := ⟨(m775TranslationHomeomorph.{u} x).symm y.val,
    m775_untranslate_ne.{u} x y.val y.property⟩
  left_inv y := by
    apply Subtype.ext
    exact (m775TranslationHomeomorph.{u} x).left_inv y.val
  right_inv y := by
    apply Subtype.ext
    exact (m775TranslationHomeomorph.{u} x).right_inv y.val
  continuous_toFun :=
    ((m775TranslationHomeomorph.{u} x).continuous_toFun.comp continuous_subtype_val).subtype_mk
      (fun y => m775_translate_ne.{u} x y.val y.property)
  continuous_invFun :=
    ((m775TranslationHomeomorph.{u} x).symm.continuous_toFun.comp continuous_subtype_val).subtype_mk
      (fun y => m775_untranslate_ne.{u} x y.val y.property)

private def m775TranslationPairIso (x : m775Y.{u}) : m775P.{u} m775Origin.{u} ≅ m775P.{u} x := by
  have hsq :
      (TopCat.isoOfHomeo (m775PunctureTranslationHomeomorph.{u} x)).hom ≫ m775Inc.{u} x =
        m775Inc.{u} m775Origin.{u} ≫ m775Tau.{u} x := by
    apply CategoryTheory.ConcreteCategory.ext_apply
    intro y
    rfl
  refine MorphismProperty.Arrow.isoMk
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (m775PunctureTranslationHomeomorph.{u} x)))
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (m775TranslationHomeomorph.{u} x))) ?_
  change
    TopCat.toSSet.map (TopCat.isoOfHomeo (m775PunctureTranslationHomeomorph.{u} x)).hom ≫
        TopCat.toSSet.map (m775Inc.{u} x) =
      TopCat.toSSet.map (m775Inc.{u} m775Origin.{u}) ≫ TopCat.toSSet.map (m775Tau.{u} x)
  simpa only [← CategoryTheory.Functor.map_comp] using
    congrArg (fun f => TopCat.toSSet.map f) hsq

private def m775TranslationChainIso (x : m775Y.{u}) : m775Q.{u} m775Origin.{u} ≅ m775Q.{u} x :=
  ((SSetPair.chainComplexFunctor (ModuleCat.{u} ℚ)).obj m775R.{u}).mapIso
    (m775TranslationPairIso.{u} x)

private abbrev m775T (x : m775Y.{u}) : m775Q.{u} m775Origin.{u} ⟶ m775Q.{u} x :=
  (m775TranslationChainIso.{u} x).hom

private theorem m775T_pi (x : m775Y.{u}) :
    (m775P.{u} m775Origin.{u}).chainComplexπ (C := ModuleCat.{u} ℚ) m775R.{u} ≫
        m775T.{u} x =
      m775C.{u}.map (m775Tau.{u} x) ≫
        (m775P.{u} x).chainComplexπ (C := ModuleCat.{u} ℚ) m775R.{u} := by
  have hright :
      ((SSetPair.chainComplexFunctorRight (ModuleCat.{u} ℚ)).obj m775R.{u}).map
          (m775TranslationPairIso.{u} x).hom = m775C.{u}.map (m775Tau.{u} x) := by
    rfl
  have hnat :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app m775R.{u}).naturality
      (m775TranslationPairIso.{u} x).hom
  change
    ((SSetPair.chainComplexFunctorRight (ModuleCat.{u} ℚ)).obj m775R.{u}).map
          (m775TranslationPairIso.{u} x).hom ≫
        (m775P.{u} x).chainComplexπ (C := ModuleCat.{u} ℚ) m775R.{u} =
      (m775P.{u} m775Origin.{u}).chainComplexπ (C := ModuleCat.{u} ℚ) m775R.{u} ≫
        m775T.{u} x at hnat
  rw [hright] at hnat
  exact hnat.symm

private theorem m775T_h3_isIso (x : m775Y.{u}) :
    IsIso (HomologicalComplex.homologyMap (m775T.{u} x) 3) := by
  let H3 := HomologicalComplex.homologyFunctor
    (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 3
  change IsIso ((H3.mapIso (m775TranslationChainIso.{u} x)).hom)
  infer_instance

/-- One actual point-H3 generator is selected at the origin; the entire
literal translation family precedes its all-point nonzero/spanning conclusions.
No positive coordinate-change invariance is asserted. -/
theorem actual_euclidean_point_h3_generator_translation_field :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
let origin : Y := ULift.up (0 : E)
let P : Y → SSetPair.{u} := fun x =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    Y (Set.ofPred (fun y : Y => y ≠ x))
let Q : Y → ChainComplex (ModuleCat.{u} ℚ) ℕ := fun x =>
  (P x).chainComplex (C := ModuleCat.{u} ℚ) R
let H : Y → ModuleCat.{u} ℚ := fun x =>
  (Q x).homology (C := ModuleCat.{u} ℚ) 3
let tau : Y → (TopCat.of Y ⟶ TopCat.of Y) := fun x =>
  TopCat.ofHom
    ⟨fun y : Y => ULift.up (x.down + y.down),
      continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩
∃ g0 : H origin,
  g0 ≠ 0 ∧ (∀ z : H origin, ∃ a : ℚ, z = a • g0) ∧
  ∃ T : ∀ x : Y, (Q origin ⟶ Q x),
    (∀ x : Y,
      (P origin).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ T x =
        C.map (tau x) ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    (∀ x : Y, IsIso (HomologicalComplex.homologyMap (T x) 3)) ∧
    let mu : ∀ x : Y, H x := fun x =>
      (HomologicalComplex.homologyMap (T x) 3).hom g0
    (∀ x : Y, mu x ≠ 0) ∧
    ∀ (x : Y) (z : H x), ∃ a : ℚ, z = a • mu x
:= by
  classical
  obtain ⟨g0, hg0, hspan0⟩ := m775_origin_generator.{u}
  refine ⟨g0, hg0, hspan0, (fun x => m775T.{u} x), ?_, ?_, ?_, ?_⟩
  · intro x
    exact m775T_pi.{u} x
  · intro x
    exact m775T_h3_isIso.{u} x
  · intro x
    letI : IsIso (HomologicalComplex.homologyMap (m775T.{u} x) 3) :=
      m775T_h3_isIso.{u} x
    let e : m775H.{u} m775Origin.{u} ≃ₗ[ℚ] m775H.{u} x :=
      (asIso (HomologicalComplex.homologyMap (m775T.{u} x) 3)).toLinearEquiv
    exact (m775_generator_push.{u} _ _ e g0 hg0 hspan0).1
  · intro x z
    letI : IsIso (HomologicalComplex.homologyMap (m775T.{u} x) 3) :=
      m775T_h3_isIso.{u} x
    let e : m775H.{u} m775Origin.{u} ≃ₗ[ℚ] m775H.{u} x :=
      (asIso (HomologicalComplex.homologyMap (m775T.{u} x) 3)).toLinearEquiv
    exact (m775_generator_push.{u} _ _ e g0 hg0 hspan0).2 z

end KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanPointH3Generator
