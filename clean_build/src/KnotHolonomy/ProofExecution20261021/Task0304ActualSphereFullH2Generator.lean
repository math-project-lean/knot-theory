import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallH2Generator
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison

/-! The same small-complex generator, sent by the actual H2 image-inclusion map.
The complete original small-generator payload and LES-delta value are retained.
SOURCE ONLY: M644 must have an actual strict artifact before native registration. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace M647Internal

private theorem actual_sphere_coordinate_cover :
    let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
    let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
    IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ := by
  let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hc : Continuous (fun x : X => x.down.val 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).comp
      (continuous_subtype_val.comp continuous_uliftDown)
  refine ⟨isOpen_lt continuous_const hc, isOpen_lt hc continuous_const, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : (-1 : ℝ) < x.down.val 0
  · exact Or.inl hx
  · exact Or.inr (lt_of_le_of_lt (le_of_not_gt hx)
      (lt_trans (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)) zero_lt_one))

private theorem generator_push
    {M N : ModuleCat.{u} ℚ} (f : M ⟶ N) [IsIso f]
    (g : M) (hg : g ≠ 0) (hspan : ∀ z : M, ∃ q : ℚ, z = q • g) :
    f.hom g ≠ 0 ∧ (∀ z : N, ∃ q : ℚ, z = q • f.hom g) := by
  have hbij : Function.Bijective f.hom :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso f
  constructor
  · intro hz
    apply hg
    exact hbij.1 (by simpa only [map_zero] using hz)
  · intro z
    obtain ⟨x, hx⟩ := hbij.2 z
    obtain ⟨q, hq⟩ := hspan x
    refine ⟨q, ?_⟩
    calc
      z = f.hom x := hx.symm
      _ = f.hom (q • g) := congrArg f.hom hq
      _ = q • f.hom g := f.hom.map_smul q g

end M647Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereFullH2Generator
open M647Internal

theorem actual_sphere_full_h2_generator :
let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let A : Set X := U ∩ V
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let kU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  let kV : TopCat.of ↥A ⟶ TopCat.of ↥V :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
  let CU := C.obj (TopCat.of ↥U)
  let CV := C.obj (TopCat.of ↥V)
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let B : ChainComplex (ModuleCat.{u} ℚ) ℕ := CU ⊞ CV
  let f : B ⟶ CX := biprod.desc (C.map iU) (C.map iV)
  let tau : CA ⟶ B := biprod.lift (C.map kU) (-(C.map kV))
  let S : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.image f
  let sigma : B ⟶ S := CategoryTheory.Limits.factorThruImage f
  ∃ hzero : tau ≫ sigma = 0,
    ∃ hSE : (ShortComplex.mk tau sigma hzero).ShortExact,
      IsZero (B.homology 2) ∧ IsZero (B.homology 1) ∧
        ∃ e : S.homology 2 ≃ₗ[ℚ] CA.homology 1,
          e.toLinearMap = (hSE.δ 2 1 (by decide)).hom ∧
            ∃ gA : CA.homology 1,
              gA ≠ 0 ∧ (∀ z : CA.homology 1, ∃ q : ℚ, z = q • gA) ∧
                ∃ g2 : S.homology 2,
                  g2 = e.symm gA ∧ g2 ≠ 0 ∧
                    (∀ z : S.homology 2, ∃ q : ℚ, z = q • g2) ∧
                    e g2 = gA ∧ (hSE.δ 2 1 (by decide)).hom g2 = gA ∧
                    let J : S.homology 2 ⟶ CX.homology 2 :=
                      (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
                        (ComplexShape.down ℕ) 2).map (CategoryTheory.Limits.image.ι f)
                    IsIso J ∧ ∃ gFull : CX.homology 2,
                      gFull = J.hom g2 ∧ gFull ≠ 0 ∧
                        ∀ z : CX.homology 2, ∃ q : ℚ, z = q • gFull := by
  let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let A : Set X := U ∩ V
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let kU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  let kV : TopCat.of ↥A ⟶ TopCat.of ↥V :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
  let CU := C.obj (TopCat.of ↥U)
  let CV := C.obj (TopCat.of ↥V)
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let B : ChainComplex (ModuleCat.{u} ℚ) ℕ := CU ⊞ CV
  let f : B ⟶ CX := biprod.desc (C.map iU) (C.map iV)
  let tau : CA ⟶ B := biprod.lift (C.map kU) (-(C.map kV))
  let S : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.image f
  let sigma : B ⟶ S := CategoryTheory.Limits.factorThruImage f
  let J : S.homology 2 ⟶ CX.homology 2 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 2).map (CategoryTheory.Limits.image.ι f)
  obtain ⟨hzero, hSE, hB2, hB1, e, hMap, gA, hgA, hgenA,
      g2, hg2, hNZ, hSpan, hImage, hDelta⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallH2Generator.actual_sphere_small_h2_generator.{u}
  obtain ⟨hU, hV, hUV⟩ := actual_sphere_coordinate_cover.{u}
  have hJ : IsIso J :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison.actual_small_full_h2_comparison.{u}
      X U V hU hV hUV
  letI : IsIso J := hJ
  obtain ⟨hFullNZ, hFullSpan⟩ := generator_push J g2 hNZ hSpan
  exact ⟨hzero, hSE, hB2, hB1, e, hMap, gA, hgA, hgenA,
    g2, hg2, hNZ, hSpan, hImage, hDelta, hJ,
    J.hom g2, rfl, hFullNZ, hFullSpan⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereFullH2Generator
