import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-! M687 complete source-only draft. Actual closedball relative H3 classes in
lifted Euclidean3space, retaining one M661 gRelative before every radius/point.
No native/import/probe execution before Root gate and registration. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function
open scoped ContinuousMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open private M661Internal.actual_homology_isIso_of_homotopyEquiv
  M661Internal.actual_generator_pull
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3

private theorem actual_closed_ball_properties (r : ℝ) :
    let K : Set (ULift.{u} (EuclideanSpace ℝ (Fin 3))) := {p | ‖p.down‖ ≤ r}
    IsClosed K ∧ IsCompact K := by
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let e : X ≃ₜ E := Homeomorph.ulift
  let K : Set X := {p | ‖p.down‖ ≤ r}
  have hK : K = e ⁻¹' Metric.closedBall (0 : E) r := by
    ext p
    change ‖p.down‖ ≤ r ↔ dist p.down 0 ≤ r
    rw [dist_zero_right]
  change IsClosed K ∧ IsCompact K
  rw [hK]
  exact ⟨e.isClosed_preimage.2 Metric.isClosed_closedBall,
    e.isCompact_preimage.2 (isCompact_closedBall (0 : E) r)⟩

/-- This literal point-puncture/origin-puncture homeomorphism fixes every
ambient ULift point. It adds no identification of a different pair model. -/
private def actual_origin_puncture_homeomorph :
    {p : ULift.{u} (EuclideanSpace ℝ (Fin 3)) //
      p ≠ (ULift.up (0 : EuclideanSpace ℝ (Fin 3)))} ≃ₜ
    {p : ULift.{u} (EuclideanSpace ℝ (Fin 3)) // p.down ≠ 0} where
  toFun p := ⟨p.val,fun h => p.property (ULift.ext h)⟩
  invFun p := ⟨p.val,fun h => p.property (congrArg ULift.down h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem actual_origin_puncture_homeomorph_val
    (p : {p : ULift.{u} (EuclideanSpace ℝ (Fin 3)) //
      p ≠ (ULift.up (0 : EuclideanSpace ℝ (Fin 3)))}) :
    (actual_origin_puncture_homeomorph p).val = p.val := rfl

private theorem actual_generator_push
    {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N]
    (e : M ≃ₗ[ℚ] N) (g : M) (hg : g ≠ 0)
    (hspan : ∀ z : M, ∃ q : ℚ, z = q • g) :
    e g ≠ 0 ∧ ∀ z : N, ∃ q : ℚ, z = q • e g := by
  constructor
  · intro hz
    exact hg (e.injective (hz.trans e.map_zero.symm))
  · intro z
    obtain ⟨q,hq⟩ := hspan (e.symm z)
    refine ⟨q,?_⟩
    calc
      z = e (e.symm z) := (e.apply_symm_apply z).symm
      _ = e (q • g) := congrArg e hq
      _ = q • e g := e.map_smul q g


private abbrev m687_E3 := EuclideanSpace ℝ (Fin 3)
private abbrev m687_X3 := ULift.{u} m687_E3
private def m687_AK (r : ℝ) : Set m687_X3.{u} := {p | r < ‖p.down‖}
private def m687_Ax (x : m687_X3.{u}) : Set m687_X3.{u} := {p | p ≠ x}

private def m687_exterior_inclusion (r : ℝ) (x : m687_X3.{u})
    (hx : ‖x.down‖ ≤ r) : C(↥(m687_AK.{u} r), ↥(m687_Ax x)) where
  toFun y := ⟨y.val, by
    intro heq
    have hy : r < ‖y.val.down‖ := y.property
    rw [heq] at hy
    exact (not_lt_of_ge hx) hy⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private theorem m687_ray_ne_center
    (x y : m687_E3) (s : ℝ) (hy : y ≠ x) (hs : 1 ≤ s) :
    x + s • (y - x) ≠ x := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  intro heq
  have hz : s • (y - x) = 0 := by
    have h := congrArg (fun z : m687_E3 => z - x) heq
    simpa only [add_sub_cancel_left, sub_self] using h
  exact (smul_ne_zero (ne_of_gt hs0) (sub_ne_zero.mpr hy)) hz

/- This is the convex closed-ball ray argument written as its norm inequality:
   if q=x+s(y-x) were in the ball, y=(1-1/s)x+(1/s)q would also be in it. -/
private theorem m687_ray_stays_outside_ball
    (r : ℝ) (x y : m687_E3) (s : ℝ)
    (hx : ‖x‖ ≤ r) (hy : r < ‖y‖) (hs : 1 ≤ s) :
    r < ‖x + s • (y - x)‖ := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsne : s ≠ 0 := ne_of_gt hs0
  let b : ℝ := 1 / s
  have hb0 : 0 ≤ b := div_nonneg zero_le_one hs0.le
  have hb1 : b ≤ 1 := (div_le_one hs0).2 hs
  have ha0 : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  let q : m687_E3 := x + s • (y - x)
  have hcombo : (1 - b) • x + b • q = y := by
    dsimp [q, b]
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel,
      div_mul_cancel₀ _ hsne, one_smul, one_smul,
      ← add_sub_assoc, add_sub_cancel_left]
  by_contra hq
  have hqnorm : ‖q‖ ≤ r := le_of_not_gt hq
  have hynorm : ‖y‖ ≤ r := by
    calc
      ‖y‖ = ‖(1 - b) • x + b • q‖ := congrArg norm hcombo.symm
      _ ≤ ‖(1 - b) • x‖ + ‖b • q‖ := norm_add_le _ _
      _ = (1 - b) * ‖x‖ + b * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
      _ ≤ (1 - b) * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha0) (mul_le_mul_of_nonneg_left hqnorm hb0)
      _ = r := by rw [← add_mul, sub_add_cancel, one_mul]
  exact (not_le_of_gt hy) hynorm

private noncomputable def m687_exterior_puncture_he
    (r : ℝ) (_hr : 0 < r) (x : m687_X3.{u}) (hx : ‖x.down‖ ≤ r) :
    ContinuousMap.HomotopyEquiv (↥(m687_AK.{u} r)) (↥(m687_Ax x)) := by
  let A := ↥(m687_AK.{u} r)
  let B := ↥(m687_Ax x)
  let i : C(A,B) := m687_exterior_inclusion r x hx
  let R : ℝ := r + ‖x.down‖ + 1
  have hne : ∀ y : B, y.val.down ≠ x.down := by
    intro y h
    exact y.property (ULift.ext h)
  have hz : ∀ y : B, 0 < ‖y.val.down - x.down‖ := by
    intro y
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne y))
  let lam : B → ℝ := fun y => max 1 (R / ‖y.val.down - x.down‖)
  have hlam1 : ∀ y : B, 1 ≤ lam y := fun y => le_max_left _ _
  have hY : Continuous (fun y : B => y.val.down) :=
    continuous_uliftDown.comp continuous_subtype_val
  have hlam : Continuous lam :=
    continuous_const.max (continuous_const.div (hY.sub continuous_const).norm
      (fun y => ne_of_gt (hz y)))
  have hReverse : ∀ y : B, r < ‖x.down + lam y • (y.val.down - x.down)‖ := by
    intro y
    have hm : R ≤ lam y * ‖y.val.down - x.down‖ :=
      (div_le_iff₀ (hz y)).1 (le_max_right 1 (R / ‖y.val.down - x.down‖))
    have ht := norm_sub_le (x.down + lam y • (y.val.down - x.down)) x.down
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans (hlam1 y))] at ht
    have hbound := hm.trans ht
    dsimp [R] at hbound
    linarith
  let coeff : unitInterval × B → ℝ :=
    fun ty => 1 - ty.1.val + ty.1.val * lam ty.2
  have hcoeff : ∀ ty : unitInterval × B, 1 ≤ coeff ty := by
    intro ty
    have ht0 : 0 ≤ ty.1.val := ty.1.property.1
    have hm : 0 ≤ ty.1.val * (lam ty.2 - 1) :=
      mul_nonneg ht0 (sub_nonneg.mpr (hlam1 ty.2))
    dsimp [coeff]
    nlinarith
  let H : unitInterval × B → m687_X3.{u} := fun ty =>
    ULift.up (x.down + coeff ty • (ty.2.val.down - x.down))
  have ht : Continuous (fun ty : unitInterval × B => ty.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous coeff :=
    (continuous_const.sub ht).add (ht.mul (hlam.comp continuous_snd))
  have hH : Continuous H :=
    continuous_uliftUp.comp
      (continuous_const.add (hc.smul ((hY.comp continuous_snd).sub continuous_const)))
  have hHp : ∀ ty : unitInterval × B, H ty ∈ m687_Ax x := by
    intro ty heq
    have h := congrArg ULift.down heq
    change x.down + coeff ty • (ty.2.val.down - x.down) = x.down at h
    exact m687_ray_ne_center x.down ty.2.val.down (coeff ty) (hne ty.2) (hcoeff ty) h
  have hH0 : ∀ y : B, H (0,y) = y.val := by
    intro y
    apply ULift.ext
    change x.down + (1 - (0 : ℝ) + (0 : ℝ) * lam y) • (y.val.down - x.down) = y.val.down
    simp only [sub_zero, zero_mul, add_zero, one_smul]
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hJp : ∀ y : B, H (1,y) ∈ m687_AK.{u} r := by
    intro y
    change r < ‖(H (1,y)).down‖
    simpa [H, coeff] using hReverse y
  let j : C(B,A) :=
    { toFun := fun y => ⟨H (1,y), hJp y⟩
      continuous_toFun := (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk hJp }
  have hHa : ∀ ty : unitInterval × A, H (ty.1,i ty.2) ∈ m687_AK.{u} r := by
    intro ty
    change r < ‖x.down + coeff (ty.1,i ty.2) • ((i ty.2).val.down - x.down)‖
    exact m687_ray_stays_outside_ball r x.down (i ty.2).val.down
      (coeff (ty.1,i ty.2)) hx ty.2.property (hcoeff (ty.1,i ty.2))
  let HA : ContinuousMap.Homotopy (ContinuousMap.id A) (j.comp i) :=
    { toFun := fun ty => ⟨H (ty.1,i ty.2),hHa ty⟩
      continuous_toFun :=
        (hH.comp (continuous_fst.prodMk (i.continuous_toFun.comp continuous_snd))).subtype_mk hHa
      map_zero_left := by
        intro a
        apply Subtype.ext
        exact hH0 (i a)
      map_one_left := by
        intro a
        apply Subtype.ext
        rfl }
  let HB : ContinuousMap.Homotopy (ContinuousMap.id B) (i.comp j) :=
    { toFun := fun ty => ⟨H ty,hHp ty⟩
      continuous_toFun := hH.subtype_mk hHp
      map_zero_left := by
        intro y
        apply Subtype.ext
        exact hH0 y
      map_one_left := by
        intro y
        apply Subtype.ext
        rfl }
  exact
    { toFun := i
      invFun := j
      left_inv := ⟨HA.symm⟩
      right_inv := ⟨HB.symm⟩ }

private theorem m687_exterior_puncture_he_forward
    (r : ℝ) (hr : 0 < r) (x : m687_X3.{u}) (hx : ‖x.down‖ ≤ r) :
    (m687_exterior_puncture_he r hr x hx).toFun = m687_exterior_inclusion r x hx := rfl

namespace M687RelativePairComparison

/-- Literal continuous inclusion between the two inherited subtype topologies. -/
private def actualSubsetMap
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    TopCat.of ↥A ⟶ TopCat.of ↥B :=
  TopCat.ofHom
    ⟨fun x : ↥A => (⟨x.1, hAB x.2⟩ : ↥B),
      continuous_subtype_val.subtype_mk (fun x : ↥A => hAB x.2)⟩

/-- The two literal subtype inclusions form the required ambient square. -/
private theorem actualSubsetMap_comp_inclusion
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    actualSubsetMap X A B hAB ≫ actualSubsetInclusion X B =
      actualSubsetInclusion X A := by
  ext x
  rfl

/-- Actual map of the canonical singular pairs: subtype inclusion on the left,
identity of the same ambient singular simplicial set on the right. -/
private def actualSingularPairMap
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    actualSingularPair X A ⟶ actualSingularPair X B :=
  SSetPair.homMk
    (TopCat.toSSet.map (actualSubsetMap X A B hAB))
    (𝟙 (TopCat.toSSet.obj (TopCat.of X))) (by
      change
        TopCat.toSSet.map (actualSubsetMap X A B hAB) ≫
            TopCat.toSSet.map (actualSubsetInclusion X B) =
          TopCat.toSSet.map (actualSubsetInclusion X A) ≫
            𝟙 (TopCat.toSSet.obj (TopCat.of X))
      simp only [← Functor.map_comp, actualSubsetMap_comp_inclusion,
        Category.comp_id])

/-- The actual relative quotient map is internally constructed for every
coefficient object in the explicitly fixed category ModuleCat.{u} ℚ. -/
private theorem actual_pair_map_exists
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (R : ModuleCat.{u} ℚ) :
    ∃ F :
        (actualSingularPair X A).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
          (actualSingularPair X B).chainComplex (C := ModuleCat.{u} ℚ) R,
      (actualSingularPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ F =
        (actualSingularPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) R := by
  let f : actualSingularPair X A ⟶ actualSingularPair X B :=
    actualSingularPairMap X A B hAB
  refine ⟨SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ) f R, ?_⟩
  have hid :
      ((SSetPair.chainComplexFunctorRight (ModuleCat.{u} ℚ)).obj R).map f =
        𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
      (𝟙 (TopCat.toSSet.obj (TopCat.of X))) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hnat :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality f
  change
    ((SSetPair.chainComplexFunctorRight (ModuleCat.{u} ℚ)).obj R).map f ≫
        (actualSingularPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) R =
      (actualSingularPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫
        SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ) f R at hnat
  rw [hid, Category.id_comp] at hnat
  exact hnat.symm

/-!
The map construction above and the LES comparison below are one complete
private fragment. No provider map or desired relative-homology isomorphism is
an input. All homology functors explicitly fix ModuleCat.{u} ℚ. The Mathlib
homologyδ/shortExact API names its category binder A, rather than C.
-/

private abbrev qR : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

private abbrev qChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj qR.{u}

private abbrev qHomology (n : ℕ) :
    ChainComplex (ModuleCat.{u} ℚ) ℕ ⥤ ModuleCat.{u} ℚ :=
  HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n

/--
Actual relative H3 comparison for nested subsets in the SAME ambient space.
Only ambient H3/H2 vanishing and actual H2(A→B) invertibility are assumed.
-/
private theorem actual_relative_h3_comparison_of_ambient_zero
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (hX3 : IsZero ((qHomology.{u} 3).obj ((qChains.{u}).obj (TopCat.of X))))
    (hX2 : IsZero ((qHomology.{u} 2).obj ((qChains.{u}).obj (TopCat.of X))))
    (hH2 : IsIso ((qHomology.{u} 2).map
      ((qChains.{u}).map (actualSubsetMap X A B hAB)))) :
    ∃ F :
        (actualSingularPair X A).chainComplex (C := ModuleCat.{u} ℚ) qR.{u} ⟶
          (actualSingularPair X B).chainComplex (C := ModuleCat.{u} ℚ) qR.{u},
      (actualSingularPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) qR.{u} ≫ F =
        (actualSingularPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) qR.{u} ∧
      IsIso ((qHomology.{u} 3).map F) := by
  let PA : SSetPair.{u} := actualSingularPair X A
  let PB : SSetPair.{u} := actualSingularPair X B
  obtain ⟨F, hFπ⟩ := actual_pair_map_exists X A B hAB qR.{u}
  let φ :
      PA.chainComplexShortComplex (C := ModuleCat.{u} ℚ) qR.{u} ⟶
        PB.chainComplexShortComplex (C := ModuleCat.{u} ℚ) qR.{u} :=
    { τ₁ := (qChains.{u}).map (actualSubsetMap X A B hAB)
      τ₂ := 𝟙 ((qChains.{u}).obj (TopCat.of X))
      τ₃ := F
      comm₁₂ := by
        change
          (qChains.{u}).map (actualSubsetMap X A B hAB) ≫
              (qChains.{u}).map (actualSubsetInclusion X B) =
            (qChains.{u}).map (actualSubsetInclusion X A) ≫
              𝟙 ((qChains.{u}).obj (TopCat.of X))
        rw [Category.comp_id, ← (qChains.{u}).map_comp,
          actualSubsetMap_comp_inclusion X A B hAB]
      comm₂₃ := by
        change
          𝟙 ((qChains.{u}).obj (TopCat.of X)) ≫
              PB.chainComplexπ (C := ModuleCat.{u} ℚ) qR.{u} =
            PA.chainComplexπ (C := ModuleCat.{u} ℚ) qR.{u} ≫ F
        rw [Category.id_comp]
        exact hFπ.symm }
  have hSEA := PA.shortExact_chainComplexShortComplex (A := ModuleCat.{u} ℚ) qR.{u}
  have hSEB := PB.shortExact_chainComplexShortComplex (A := ModuleCat.{u} ℚ) qR.{u}
  let δA := PA.homologyδ (A := ModuleCat.{u} ℚ) qR.{u} 3 2 (by decide)
  let δB := PB.homologyδ (A := ModuleCat.{u} ℚ) qR.{u} 3 2 (by decide)
  have hδA : IsIso δA := by
    exact hSEA.isIso_δ 3 2 (by decide) hX3 hX2
  have hδB : IsIso δB := by
    exact hSEB.isIso_δ 3 2 (by decide) hX3 hX2
  let g := (qHomology.{u} 2).map ((qChains.{u}).map (actualSubsetMap X A B hAB))
  let f3 := (qHomology.{u} 3).map F
  have hNat := HomologicalComplex.HomologySequence.δ_naturality
    (C := ModuleCat.{u} ℚ) φ hSEA hSEB 3 2 (by decide)
  change δA ≫ g = f3 ≫ δB at hNat
  letI : IsIso δA := hδA
  letI : IsIso δB := hδB
  letI : IsIso g := hH2
  have hdecomp : f3 = (δA ≫ g) ≫ inv δB := by
    calc
      f3 = (f3 ≫ δB) ≫ inv δB := by simp [Category.assoc]
      _ = (δA ≫ g) ≫ inv δB :=
        congrArg (fun k => k ≫ inv δB) hNat.symm
  have hFIso : IsIso ((qHomology.{u} 3).map F) := by
    change IsIso f3
    rw [hdecomp]
    infer_instance
  exact ⟨F, hFπ, hFIso⟩

end M687RelativePairComparison

/-- Same M661 generator, closedball relative class, and its local images at
every point of the closed ball, including its boundary. -/
theorem actual_euclidean_ball_relative_h3_local_generators :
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
            Hρ.hom ((hSE.δ 3 2 (by decide)).hom gRelative) = gSphere ∧
            ∀ (r : ℝ), 0 < r →
              let K : Set X := {p : X | ‖p.down‖ ≤ r}
              let AK : Set X := {p : X | r < ‖p.down‖}
              let PK := actualSingularPair X AK
              IsClosed K ∧ IsCompact K ∧
              ∃ FK0 : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Rel,
                PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FK0 = cokernel.π j ∧
                IsIso (HomologicalComplex.homologyMap FK0 3) ∧
                ∃ gK : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                    (C := ModuleCat.{u} ℚ) 3,
                  (HomologicalComplex.homologyMap FK0 3).hom gK = gRelative ∧
                  gK ≠ 0 ∧
                  (∀ z : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                      (C := ModuleCat.{u} ℚ) 3,
                    ∃ q : ℚ, z = q • gK) ∧
                  ∀ (x : X), ‖x.down‖ ≤ r →
                    let Ax : Set X := {p : X | p ≠ x}
                    let Px := actualSingularPair X Ax
                    ∃ FKx : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
                        Px.chainComplex (C := ModuleCat.{u} ℚ) R,
                      PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FKx =
                        Px.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
                      IsIso (HomologicalComplex.homologyMap FKx 3) ∧
                      (HomologicalComplex.homologyMap FKx 3).hom gK ≠ 0 ∧
                      ∀ z : (Px.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                          (C := ModuleCat.{u} ℚ) 3,
                        ∃ q : ℚ, z = q • (HomologicalComplex.homologyMap FKx 3).hom gK
:= by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let A : Set X := {x | x.down ≠ 0}
  let Y : Type u := ULift.{u} ↥(Metric.sphere (0 : E) 1)
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iA : TopCat.of ↥A ⟶ TopCat.of X := actualSubsetInclusion X A
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let CY := C.obj (TopCat.of Y)
  let j : CA ⟶ CX := C.map iA
  let Rel : ChainComplex (ModuleCat.{u} ℚ) ℕ := cokernel j
  let P := actualSingularPair X A
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3.actual_euclidean_relative_h3_generator.{u}
  rcases hParent with ⟨hSE,eta,hEtaPi,hEtaDelta,hX3,hX2,hDelta,rho,hRho,hHRho,
    gSphere,hgSphere,hspanSphere,gPunctured,hImageP,hgP,hspanP,
    gRelative,hImageR,hgRelative,hspanRelative,hSphere⟩
  refine ⟨hSE,eta,hEtaPi,hEtaDelta,hX3,hX2,hDelta,rho,hRho,hHRho,
    gSphere,hgSphere,hspanSphere,gPunctured,hImageP,hgP,hspanP,
    gRelative,hImageR,hgRelative,hspanRelative,hSphere,?_⟩
  intro r hr
  let K : Set X := {p | ‖p.down‖ ≤ r}
  let AK : Set X := {p | r < ‖p.down‖}
  let PK := actualSingularPair X AK
  obtain ⟨hKClosed,hKCompact⟩ := actual_closed_ball_properties.{u} r
  refine ⟨hKClosed,hKCompact,?_⟩
  have hSub0 : AK ⊆ A := by
    intro p hp
    change p.down ≠ 0
    intro hz
    have h : r < ‖p.down‖ := hp
    rw [hz,norm_zero] at h
    exact (not_lt_of_ge hr.le) h
  let x0 : X := ULift.up (0 : E)
  have hx0 : ‖x0.down‖ ≤ r := by
    change ‖(0 : E)‖ ≤ r
    simpa only [norm_zero] using hr.le
  let e0 : ContinuousMap.HomotopyEquiv ↥AK ↥A :=
    (m687_exterior_puncture_he r hr x0 hx0).trans
      actual_origin_puncture_homeomorph.toHomotopyEquiv
  have hForward0 : TopCat.ofHom e0.toFun =
      M687RelativePairComparison.actualSubsetMap X AK A hSub0 := by
    ext p
    rfl
  have hH20 : IsIso (HomologicalComplex.homologyMap
      (C.map (M687RelativePairComparison.actualSubsetMap X AK A hSub0)) 2) := by
    have h := M661Internal.actual_homology_isIso_of_homotopyEquiv.{u} 2 e0
    change IsIso (HomologicalComplex.homologyMap (C.map (TopCat.ofHom e0.toFun)) 2) at h
    rw [hForward0] at h
    exact h
  obtain ⟨FKA,hFKAPi,hFKA3⟩ :=
    M687RelativePairComparison.actual_relative_h3_comparison_of_ambient_zero
      X AK A hSub0 hX3 hX2 hH20
  let FK0 : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Rel := FKA ≫ eta.hom
  have hFK0Pi : PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FK0 = cokernel.π j := by
    calc
      PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FK0 =
          (PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FKA) ≫ eta.hom :=
            (Category.assoc _ _ _).symm
      _ = P.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eta.hom :=
        congrArg (fun k => k ≫ eta.hom) hFKAPi
      _ = cokernel.π j := hEtaPi
  have hFK03 : IsIso (HomologicalComplex.homologyMap FK0 3) := by
    let H3 := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 3
    letI : IsIso (H3.map FKA) := hFKA3
    change IsIso (H3.map (FKA ≫ eta.hom))
    rw [H3.map_comp]
    infer_instance
  letI : IsIso (HomologicalComplex.homologyMap FK0 3) := hFK03
  let eK0 : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
      (C := ModuleCat.{u} ℚ) 3 ≃ₗ[ℚ] Rel.homology (C := ModuleCat.{u} ℚ) 3 :=
    (asIso (HomologicalComplex.homologyMap FK0 3)).toLinearEquiv
  obtain ⟨hgK,hspanK,hImageK⟩ :=
    M661Internal.actual_generator_pull eK0 gRelative hgRelative hspanRelative
  let gK := eK0.symm gRelative
  refine ⟨FK0,hFK0Pi,hFK03,gK,hImageK,hgK,hspanK,?_⟩
  intro x hx
  let Ax : Set X := {p | p ≠ x}
  let Px := actualSingularPair X Ax
  have hSubx : AK ⊆ Ax := by
    intro p hp
    change p ≠ x
    intro heq
    have h : r < ‖p.down‖ := hp
    rw [heq] at h
    exact (not_lt_of_ge hx) h
  let ex : ContinuousMap.HomotopyEquiv ↥AK ↥Ax :=
    m687_exterior_puncture_he r hr x hx
  have hForwardx : TopCat.ofHom ex.toFun =
      M687RelativePairComparison.actualSubsetMap X AK Ax hSubx := by
    ext p
    rfl
  have hH2x : IsIso (HomologicalComplex.homologyMap
      (C.map (M687RelativePairComparison.actualSubsetMap X AK Ax hSubx)) 2) := by
    have h := M661Internal.actual_homology_isIso_of_homotopyEquiv.{u} 2 ex
    change IsIso (HomologicalComplex.homologyMap (C.map (TopCat.ofHom ex.toFun)) 2) at h
    rw [hForwardx] at h
    exact h
  obtain ⟨FKx,hFKxPi,hFKx3⟩ :=
    M687RelativePairComparison.actual_relative_h3_comparison_of_ambient_zero
      X AK Ax hSubx hX3 hX2 hH2x
  letI : IsIso (HomologicalComplex.homologyMap FKx 3) := hFKx3
  let eKx : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
      (C := ModuleCat.{u} ℚ) 3 ≃ₗ[ℚ]
      (Px.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3 :=
    (asIso (HomologicalComplex.homologyMap FKx 3)).toLinearEquiv
  obtain ⟨hImageNZ,hImageSpan⟩ := actual_generator_push eKx gK hgK hspanK
  exact ⟨FKx,hFKxPi,hFKx3,hImageNZ,hImageSpan⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanBallRelativeH3
