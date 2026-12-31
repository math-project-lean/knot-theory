import KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
import KnotHolonomy.ProofExecution20261021.Task0304SupSphereSignedMVZero
import KnotHolonomy.ProofExecution20261021.Task0304IntegralLowDegreeShuffle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

/-!
Authorized source development for ONE Type0 SAME-ball integral Gauss comparison.
The two literal filling chains and their exact circle boundaries are inputs.
The fixed original FIRST/SECOND order and B-minus-A torus cycle are retained.
Native execution waits for every parent strict publication, Root model gate,
registration and resource admission. No original raw-negative-offset identity
or original 03.04 terminal theorem is asserted here.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open HomologicalComplex
open scoped Simplicial Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap (LoopCircle Torus Sphere2)
open KnotHolonomy.ProofExecution20261021.Task0304IntegralLowDegreeShuffle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261021.Task0304SameBallIntegralGaussZero
open KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
  (BallDomain coordinates spatial coordinates_ne_of_ne northFreeMap ballNorthFreeInclusion
    height height_nonneg_of_mem_closedBall height_eq_zero_of_norm_eq_one)
open KnotHolonomy.Topology.SingularLoopClass (pathSimplex)

private abbrev E3 := KnotHolonomy.Unknotting.SphereChart.E3
private abbrev AuxSphere := {x : E3 × ℝ // ‖x‖ = 1}
private def U : Set AuxSphere := {x | -(1 / 2 : ℝ) < x.val.2}
private def V : Set AuxSphere := {x | x.val.2 < (1 / 2 : ℝ)}
private abbrev Overlap := ↥(U ∩ V)
private abbrev R : ModuleCat.{0} ℤ := integerCoefficient.{0}

private theorem norm_normalize (v : E3 × ℝ) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

private def normalizeAux {Y : Type} [TopologicalSpace Y]
    (d : C(Y, E3 × ℝ)) (hd : ∀ y, d y ≠ 0) : C(Y, AuxSphere) where
  toFun y := ⟨‖d y‖⁻¹ • d y, norm_normalize (d y) (hd y)⟩
  continuous_toFun :=
    ((d.continuous.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hd y))).smul
      d.continuous).subtype_mk _

private def ballCoordinates : C(BallDomain, E3 × ℝ) where
  toFun x := (KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates.ballHalfSpaceMap x).val
  continuous_toFun := continuous_subtype_val.comp
    KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates.ballHalfSpaceMap.continuous

private def difference {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain)) :
    C(A × B, E3 × ℝ) :=
  ((ballCoordinates.comp fB).comp (ContinuousMap.snd : C(A × B, B))) -
    ((ballCoordinates.comp fA).comp (ContinuousMap.fst : C(A × B, A)))

private theorem difference_ne_zero {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val) (p : A × B) :
    difference fA fB p ≠ 0 := by
  change coordinates (fB p.2).val - coordinates (fA p.1).val ≠ 0
  apply sub_ne_zero.mpr
  exact coordinates_ne_of_ne (fB p.2).property.2
    (fA p.1).property.2 (hdisjoint p.1 p.2).symm

private def fullDirection {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val) : C(A × B, AuxSphere) :=
  normalizeAux (difference fA fB) (difference_ne_zero fA fB hdisjoint)


private def literalClockLoop : Path (0 : LoopCircle) 0 where
  toContinuousMap := circleClock
  source' := circleClock_zero
  target' := circleClock_one

private theorem literalCircleChain_boundary :
    boundary LoopCircle 0 literalCircleChain = 0 := by
  have hs : literalCircleSimplex = pathSimplex literalClockLoop := rfl
  have h := ConcreteCategory.congr_hom
    (loopChainZ_cycle literalClockLoop) (ULift.up (1 : ℤ))
  simpa only [boundary, literalCircleChain, unitChain, pathChainZ, hs,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

private theorem mapDegree_comp
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (c : Chains X n) :
    mapDegree n (g.comp f) c =
      mapDegree n g (mapDegree n f c) := by
  have hcomp : chainMapZ (g.comp f) = chainMapZ f ≫ chainMapZ g := by
    let F := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      integerCoefficient.{0}
    change F.map (TopCat.ofHom f ≫ TopCat.ofHom g) =
      F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom g)
    exact F.map_comp _ _
  have h := congrArg
    (fun k : chainComplexZ X ⟶ chainComplexZ Z => (k.f n).hom c) hcomp
  simpa only [mapDegree, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private theorem mapDegree_boundary
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (c : Chains X (n + 1)) :
    boundary Y n (mapDegree (n + 1) f c) =
      mapDegree n f (boundary X n c) := by
  simpa only [mapDegree, boundary, ModuleCat.hom_comp,
    LinearMap.comp_apply] using
      ConcreteCategory.congr_hom ((chainMapZ f).comm (n + 1) n) c

@[simp] private theorem mapDegree_id {X : Type} [TopologicalSpace X]
    (n : ℕ) (c : Chains X n) : mapDegree n (ContinuousMap.id X) c = c := by
  simp [mapDegree, chainMapZ]

private def unitMap {M : ModuleCat.{0} ℤ} (c : M) : R ⟶ M :=
  ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ M c).comp
      integerCoefficientLinearEquiv.{0}.toLinearMap)

@[simp] private theorem unitMap_one {M : ModuleCat.{0} ℤ} (c : M) :
    (unitMap c).hom (ULift.up (1 : ℤ)) = c := by
  change (LinearMap.toSpanSingleton ℤ M c)
    (integerCoefficientLinearEquiv.{0} (ULift.up (1 : ℤ))) = c
  rw [integerCoefficientLinearEquiv_one.{0}]
  exact LinearMap.toSpanSingleton_apply_one ℤ M c

private theorem one_ext {M : ModuleCat.{0} ℤ} {f g : R ⟶ M}
    (h : f.hom (ULift.up (1 : ℤ)) =
      g.hom (ULift.up (1 : ℤ))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z⟩ := z
  have hz : (ULift.up z : R) = z • (ULift.up (1 : ℤ) : R) := by
    apply ULift.ext
    simp
  rw [hz, LinearMap.map_smul, LinearMap.map_smul, h]

section DirectionFactors
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
variable (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
variable (alpha : C(LoopCircle, A)) (beta : C(LoopCircle, B))
variable (halpha : ∀ s, ‖(fA (alpha s)).val‖ = 1)
variable (hbeta : ∀ t, ‖(fB (beta t)).val‖ = 1)

private theorem direction_height (p : A × B) :
    (fullDirection fA fB hdisjoint p).val.2 =
      ‖difference fA fB p‖⁻¹ *
        (height (fB p.2).val - height (fA p.1).val) := by
  rfl

include halpha in
private theorem upper_height_nonneg (s : LoopCircle) (b : B) :
    0 ≤ (fullDirection fA fB hdisjoint (alpha s, b)).val.2 := by
  rw [direction_height, height_eq_zero_of_norm_eq_one (halpha s), sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (height_nonneg_of_mem_closedBall (fB b).property.1)

include hbeta in
private theorem lower_height_nonpos (a : A) (t : LoopCircle) :
    (fullDirection fA fB hdisjoint (a, beta t)).val.2 ≤ 0 := by
  rw [direction_height, height_eq_zero_of_norm_eq_one (hbeta t), zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (norm_nonneg _))
    (neg_nonpos.mpr (height_nonneg_of_mem_closedBall (fA a).property.1))

include halpha hbeta in
private theorem boundary_height_zero (s t : LoopCircle) :
    (fullDirection fA fB hdisjoint (alpha s, beta t)).val.2 = 0 := by
  rw [direction_height, height_eq_zero_of_norm_eq_one (hbeta t),
    height_eq_zero_of_norm_eq_one (halpha s), sub_self, mul_zero]

end DirectionFactors

private def upperDirection {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
    (alpha : C(LoopCircle, A)) (halpha : ∀ s, ‖(fA (alpha s)).val‖ = 1) :
    C(LoopCircle × B, ↥U) where
  toFun p := ⟨fullDirection fA fB hdisjoint (alpha p.1, p.2),
    lt_of_lt_of_le (by norm_num : -(1 / 2 : ℝ) < 0)
      (upper_height_nonneg fA fB hdisjoint alpha halpha p.1 p.2)⟩
  continuous_toFun :=
    ((fullDirection fA fB hdisjoint).continuous.comp
      ((alpha.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

private def lowerDirection {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
    (beta : C(LoopCircle, B)) (hbeta : ∀ t, ‖(fB (beta t)).val‖ = 1) :
    C(A × LoopCircle, ↥V) where
  toFun p := ⟨fullDirection fA fB hdisjoint (p.1, beta p.2),
    lt_of_le_of_lt (lower_height_nonpos fA fB hdisjoint beta hbeta p.1 p.2)
      (by norm_num : (0 : ℝ) < 1 / 2)⟩
  continuous_toFun :=
    ((fullDirection fA fB hdisjoint).continuous.comp
      (continuous_fst.prodMk (beta.continuous.comp continuous_snd))).subtype_mk _

private def overlapDirection {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
    (alpha : C(LoopCircle, A)) (beta : C(LoopCircle, B))
    (halpha : ∀ s, ‖(fA (alpha s)).val‖ = 1)
    (hbeta : ∀ t, ‖(fB (beta t)).val‖ = 1) : C(Torus, Overlap) where
  toFun p := ⟨fullDirection fA fB hdisjoint (alpha p.1, beta p.2), by
    change -(1 / 2 : ℝ) <
        (fullDirection fA fB hdisjoint (alpha p.1, beta p.2)).val.2 ∧
      (fullDirection fA fB hdisjoint (alpha p.1, beta p.2)).val.2 < (1 / 2 : ℝ)
    have hh := boundary_height_zero fA fB hdisjoint alpha beta halpha hbeta p.1 p.2
    constructor <;> rw [hh] <;> norm_num⟩
  continuous_toFun :=
    ((fullDirection fA fB hdisjoint).continuous.comp
      ((alpha.continuous.comp continuous_fst).prodMk
        (beta.continuous.comp continuous_snd))).subtype_mk _

private def upperInclusion : C(↥U, AuxSphere) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def lowerInclusion : C(↥V, AuxSphere) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private def overlapUpper : C(Overlap, ↥U) :=
  ⟨fun x => ⟨x.val, x.property.1⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
private def overlapLower : C(Overlap, ↥V) :=
  ⟨fun x => ⟨x.val, x.property.2⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩

private theorem overlap_spatial_norm (x : Overlap) : ‖x.val.val.1‖ = 1 := by
  have hu : -(1 / 2 : ℝ) < x.val.val.2 := x.property.1
  have hv : x.val.val.2 < (1 / 2 : ℝ) := x.property.2
  have hh : ‖x.val.val.2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hm : max ‖x.val.val.1‖ ‖x.val.val.2‖ = 1 := by
    simpa only [Prod.norm_def] using x.val.property
  apply le_antisymm
  · exact le_trans (le_max_left _ _) hm.le
  · by_contra hs
    have hslt : ‖x.val.val.1‖ < 1 := lt_of_not_ge hs
    have hmlt : max ‖x.val.val.1‖ ‖x.val.val.2‖ < 1 :=
      max_lt_iff.mpr ⟨hslt, hh⟩
    linarith

private def overlapProjection : C(Overlap, Sphere2) where
  toFun x := ⟨x.val.val.1,
    mem_sphere_zero_iff_norm.mpr (overlap_spatial_norm x)⟩
  continuous_toFun :=
    (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

section GaussFormula
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
variable (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
variable (alpha : C(LoopCircle, A)) (beta : C(LoopCircle, B))
variable (halpha : ∀ s, ‖(fA (alpha s)).val‖ = 1)
variable (hbeta : ∀ t, ‖(fB (beta t)).val‖ = 1)

private def comparisonGauss : C(Torus, Sphere2) :=
  overlapProjection.comp (overlapDirection fA fB hdisjoint alpha beta halpha hbeta)

private theorem comparisonGauss_formula (s t : LoopCircle) :
    (comparisonGauss fA fB hdisjoint alpha beta halpha hbeta (s, t) : E3) =
      ‖spatial (fB (beta t)).val - spatial (fA (alpha s)).val‖⁻¹ •
        (spatial (fB (beta t)).val - spatial (fA (alpha s)).val) := by
  change ‖(spatial (fB (beta t)).val - spatial (fA (alpha s)).val,
      height (fB (beta t)).val - height (fA (alpha s)).val)‖⁻¹ •
      (spatial (fB (beta t)).val - spatial (fA (alpha s)).val) = _
  rw [height_eq_zero_of_norm_eq_one (hbeta t), height_eq_zero_of_norm_eq_one (halpha s)]
  simp only [sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
end GaussFormula

private abbrev torusUnit : Chains Torus 2 := torus2ChainZ.hom (ULift.up (1 : ℤ))
private abbrev overlapUnit (g0 : C(Torus, Overlap)) : Chains Overlap 2 :=
  mapDegree 2 g0 torusUnit

/-- Only a rank-one representation wrapper around the already proved FIXED
signed-sphere theorem; all three literal element equalities are proved below. -/
private theorem element_signedMV
    (g0 : C(Torus, Overlap)) (zu : Chains ↥U 3) (zv : Chains ↥V 3)
    (c4 : Chains AuxSphere 4)
    (hzu : boundary ↥U 2 zu = -mapDegree 2 overlapUpper (overlapUnit g0))
    (hzv : boundary ↥V 2 zv = mapDegree 2 overlapLower (overlapUnit g0))
    (hfill : mapDegree 3 upperInclusion zu + mapDegree 3 lowerInclusion zv =
      boundary AuxSphere 3 c4) : mappedTorus2ClassZ g0 = 0 := by
  have hzuM : unitMap zu ≫ (chainComplexZ ↥U).d 3 2 =
      -(mappedTorus2CycleZ g0 ≫ (chainComplexZ Overlap).iCycles 2 ≫
        (chainMapZ overlapUpper).f 2) := by
    rw [← Category.assoc, mappedTorus2CycleZ_iCycles]
    apply one_ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_neg, LinearMap.neg_apply]
    rw [unitMap_one (M := (chainComplexZ ↥U).X 3) zu]
    simpa only [boundary, mapDegree, overlapUnit, torusUnit, mappedTorus2ChainZ,
      ModuleCat.hom_comp, LinearMap.comp_apply] using hzu
  have hzvM : unitMap zv ≫ (chainComplexZ ↥V).d 3 2 =
      mappedTorus2CycleZ g0 ≫ (chainComplexZ Overlap).iCycles 2 ≫
        (chainMapZ overlapLower).f 2 := by
    rw [← Category.assoc, mappedTorus2CycleZ_iCycles]
    apply one_ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [unitMap_one (M := (chainComplexZ ↥V).X 3) zv]
    simpa only [boundary, mapDegree, overlapUnit, torusUnit, mappedTorus2ChainZ,
      ModuleCat.hom_comp, LinearMap.comp_apply] using hzv
  have hfillM :
      unitMap zu ≫ (chainMapZ upperInclusion).f 3 +
        unitMap zv ≫ (chainMapZ lowerInclusion).f 3 =
      unitMap c4 ≫ (chainComplexZ AuxSphere).d 4 3 := by
    apply one_ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_add, LinearMap.add_apply]
    rw [unitMap_one (M := (chainComplexZ ↥U).X 3) zu,
      unitMap_one (M := (chainComplexZ ↥V).X 3) zv,
      unitMap_one (M := (chainComplexZ AuxSphere).X 4) c4]
    simpa only [boundary, mapDegree] using hfill
  have hz := KnotHolonomy.ProofExecution20261021.Task0304SupSphereSignedMVZero.actual_supSphere_signedMV_overlap_h2_zero
    (unitMap zu) (unitMap zv) (mappedTorus2CycleZ g0) (unitMap c4) hzuM hzvM hfillM
  exact congrArg (fun k : R ⟶ HnObjectZ 2 Overlap => k.hom (ULift.up (1 : ℤ))) hz

/-- Two actual disjoint maps to the same pole-deleted closed ball, together
with literal integer two-chain fillings of the original circle clocks, force
the SECOND-minus-FIRST spatial Gauss pushforward of the fixed B-minus-A torus
cycle to vanish. No original raw-negative-offset equality is assumed here. -/
theorem sameBall_integral_gauss_zero :
    ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    (fA : C(A, BallDomain)) (fB : C(B, BallDomain))
    (hdisjoint : ∀ a b, (fA a).val ≠ (fB b).val)
    (alpha : C(LoopCircle, A)) (beta : C(LoopCircle, B))
    (halpha : ∀ s, ‖(fA (alpha s)).val‖ = 1)
    (hbeta : ∀ t, ‖(fB (beta t)).val‖ = 1)
    (A2 : Chains A 2) (B2 : Chains B 2)
    (hA : boundary A 1 A2 = mapDegree 1 alpha literalCircleChain)
    (hB : boundary B 1 B2 = mapDegree 1 beta literalCircleChain),
    ∃ G : C(Torus, Sphere2),
      (∀ s t, (G (s,t) : KnotHolonomy.Unknotting.SphereChart.E3) =
        ‖spatial (fB (beta t)).val - spatial (fA (alpha s)).val‖⁻¹ •
          (spatial (fB (beta t)).val - spatial (fA (alpha s)).val)) ∧
      ((HnFunctorZ 2).map (TopCat.ofHom G)).hom torus2ClassZ = 0 := by
  intro A B instA instB fA fB hdisjoint alpha beta halpha hbeta A2 B2 hA hB
  let d := fullDirection fA fB hdisjoint
  let du := upperDirection fA fB hdisjoint alpha halpha
  let dv := lowerDirection fA fB hdisjoint beta hbeta
  let d0 := overlapDirection fA fB hdisjoint alpha beta halpha hbeta
  let zu := mapDegree 3 du (cross12 literalCircleChain B2)
  let zv := mapDegree 3 dv (cross21 A2 literalCircleChain)
  let c4 := mapDegree 4 d (cross22 A2 B2)
  have hduFull : upperInclusion.comp du =
      d.comp (alpha.prodMap (ContinuousMap.id B)) := by
    apply ContinuousMap.ext
    intro p
    rfl
  have hdvFull : lowerInclusion.comp dv =
      d.comp ((ContinuousMap.id A).prodMap beta) := by
    apply ContinuousMap.ext
    intro p
    rfl
  have hduEdge : du.comp ((ContinuousMap.id LoopCircle).prodMap beta) =
      overlapUpper.comp d0 := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    rfl
  have hdvEdge : dv.comp (alpha.prodMap (ContinuousMap.id LoopCircle)) =
      overlapLower.comp d0 := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    rfl
  have h11U := cross11_naturality (ContinuousMap.id LoopCircle) beta
    literalCircleChain literalCircleChain
  simp only [mapDegree_id] at h11U
  have h11V := cross11_naturality alpha (ContinuousMap.id LoopCircle)
    literalCircleChain literalCircleChain
  simp only [mapDegree_id] at h11V
  have hzu : boundary ↥U 2 zu = -mapDegree 2 overlapUpper (overlapUnit d0) := by
    dsimp only [zu]
    rw [mapDegree_boundary, cross12_boundary_of_cycle _ _ literalCircleChain_boundary,
      hB, map_neg, ← h11U, ← mapDegree_comp, hduEdge, mapDegree_comp,
      cross11_circle_eq_torus2ChainZ]
  have hzv : boundary ↥V 2 zv = mapDegree 2 overlapLower (overlapUnit d0) := by
    dsimp only [zv]
    rw [mapDegree_boundary, cross21_boundary_of_cycle _ _ literalCircleChain_boundary,
      hA, ← h11V, ← mapDegree_comp, hdvEdge, mapDegree_comp,
      cross11_circle_eq_torus2ChainZ]
  have h12 := cross12_naturality alpha (ContinuousMap.id B) literalCircleChain B2
  simp only [mapDegree_id] at h12
  have h21 := cross21_naturality (ContinuousMap.id A) beta A2 literalCircleChain
  simp only [mapDegree_id] at h21
  have hfill : mapDegree 3 upperInclusion zu + mapDegree 3 lowerInclusion zv =
      boundary AuxSphere 3 c4 := by
    dsimp only [c4]
    rw [mapDegree_boundary, cross22_boundary, hA, hB, map_add]
    apply congrArg₂ (· + ·)
    · dsimp only [zu]
      rw [← mapDegree_comp, hduFull, mapDegree_comp, h12]
    · dsimp only [zv]
      rw [← mapDegree_comp, hdvFull, mapDegree_comp, h21]
  have hzeroOverlap : mappedTorus2ClassZ d0 = 0 :=
    element_signedMV d0 zu zv c4 hzu hzv hfill
  refine ⟨comparisonGauss fA fB hdisjoint alpha beta halpha hbeta, ?_, ?_⟩
  · exact comparisonGauss_formula fA fB hdisjoint alpha beta halpha hbeta
  · have hcomp :
        (HnFunctorZ 2).map (TopCat.ofHom
          (comparisonGauss fA fB hdisjoint alpha beta halpha hbeta)) =
        (HnFunctorZ 2).map (TopCat.ofHom d0) ≫
          (HnFunctorZ 2).map (TopCat.ofHom overlapProjection) := by
      change (HnFunctorZ 2).map (TopCat.ofHom d0 ≫ TopCat.ofHom overlapProjection) = _
      exact (HnFunctorZ 2).map_comp _ _
    rw [hcomp]
    change ((HnFunctorZ 2).map (TopCat.ofHom overlapProjection)).hom
      (((HnFunctorZ 2).map (TopCat.ofHom d0)).hom torus2ClassZ) = 0
    rw [torus2ClassZ_naturality, hzeroOverlap, map_zero]

end KnotHolonomy.ProofExecution20261021.Task0304SameBallIntegralGaussZero
