import KnotHolonomy.ProofExecution20261018.Task0302SquarePair
import KnotHolonomy.ProofExecution20261018.Task0302PolygonCircle
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! The actual signed boundary of the original square B simplex, compared
with the accepted literal polygon in the same punctured complex plane. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped Simplicial
namespace KnotHolonomy.ProofExecution20261018.Task0302.PolygonBoundary
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology
open SquarePair

/-- The identical centered complex expression used by the actual north-plane map. -/
def squareComplexMap : C(SquareCarrier, ℂ) where
  toFun x := ((((x.1 : ℝ) - 3 / 4 : ℝ) : ℂ) +
    Complex.I * (((x.2 : ℝ) - 1 / 4 : ℝ) : ℂ))
  continuous_toFun := by fun_prop

/-- The original ordered isometry postcomposition, with no changed square model. -/
theorem squareComplexMap_northPlane (x : SquareCarrier) :
    complexNorthEquatorIsometryZ (squareComplexMap x) = squareNorthPlaneMap x := rfl

/-- The actual square point-complement is sent into the actual complex puncture. -/
theorem squareComplexMap_mapsTo_punctures :
    MapsTo squareComplexMap ({squareSamplePoint}ᶜ : Set SquareCarrier)
      ({0}ᶜ : Set ℂ) := by
  intro x hx
  change x ≠ squareSamplePoint at hx
  change squareComplexMap x ≠ 0
  intro hzero
  apply hx
  apply (squareNorthPlaneMap_eq_zero_iff x).mp
  rw [← squareComplexMap_northPlane, hzero, map_zero]

private abbrev SquarePuncture : Type := ({squareSamplePoint}ᶜ : Set SquareCarrier)
private abbrev Csq := chainComplexZ SquarePuncture
private abbrev squareInclusion :=
  singularSubspaceInclusion ({squareSamplePoint}ᶜ : Set SquareCarrier)
private abbrev RelSq := integralRelativeChains ({squareSamplePoint}ᶜ : Set SquareCarrier)
private abbrev SqSequence := integralRelativeChainSequence ({squareSamplePoint}ᶜ : Set SquareCarrier)

private def s0 : SquarePuncture := ⟨(0, 0), by
  change ((0, 0) : SquareCarrier) ≠ squareSamplePoint
  intro h
  have hh := congrArg (fun x : SquareCarrier => (x.1 : ℝ)) h
  norm_num [squareSamplePoint] at hh⟩

private def s1 : SquarePuncture := ⟨(1, 0), by
  change ((1, 0) : SquareCarrier) ≠ squareSamplePoint
  intro h
  have hh := congrArg (fun x : SquareCarrier => (x.1 : ℝ)) h
  norm_num [squareSamplePoint] at hh⟩

private def s2 : SquarePuncture := ⟨(1, 1), by
  change ((1, 1) : SquareCarrier) ≠ squareSamplePoint
  intro h
  have hh := congrArg (fun x : SquareCarrier => (x.1 : ℝ)) h
  norm_num [squareSamplePoint] at hh⟩

private def a : Path s0 s1 where
  toFun t := ⟨(t, 0), by
    change (t, (0 : unitInterval)) ≠ squareSamplePoint
    intro h
    have hh := congrArg (fun x : SquareCarrier => (x.2 : ℝ)) h
    norm_num [squareSamplePoint] at hh⟩
  continuous_toFun := by
    apply (continuous_induced_rng
      (f := (Subtype.val : SquarePuncture → SquareCarrier))).2
    change Continuous (fun t : unitInterval => (t, (0 : unitInterval)))
    exact continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

private def b : Path s1 s2 where
  toFun t := ⟨(1, t), by
    change ((1 : unitInterval), t) ≠ squareSamplePoint
    intro h
    have hh := congrArg (fun x : SquareCarrier => (x.1 : ℝ)) h
    norm_num [squareSamplePoint] at hh⟩
  continuous_toFun := by
    apply (continuous_induced_rng
      (f := (Subtype.val : SquarePuncture → SquareCarrier))).2
    change Continuous (fun t : unitInterval => ((1 : unitInterval), t))
    exact continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

private def d : Path s0 s2 where
  toFun t := ⟨(t, t), by
    change (t, t) ≠ squareSamplePoint
    intro h
    have hx := congrArg (fun x : SquareCarrier => (x.1 : ℝ)) h
    have hy := congrArg (fun x : SquareCarrier => (x.2 : ℝ)) h
    norm_num [squareSamplePoint] at hx hy
    linarith⟩
  continuous_toFun := by
    apply (continuous_induced_rng
      (f := (Subtype.val : SquarePuncture → SquareCarrier))).2
    change Continuous (fun t : unitInterval => (t, t))
    exact continuous_id.prodMk continuous_id
  source' := rfl
  target' := rfl

private abbrev c := d.symm
private def squarePolygon : Path s0 s0 := a.trans (b.trans c)
private def signedBoundary : integerCoefficient.{0} ⟶ Csq.X 1 :=
  pathChainZ b - pathChainZ d + pathChainZ a

private theorem face_zero :
    (singularSet SquareCarrier).δ 0 squareSimplexB =
      pathSimplex (b.map squareInclusion.continuous) := by
  rw [squareSimplexB, singularSimplex_face, pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro q
  change triangleSquareB (faceMap 0 q) = (1, oneSimplexHomeomorph q)
  exact triangleSquareB_face_zero q

private theorem face_one :
    (singularSet SquareCarrier).δ 1 squareSimplexB =
      pathSimplex (d.map squareInclusion.continuous) := by
  rw [squareSimplexB, singularSimplex_face, pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro q
  change triangleSquareB (faceMap 1 q) = (oneSimplexHomeomorph q, oneSimplexHomeomorph q)
  exact triangleSquareB_face_one q

private theorem face_two :
    (singularSet SquareCarrier).δ 2 squareSimplexB =
      pathSimplex (a.map squareInclusion.continuous) := by
  rw [squareSimplexB, singularSimplex_face, pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro q
  change triangleSquareB (faceMap 2 q) = (oneSimplexHomeomorph q, 0)
  exact triangleSquareB_face_two q

private theorem squareBoundary_inclusion :
    signedBoundary ≫ (chainMapZ squareInclusion).f 1 =
      (singularSet SquareCarrier).ιChainComplex squareSimplexB ≫
        (chainComplexZ SquareCarrier).d 2 1 := by
  have hfaces :
      (singularSet SquareCarrier).ιChainComplex squareSimplexB ≫
          (chainComplexZ SquareCarrier).d 2 1 =
        pathChainZ (b.map squareInclusion.continuous) -
          pathChainZ (d.map squareInclusion.continuous) +
          pathChainZ (a.map squareInclusion.continuous) := by
    rw [SSet.ιChainComplex_d]
    simp [Fin.sum_univ_succ, face_zero, face_one, face_two, pathChainZ,
      sub_eq_add_neg, add_assoc]
  simp only [signedBoundary, Preadditive.add_comp, Preadditive.sub_comp, pathChainZ_map]
  exact hfaces.symm

private theorem signedBoundary_cycle : signedBoundary ≫ Csq.d 1 0 = 0 := by
  simp only [signedBoundary, Preadditive.add_comp, Preadditive.sub_comp, pathChainZ_boundary]
  abel

private def signedCycle : integerCoefficient.{0} ⟶ Csq.cycles 1 :=
  Csq.liftCycles signedBoundary 0 (by simp) signedBoundary_cycle

private def T {x y z : SquarePuncture} (γ : Path x y) (δ : Path y z) :
    integerCoefficient.{0} ⟶ Csq.X 2 :=
  (singularSet SquarePuncture).ιChainComplex (concatenationSimplex γ δ)

/-- Only the actual three edges, the reverse diagonal contraction, and a constant cap. -/
private def squareFilling : integerCoefficient.{0} ⟶ Csq.X 2 :=
  T a (b.trans c) + T b c - T d c -
    (singularSet SquarePuncture).ιChainComplex (constantSimplex 2 s0) +
    homotopyPrismZ (Path.Homotopy.reflTransSymm d).symm

private theorem squareFilling_boundary :
    squareFilling ≫ Csq.d 2 1 = signedBoundary - pathChainZ squarePolygon := by
  have hrefl : pathChainZ (Path.refl s0) =
      (singularSet SquarePuncture).ιChainComplex (constantSimplex 1 s0) := rfl
  simp only [squareFilling, T, Preadditive.add_comp, Preadditive.sub_comp,
    concatenationSimplex_boundaryZ, constantSimplex_boundaryZ,
    homotopyPrismZ_boundary, hrefl]
  dsimp only [signedBoundary, squarePolygon, c]
  abel

private theorem signedClass_eq_squarePolygon :
    signedCycle ≫ Csq.homologyπ 1 = loopClassMapZ squarePolygon := by
  have hw : squareFilling ≫ Csq.toCycles 2 1 = signedCycle - loopCycleZ squarePolygon := by
    apply (cancel_mono (Csq.iCycles 1)).1
    simpa only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.sub_comp,
      signedCycle, HomologicalComplex.liftCycles_i, loopCycleZ_iCycles]
      using squareFilling_boundary
  have hz : (signedCycle - loopCycleZ squarePolygon) ≫ Csq.homologyπ 1 = 0 := by
    rw [← hw, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  simpa only [Preadditive.sub_comp, loopClassMapZ, sub_eq_zero] using hz

private theorem squareConnecting_eq_squarePolygon :
    integralRelativeConnecting 1 ({squareSamplePoint}ᶜ : Set SquareCarrier)
      squareTriangleBRelativeClass = loopClassZ squarePolygon := by
  let x₂ : integerCoefficient.{0} ⟶ (chainComplexZ SquareCarrier).X 2 :=
    (singularSet SquareCarrier).ιChainComplex squareSimplexB
  let x₃ : integerCoefficient.{0} ⟶ RelSq.X 2 := x₂ ≫ SqSequence.g.f 2
  have hi : squareTriangleBRelativeCycle ≫ RelSq.iCycles 2 = x₃ := by
    simp only [SquarePair.squareTriangleBRelativeCycle, HomologicalComplex.liftCycles_i]
    change x₂ ≫ SqSequence.g.f 2 = x₃
    rfl
  have hx₃ : x₃ ≫ RelSq.d 2 1 = 0 := by
    rw [← hi, Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hx₁ : signedBoundary ≫ SqSequence.f.f 1 =
      x₂ ≫ (chainComplexZ SquareCarrier).d 2 1 := by
    change signedBoundary ≫ (chainMapZ squareInclusion).f 1 = _
    exact squareBoundary_inclusion
  have hδ := (integralRelativeChainSequence_shortExact
    ({squareSamplePoint}ᶜ : Set SquareCarrier)).δ_eq 2 1 (by simp)
      x₃ hx₃ x₂ rfl signedBoundary hx₁ 0 (by simp)
  have hcycle : RelSq.liftCycles x₃ 1 (by simp) hx₃ = squareTriangleBRelativeCycle := by
    apply (cancel_mono (RelSq.iCycles 2)).1
    simp only [HomologicalComplex.liftCycles_i, hi]
  have hδ' : squareTriangleBRelativeCycle ≫ RelSq.homologyπ 2 ≫
      (integralRelativeChainSequence_shortExact
        ({squareSamplePoint}ᶜ : Set SquareCarrier)).δ 2 1 (by simp) =
        signedCycle ≫ Csq.homologyπ 1 := by
    change RelSq.liftCycles x₃ 1 (by simp) hx₃ ≫ RelSq.homologyπ 2 ≫
        (integralRelativeChainSequence_shortExact
          ({squareSamplePoint}ᶜ : Set SquareCarrier)).δ 2 1 (by simp) =
        signedCycle ≫ Csq.homologyπ 1 at hδ
    simpa only [hcycle] using hδ
  rw [signedClass_eq_squarePolygon] at hδ'
  change ((squareTriangleBRelativeCycle ≫ RelSq.homologyπ 2 ≫
    (integralRelativeChainSequence_shortExact
      ({squareSamplePoint}ᶜ : Set SquareCarrier)).δ 2 1 (by simp)).hom
    (ULift.up (1 : ℤ))) = _
  exact congrArg (fun f : integerCoefficient.{0} ⟶ H1ZObject SquarePuncture =>
    f.hom (ULift.up (1 : ℤ))) hδ'

private def squarePunctureMap : C(SquarePuncture, PolygonCircle.PuncturedComplex) :=
  singularPairRestriction squareComplexMap squareComplexMap_mapsTo_punctures

private def affineComplexPath (z w : ℂ) : Path z w where
  toFun t := (1 - (t : ℝ)) • z + (t : ℝ) • w
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem mapped_a (t : unitInterval) :
    (squarePunctureMap (a t) : ℂ) = affineComplexPath PolygonCircle.v0 PolygonCircle.v1 t := by
  apply Complex.ext <;>
    norm_num [squarePunctureMap, singularPairRestriction, squareComplexMap, a,
      affineComplexPath, PolygonCircle.v0, PolygonCircle.v1, RCLike.smul_re,
      RCLike.smul_im] <;> ring

private theorem mapped_b (t : unitInterval) :
    (squarePunctureMap (b t) : ℂ) = affineComplexPath PolygonCircle.v1 PolygonCircle.v2 t := by
  apply Complex.ext <;>
    norm_num [squarePunctureMap, singularPairRestriction, squareComplexMap, b,
      affineComplexPath, PolygonCircle.v1, PolygonCircle.v2, RCLike.smul_re,
      RCLike.smul_im] <;> ring

private theorem mapped_c (t : unitInterval) :
    (squarePunctureMap (c t) : ℂ) = affineComplexPath PolygonCircle.v2 PolygonCircle.v0 t := by
  apply Complex.ext <;>
    norm_num [squarePunctureMap, singularPairRestriction, squareComplexMap, c, d, Path.symm,
      affineComplexPath, PolygonCircle.v2, PolygonCircle.v0, RCLike.smul_re,
      RCLike.smul_im, unitInterval.coe_symm_eq] <;> ring

private theorem trans_map_pointwise {u v w : SquarePuncture} {x y z : ℂ}
    (α : Path u v) (β : Path v w) (γ : Path x y) (δ : Path y z)
    (hα : ∀ t, (squarePunctureMap (α t) : ℂ) = γ t)
    (hβ : ∀ t, (squarePunctureMap (β t) : ℂ) = δ t) :
    ∀ t, (squarePunctureMap ((α.trans β) t) : ℂ) = (γ.trans δ) t := by
  intro t
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · simpa only [Path.trans_apply, dif_pos ht] using
      hα ⟨2 * (t : ℝ), by constructor <;> nlinarith [t.property.1, t.property.2]⟩
  · simpa only [Path.trans_apply, dif_neg ht] using
      hβ ⟨2 * (t : ℝ) - 1, by constructor <;> nlinarith [t.property.1, t.property.2]⟩

private theorem mappedPolygon_apply (t : unitInterval) :
    squarePunctureMap (squarePolygon t) = PolygonCircle.polygonPuncturedLoop t := by
  apply Subtype.ext
  have hp := trans_map_pointwise a (b.trans c)
    (affineComplexPath PolygonCircle.v0 PolygonCircle.v1)
    ((affineComplexPath PolygonCircle.v1 PolygonCircle.v2).trans
      (affineComplexPath PolygonCircle.v2 PolygonCircle.v0)) mapped_a
    (trans_map_pointwise b c (affineComplexPath PolygonCircle.v1 PolygonCircle.v2)
      (affineComplexPath PolygonCircle.v2 PolygonCircle.v0) mapped_b mapped_c) t
  have hraw : (affineComplexPath PolygonCircle.v0 PolygonCircle.v1).trans
      ((affineComplexPath PolygonCircle.v1 PolygonCircle.v2).trans
        (affineComplexPath PolygonCircle.v2 PolygonCircle.v0)) = PolygonCircle.polygonLoop := rfl
  rw [hraw] at hp
  exact hp

private theorem mappedPolygon_simplex :
    pathSimplex (squarePolygon.map squarePunctureMap.continuous) =
      pathSimplex PolygonCircle.polygonPuncturedLoop := by
  unfold pathSimplex
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro q
  exact mappedPolygon_apply (oneSimplexHomeomorph q)

private theorem mappedPolygon_chain :
    pathChainZ squarePolygon ≫ (chainMapZ squarePunctureMap).f 1 =
      pathChainZ PolygonCircle.polygonPuncturedLoop := by
  rw [pathChainZ_map]
  simp only [pathChainZ, mappedPolygon_simplex]

/-- Actual b-d+a coefficient-one boundary in the complex puncture, from the original square. -/
def actualBoundaryChain : integerCoefficient.{0} ⟶
    (chainComplexZ PolygonCircle.PuncturedComplex).X 1 :=
  signedBoundary ≫ (chainMapZ squarePunctureMap).f 1

/-- The mapped literal W=T(a,b*c)+T(b,c)-T(d,c)-C+Q, with c=d.symm. -/
def actualBoundaryFilling : integerCoefficient.{0} ⟶
    (chainComplexZ PolygonCircle.PuncturedComplex).X 2 :=
  squareFilling ≫ (chainMapZ squarePunctureMap).f 2

/-- Actual signed B boundary minus the accepted literal polygon is an actual two-boundary. -/
theorem actualBoundary_sub_polygon_eq_boundary :
    actualBoundaryChain - pathChainZ PolygonCircle.polygonPuncturedLoop =
      actualBoundaryFilling ≫ (chainComplexZ PolygonCircle.PuncturedComplex).d 2 1 := by
  calc
    _ = (signedBoundary - pathChainZ squarePolygon) ≫ (chainMapZ squarePunctureMap).f 1 := by
      rw [Preadditive.sub_comp, mappedPolygon_chain]
      rfl
    _ = (squareFilling ≫ Csq.d 2 1) ≫ (chainMapZ squarePunctureMap).f 1 := by
      rw [squareFilling_boundary]
    _ = _ := by
      dsimp only [actualBoundaryFilling]
      rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc]

private theorem mappedPolygon_class :
    integralSingularHomologyMap 1 squarePunctureMap (loopClassZ squarePolygon) =
      loopClassZ PolygonCircle.polygonPuncturedLoop := by
  have hcy : loopCycleZ (squarePolygon.map squarePunctureMap.continuous) =
      loopCycleZ PolygonCircle.polygonPuncturedLoop := by
    apply (cancel_mono ((chainComplexZ PolygonCircle.PuncturedComplex).iCycles 1)).1
    simp only [loopCycleZ_iCycles, pathChainZ, mappedPolygon_simplex]
  change ((HnFunctorZ 1).map (TopCat.ofHom squarePunctureMap)).hom
    (loopClassZ squarePolygon) = _
  rw [loopClassZ_map]
  simp only [loopClassZ, loopClassMapZ, hcy]

/-- The original square B relative class, under the actual centered pair map, has
exactly the literal polygon as its actual relative connecting image. -/
theorem squareTriangleBRelativeClass_connecting_eq_polygon :
    integralRelativeConnecting 1 ({0}ᶜ : Set ℂ)
      (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
        squareTriangleBRelativeClass) = loopClassZ PolygonCircle.polygonPuncturedLoop := by
  have hnat := congrArg
    (fun f : integralRelativeHomology 2 ({squareSamplePoint}ᶜ : Set SquareCarrier) →ₗ[ℤ]
        integralSingularHomology 1 PolygonCircle.PuncturedComplex =>
      f squareTriangleBRelativeClass)
    (integralRelativeConnecting_natural 1 squareComplexMap squareComplexMap_mapsTo_punctures)
  change integralSingularHomologyMap 1 squarePunctureMap
      (integralRelativeConnecting 1 ({squareSamplePoint}ᶜ : Set SquareCarrier)
        squareTriangleBRelativeClass) = _ at hnat
  rw [squareConnecting_eq_squarePolygon] at hnat
  exact hnat.symm.trans mappedPolygon_class

#check squareComplexMap
#check squareComplexMap_northPlane
#check squareComplexMap_mapsTo_punctures
#check actualBoundaryChain
#check actualBoundaryFilling
#check actualBoundary_sub_polygon_eq_boundary
#check squareTriangleBRelativeClass_connecting_eq_polygon
#print axioms squareComplexMap
#print axioms squareComplexMap_northPlane
#print axioms squareComplexMap_mapsTo_punctures
#print axioms actualBoundaryChain
#print axioms actualBoundaryFilling
#print axioms actualBoundary_sub_polygon_eq_boundary
#print axioms squareTriangleBRelativeClass_connecting_eq_polygon

#print squareFilling_boundary
#print squareTriangleBRelativeClass_connecting_eq_polygon

end KnotHolonomy.ProofExecution20261018.Task0302.PolygonBoundary
