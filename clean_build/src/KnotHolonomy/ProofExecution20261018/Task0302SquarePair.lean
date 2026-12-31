import KnotHolonomy.ProofExecution20261018.Task0302TorusRelativeTriangle
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-! The actual closed square, its unique lift of the original torus sample,
and its actual maps of point-complement pairs. The original B parametrization
is lifted to the square relative complex and maps to the accepted torus B
relative class. No full B simplex is placed in one torus chart. No positive
generator, local +1, degree, four Gauss values, or full Contract is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped Simplicial
namespace KnotHolonomy.ProofExecution20261018.Task0302.SquarePair
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open TargetLinkingGaussMap (LoopCircle Torus)
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology
open TorusTranslation
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The actual original closed-square domain, with its two ordered subtype clocks. -/
abbrev SquareCarrier := unitInterval × unitInterval

/-- The actual pair of interval subtypes, before the original quotient clocks. -/
def squareSamplePoint : SquareCarrier :=
  (⟨3 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩)

private theorem clock_eq_real_of_mem_Icc (q r : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : (q : LoopCircle) = (r : LoopCircle)) : q = r := by
  by_cases hqone : q < 1
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨hq.1, by simpa using hqone⟩ ⟨hr.1.le, by simpa using hr.2⟩).mp h
  · have hqeq : q = 1 := le_antisymm hq.2 (le_of_not_gt hqone)
    have hz : (0 : LoopCircle) = (r : LoopCircle) := by
      simpa only [hqeq, AddCircle.coe_period] using h
    have hzreal : (0 : ℝ) = r :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
        (by norm_num) ⟨hr.1.le, by simpa using hr.2⟩).mp hz
    linarith [hr.1]

/-- The original torus square has exactly this one sample preimage in the
actual closed square, including all original boundary points. -/
theorem torusSquare_eq_sample_iff (x : SquareCarrier) :
    torusSquare x = torusSamplePoint ↔ x = squareSamplePoint := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (((x.1 : ℝ)) : LoopCircle) = ((3 / 4 : ℝ) : LoopCircle) at hx
    change (((x.2 : ℝ)) : LoopCircle) = ((1 / 4 : ℝ) : LoopCircle) at hy
    apply Prod.ext
    · apply Subtype.ext
      exact clock_eq_real_of_mem_Icc (x.1 : ℝ) (3 / 4) x.1.property (by norm_num) hx
    · apply Subtype.ext
      exact clock_eq_real_of_mem_Icc (x.2 : ℝ) (1 / 4) x.2.property (by norm_num) hy
  · rintro rfl
    rfl

/-- The actual set preimage is the singleton of those exact interval subtypes. -/
theorem torusSquare_preimage_sample :
    torusSquare ⁻¹' ({torusSamplePoint} : Set Torus) = {squareSamplePoint} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, torusSquare_eq_sample_iff]

/-- The original quotient square is an actual map of the punctured pairs. -/
theorem torusSquare_mapsTo_punctures :
    MapsTo torusSquare ({squareSamplePoint}ᶜ : Set SquareCarrier)
      ({torusSamplePoint}ᶜ : Set Torus) := by
  intro x hx
  change x ≠ squareSamplePoint at hx
  change torusSquare x ≠ torusSamplePoint
  exact fun h => hx ((torusSquare_eq_sample_iff x).mp h)

/-- The literal centered complex coordinates, carried by the original ordered
complex-to-north-equator real linear isometry. -/
def squareNorthPlaneMap : C(SquareCarrier, NorthEquatorPlaneZ) where
  toFun x := complexNorthEquatorIsometryZ
    ((((x.1 : ℝ) - 3 / 4 : ℝ) : ℂ) + Complex.I * (((x.2 : ℝ) - 1 / 4 : ℝ) : ℂ))
  continuous_toFun := complexNorthEquatorIsometryZ.continuous.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))))

/-- The original north-plane vector vanishes precisely at the actual square sample. -/
theorem squareNorthPlaneMap_eq_zero_iff (x : SquareCarrier) :
    squareNorthPlaneMap x = 0 ↔ x = squareSamplePoint := by
  constructor
  · intro h
    change complexNorthEquatorIsometryZ
      ((((x.1 : ℝ) - 3 / 4 : ℝ) : ℂ) + Complex.I * (((x.2 : ℝ) - 1 / 4 : ℝ) : ℂ)) = 0 at h
    have hz : ((((x.1 : ℝ) - 3 / 4 : ℝ) : ℂ) +
        Complex.I * (((x.2 : ℝ) - 1 / 4 : ℝ) : ℂ)) = 0 :=
      complexNorthEquatorIsometryZ.injective (by simpa only [map_zero] using h)
    have hre : (x.1 : ℝ) - 3 / 4 = 0 := by simpa using congrArg Complex.re hz
    have him : (x.2 : ℝ) - 1 / 4 = 0 := by simpa using congrArg Complex.im hz
    apply Prod.ext
    · apply Subtype.ext
      change (x.1 : ℝ) = (3 / 4 : ℝ)
      exact sub_eq_zero.mp hre
    · apply Subtype.ext
      change (x.2 : ℝ) = (1 / 4 : ℝ)
      exact sub_eq_zero.mp him
  · rintro rfl
    simp [squareNorthPlaneMap, squareSamplePoint]

/-- The literal centered map is an actual map to the original punctured north plane. -/
theorem squareNorthPlaneMap_mapsTo_punctures :
    MapsTo squareNorthPlaneMap ({squareSamplePoint}ᶜ : Set SquareCarrier)
      ({0}ᶜ : Set NorthEquatorPlaneZ) := by
  intro x hx
  change x ≠ squareSamplePoint at hx
  change squareNorthPlaneMap x ≠ 0
  exact fun h => hx ((squareNorthPlaneMap_eq_zero_iff x).mp h)

/-- The same original B continuous parametrization, now in its actual square carrier. -/
def squareSimplexB : integralSingularSimplex 2 SquareCarrier := singularSimplex triangleSquareB

/-- The quotient square sends that actual square simplex to the original torus
simplex B with exactly the same simplex parameter and coefficient convention. -/
theorem squareSimplexB_torusSquare_map :
    integralSingularSimplexMap 2 torusSquare squareSimplexB = torusSimplexB := by
  apply (integralSingularSimplexEquiv 2 Torus).injective
  rw [integralSingularSimplexMap_apply]
  simp only [squareSimplexB, torusSimplexB, integralSingularSimplexEquiv,
    singularSimplex, Equiv.apply_symm_apply]

private abbrev squareComplement : Set SquareCarrier := {squareSamplePoint}ᶜ
private abbrev relativeSquare := integralRelativeChains squareComplement
private abbrev projectSquare : integralSingularChains SquareCarrier ⟶ relativeSquare :=
  (integralRelativeChainSequence squareComplement).g
private abbrev relativeTorus := integralRelativeChains ({torusSamplePoint}ᶜ : Set Torus)
private abbrev projectTorus : integralSingularChains Torus ⟶ relativeTorus :=
  (integralRelativeChainSequence ({torusSamplePoint}ᶜ : Set Torus)).g

private theorem squareSimplexProjection_eq_zero (n : ℕ)
    (σ : integralSingularSimplex n SquareCarrier)
    (hσ : Set.range (integralSingularSimplexEquiv n SquareCarrier σ) ⊆ squareComplement) :
    (singularSet SquareCarrier).ιChainComplex σ ≫ projectSquare.f n = 0 := by
  let σA := integralSingularSimplexRestriction n squareComplement σ hσ
  have hfac :
      (singularSet squareComplement).ιChainComplex σA ≫
          (integralSingularChainMap (singularSubspaceInclusion squareComplement)).f n =
        (singularSet SquareCarrier).ιChainComplex σ := by
    calc
      _ = (singularSet SquareCarrier).ιChainComplex
          (integralSingularSimplexMap n (singularSubspaceInclusion squareComplement) σA) := by
        exact SSet.ι_chainComplexMap_f
          (TopCat.toSSet.obj (TopCat.of squareComplement))
          (TopCat.toSSet.obj (TopCat.of SquareCarrier))
          (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion squareComplement)))
          integralSingularCoefficients σA
      _ = _ := congrArg
        (fun τ : integralSingularSimplex n SquareCarrier =>
          (singularSet SquareCarrier).ιChainComplex (R := integralSingularCoefficients) τ)
        (integralSingularSimplexRestriction_inclusion n squareComplement σ hσ)
  have hzero :
      (integralSingularChainMap (singularSubspaceInclusion squareComplement)).f n ≫
          projectSquare.f n = 0 := by
    change (integralSingularChainMap (singularSubspaceInclusion squareComplement)).f n ≫
      (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion squareComplement))).f n = 0
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun k : integralSingularChains squareComplement ⟶ relativeSquare => k.f n)
        (cokernel.condition (integralSingularChainMap
          (singularSubspaceInclusion squareComplement)))
  rw [← hfac, Category.assoc, hzero, comp_zero]

private theorem squareB_face_range_in_complement (i : Fin 3) :
    Set.range (integralSingularSimplexEquiv 1 SquareCarrier
      ((singularSet SquareCarrier).δ i squareSimplexB)) ⊆ squareComplement := by
  have heq : integralSingularSimplexEquiv 1 SquareCarrier
      ((singularSet SquareCarrier).δ i squareSimplexB) = triangleSquareB.comp (faceMap i) := by
    rw [squareSimplexB, singularSimplex_face]
    simp only [integralSingularSimplexEquiv, singularSimplex, Equiv.apply_symm_apply]
  rw [heq]
  rintro _ ⟨z, rfl⟩
  change triangleSquareB (faceMap i z) ≠ squareSamplePoint
  intro hz
  apply torusSamplePoint_not_mem_triangleB_face_range i
  refine ⟨z, ?_⟩
  change torusSquare (triangleSquareB (faceMap i z)) = torusSamplePoint
  rw [hz]
  exact (torusSquare_eq_sample_iff squareSamplePoint).mpr rfl

private theorem squareBFaceProjection_eq_zero (i : Fin 3) :
    (singularSet SquareCarrier).ιChainComplex ((singularSet SquareCarrier).δ i squareSimplexB) ≫
        projectSquare.f 1 = 0 :=
  squareSimplexProjection_eq_zero 1 _ (squareB_face_range_in_complement i)

private theorem squareBProjection_boundary :
    ((singularSet SquareCarrier).ιChainComplex squareSimplexB ≫ projectSquare.f 2) ≫
        relativeSquare.d 2 1 = 0 := by
  erw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
    squareBFaceProjection_eq_zero, smul_zero, Finset.sum_const_zero]

/-- The actual coefficient-one B projection is a relative cycle in the square. -/
theorem squareSimplexB_relativeProjection_isCycle :
    (integralRelativeChains ({squareSamplePoint}ᶜ : Set SquareCarrier)).d 2 1
      (((integralRelativeChainSequence ({squareSamplePoint}ᶜ : Set SquareCarrier)).g.f 2)
        (integralSimplexChain 2 squareSimplexB)) = 0 := by
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ relativeSquare.X 1 => f.hom (ULift.up (1 : ℤ)))
    squareBProjection_boundary

/-- Actual kernel lift in the square pair, retaining the original B parameter. -/
def squareTriangleBRelativeCycle : integerCoefficient.{0} ⟶ relativeSquare.cycles 2 :=
  relativeSquare.liftCycles
    ((singularSet SquareCarrier).ιChainComplex squareSimplexB ≫ projectSquare.f 2)
    1 (by simp) squareBProjection_boundary

/-- The actual coefficient-one relative B class in the square; no positive sign is assigned. -/
def squareTriangleBRelativeClass :
    integralRelativeHomology 2 ({squareSamplePoint}ᶜ : Set SquareCarrier) :=
  (squareTriangleBRelativeCycle ≫ relativeSquare.homologyπ 2).hom (ULift.up (1 : ℤ))

/-- The actual pair map carries the same parametrized square B relative class
to the already accepted torus B relative class. -/
theorem torusSquare_relativeHomologyMap_squareTriangleBRelativeClass :
    integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures
      squareTriangleBRelativeClass = TorusRelativeTriangle.triangleBRelativeClass := by
  let F : relativeSquare ⟶ relativeTorus :=
    integralRelativeChainMap torusSquare torusSquare_mapsTo_punctures
  have hproject : projectSquare.f 2 ≫ F.f 2 =
      (integralSingularChainMap torusSquare).f 2 ≫ projectTorus.f 2 := by
    simpa only [integralRelativeSequenceMap, HomologicalComplex.comp_f] using congrArg
      (fun h : integralSingularChains SquareCarrier ⟶ relativeTorus => h.f 2)
      (integralRelativeSequenceMap torusSquare torusSquare_mapsTo_punctures).comm₂₃.symm
  have hsimplex :
      (singularSet SquareCarrier).ιChainComplex squareSimplexB ≫
        (integralSingularChainMap torusSquare).f 2 =
      (singularSet Torus).ιChainComplex torusSimplexB := by
    calc
      _ = (singularSet Torus).ιChainComplex
          (integralSingularSimplexMap 2 torusSquare squareSimplexB) := by
        exact SSet.ι_chainComplexMap_f
          (TopCat.toSSet.obj (TopCat.of SquareCarrier)) (TopCat.toSSet.obj (TopCat.of Torus))
          (TopCat.toSSet.map (TopCat.ofHom torusSquare)) integralSingularCoefficients squareSimplexB
      _ = _ := congrArg
        (fun σ : integralSingularSimplex 2 Torus =>
          (singularSet Torus).ιChainComplex (R := integralSingularCoefficients) σ)
        squareSimplexB_torusSquare_map
  have hcycle : squareTriangleBRelativeCycle ≫ HomologicalComplex.cyclesMap F 2 =
      TorusRelativeTriangle.triangleBRelativeCycle := by
    apply (cancel_mono (relativeTorus.iCycles 2)).1
    calc
      (squareTriangleBRelativeCycle ≫ HomologicalComplex.cyclesMap F 2) ≫ relativeTorus.iCycles 2 =
          ((singularSet SquareCarrier).ιChainComplex squareSimplexB ≫ projectSquare.f 2) ≫ F.f 2 := by
        erw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
        simp only [squareTriangleBRelativeCycle, HomologicalComplex.liftCycles_i]
      _ = (singularSet Torus).ιChainComplex torusSimplexB ≫ projectTorus.f 2 := by
        erw [Category.assoc, hproject, ← Category.assoc, hsimplex]
      _ = TorusRelativeTriangle.triangleBRelativeCycle ≫ relativeTorus.iCycles 2 := by
        simp only [TorusRelativeTriangle.triangleBRelativeCycle, HomologicalComplex.liftCycles_i]
  have hclass :
      (squareTriangleBRelativeCycle ≫ relativeSquare.homologyπ 2) ≫
          HomologicalComplex.homologyMap F 2 =
        TorusRelativeTriangle.triangleBRelativeCycle ≫ relativeTorus.homologyπ 2 := by
    erw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hcycle]
  change ((squareTriangleBRelativeCycle ≫ relativeSquare.homologyπ 2) ≫
      HomologicalComplex.homologyMap F 2).hom (ULift.up (1 : ℤ)) =
    (TorusRelativeTriangle.triangleBRelativeCycle ≫ relativeTorus.homologyπ 2).hom (ULift.up (1 : ℤ))
  exact congrArg
    (fun h : integerCoefficient.{0} ⟶ relativeTorus.homology 2 => h.hom (ULift.up (1 : ℤ))) hclass

#check SquareCarrier
#check squareSamplePoint
#check torusSquare_eq_sample_iff
#check torusSquare_preimage_sample
#check torusSquare_mapsTo_punctures
#check squareNorthPlaneMap
#check squareNorthPlaneMap_eq_zero_iff
#check squareNorthPlaneMap_mapsTo_punctures
#check squareSimplexB
#check squareSimplexB_torusSquare_map
#check squareSimplexB_relativeProjection_isCycle
#check squareTriangleBRelativeCycle
#check squareTriangleBRelativeClass
#check torusSquare_relativeHomologyMap_squareTriangleBRelativeClass
#print axioms SquareCarrier
#print axioms squareSamplePoint
#print axioms torusSquare_eq_sample_iff
#print axioms torusSquare_preimage_sample
#print axioms torusSquare_mapsTo_punctures
#print axioms squareNorthPlaneMap
#print axioms squareNorthPlaneMap_eq_zero_iff
#print axioms squareNorthPlaneMap_mapsTo_punctures
#print axioms squareSimplexB
#print axioms squareSimplexB_torusSquare_map
#print axioms squareSimplexB_relativeProjection_isCycle
#print axioms squareTriangleBRelativeCycle
#print axioms squareTriangleBRelativeClass
#print axioms torusSquare_relativeHomologyMap_squareTriangleBRelativeClass
#print squareNorthPlaneMap_eq_zero_iff
#print torusSquare_relativeHomologyMap_squareTriangleBRelativeClass
end KnotHolonomy.ProofExecution20261018.Task0302.SquarePair
