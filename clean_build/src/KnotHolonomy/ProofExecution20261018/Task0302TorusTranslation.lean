import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle

/-! Translations of the two original period-one clocks are explicitly homotopic
to the identity. Their action preserves the original literal B-minus-A class.
The chosen translated diagonal point is in the strict interior of the original
triangle B and avoids triangle A and all original B faces. No local +1,
fundamental orientation, global fiber count, degree, or full Contract is proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory Convexity
namespace KnotHolonomy.ProofExecution20261018.Task0302.TorusTranslation
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (LoopCircle Torus)
open KnotHolonomy.Topology.SingularLoopClass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Continuous addition on the two original quotient clocks, in their order. -/
def torusTranslation (a b : ℝ) : C(Torus, Torus) where
  toFun q := (q.1 + (a : LoopCircle), q.2 + (b : LoopCircle))
  continuous_toFun :=
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

/-- The literal straight real-clock path, followed by each original quotient,
gives an explicit identity-to-translation homotopy. -/
def torusTranslationHomotopy (a b : ℝ) :
    (ContinuousMap.id Torus).Homotopy (torusTranslation a b) where
  toFun q := (q.2.1 + (((q.1 : ℝ) * a : ℝ) : LoopCircle),
    q.2.2 + (((q.1 : ℝ) * b : ℝ) : LoopCircle))
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × Torus => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun q : unitInterval × Torus =>
        (((q.1 : ℝ) * a : ℝ) : LoopCircle)) :=
      continuous_quotient_mk'.comp (ht.mul continuous_const)
    have hb : Continuous (fun q : unitInterval × Torus =>
        (((q.1 : ℝ) * b : ℝ) : LoopCircle)) :=
      continuous_quotient_mk'.comp (ht.mul continuous_const)
    exact ((continuous_fst.comp continuous_snd).add ha).prodMk
      ((continuous_snd.comp continuous_snd).add hb)
  map_zero_left q := by
    apply Prod.ext <;> simp [AddCircle.coe_zero]
  map_one_left q := by
    apply Prod.ext <;> simp [torusTranslation]

/-- The pushforward of the exact original coefficient-one literal B-minus-A
class is invariant. No fundamental-class or orientation calibration is used. -/
theorem torus2ClassZ_translation (a b : ℝ) :
    ((HnFunctorZ 2).map (TopCat.ofHom (torusTranslation a b))).hom torus2ClassZ =
      torus2ClassZ := by
  have hmap : (HnFunctorZ 2).map (TopCat.ofHom (torusTranslation a b)) =
      𝟙 (HnObjectZ 2 Torus) :=
    (Hn_map_eq_of_homotopy 2 (torusTranslationHomotopy a b)).symm.trans
      ((HnFunctorZ 2).map_id (TopCat.of Torus))
  rw [hmap]
  rfl

/-- Every continuous postcomposition preserves the same mapped literal class
when both original source clocks are translated. -/
theorem mappedTorus2ClassZ_translation {X : Type} [TopologicalSpace X]
    (f : C(Torus, X)) (a b : ℝ) :
    mappedTorus2ClassZ (f.comp (torusTranslation a b)) = mappedTorus2ClassZ f := by
  have hmap := Hn_map_eq_of_homotopy 2
    ((ContinuousMap.Homotopy.refl f).comp (torusTranslationHomotopy a b))
  rw [ContinuousMap.comp_id] at hmap
  rw [← torus2ClassZ_naturality (f.comp (torusTranslation a b)),
    ← torus2ClassZ_naturality f, ← hmap]

/-- The fixed quotient point with its original ordered real lifts. -/
def torusSamplePoint : Torus := (((3 / 4 : ℝ) : LoopCircle), ((1 / 4 : ℝ) : LoopCircle))

/-- Any original pair of real clock lifts can be moved to the fixed sample
using a literal translation, without choosing a new quotient orientation. -/
theorem torusTranslation_lifts_to_sample (s t : ℝ) :
    torusTranslation (3 / 4 - s) (1 / 4 - t) ((s : LoopCircle), (t : LoopCircle)) =
      torusSamplePoint := by
  apply Prod.ext
  · change (s : LoopCircle) + ((3 / 4 - s : ℝ) : LoopCircle) =
      ((3 / 4 : ℝ) : LoopCircle)
    rw [← AddCircle.coe_add]
    congr 1 <;> ring
  · change (t : LoopCircle) + ((1 / 4 - t : ℝ) : LoopCircle) =
      ((1 / 4 : ℝ) : LoopCircle)
    rw [← AddCircle.coe_add]
    congr 1 <;> ring
/-- A concrete translation moves the midpoint of the original diagonal to
strict square coordinates 0 < t < s < 1 for the original triangle B. -/
theorem diagonal_midpoint_translation_into_triangleB :
    torusTranslation (1 / 4) (-1 / 4)
      (((1 / 2 : ℝ) : LoopCircle), ((1 / 2 : ℝ) : LoopCircle)) = torusSamplePoint ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 := by
  constructor
  · apply Prod.ext
    · change ((1 / 2 : ℝ) : LoopCircle) + ((1 / 4 : ℝ) : LoopCircle) =
        ((3 / 4 : ℝ) : LoopCircle)
      rw [← AddCircle.coe_add]
      congr 1 <;> norm_num
    · change ((1 / 2 : ℝ) : LoopCircle) + ((-1 / 4 : ℝ) : LoopCircle) =
        ((1 / 4 : ℝ) : LoopCircle)
      rw [← AddCircle.coe_add]
      congr 1 <;> norm_num
  · norm_num

private theorem clock_eq_real_of_mem_Icc (q r : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : (q : LoopCircle) = (r : LoopCircle)) : q = r := by
  by_cases hqone : q < 1
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨hq.1, by simpa using hqone⟩
      ⟨hr.1.le, by simpa using hr.2⟩).mp h
  · have hqeq : q = 1 := le_antisymm hq.2 (le_of_not_gt hqone)
    have hz : (0 : LoopCircle) = (r : LoopCircle) := by
      simpa only [hqeq, AddCircle.coe_period] using h
    have hzreal : (0 : ℝ) = r :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
        (by norm_num) ⟨hr.1.le, by simpa using hr.2⟩).mp hz
    linarith [hr.1]

/-- The actual continuous simplex map used in torusSimplexA misses the sample;
this uses the original A inequality weight2 <= weight1 + weight2. -/
theorem torusSamplePoint_not_mem_triangleA_range :
    torusSamplePoint ∉ Set.range (torusSquare.comp triangleSquareA) := by
  rintro ⟨z, hz⟩
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  change ((z.weights 2 : ℝ) : LoopCircle) = ((3 / 4 : ℝ) : LoopCircle) at hx
  change ((z.weights 1 + z.weights 2 : ℝ) : LoopCircle) =
    ((1 / 4 : ℝ) : LoopCircle) at hy
  have hxreal := clock_eq_real_of_mem_Icc (z.weights 2) (3 / 4)
    ⟨z.weights_nonneg 2, z.weights_apply_le_one 2⟩ (by norm_num) hx
  have hyreal := clock_eq_real_of_mem_Icc (z.weights 1 + z.weights 2) (1 / 4)
    (triangleSquareA z).2.property (by norm_num) hy
  linarith [z.weights_nonneg 1]

/-- Each of the three original B-face maps misses the fixed sample point. -/
theorem torusSamplePoint_not_mem_triangleB_face_range (i : Fin 3) :
    torusSamplePoint ∉ Set.range ((torusSquare.comp triangleSquareB).comp (faceMap i)) := by
  rintro ⟨z, hz⟩
  fin_cases i
  · change torusSquare (triangleSquareB (faceMap (0 : Fin 3) z)) = torusSamplePoint at hz
    rw [triangleSquareB_face_zero] at hz
    have hx := congrArg Prod.fst hz
    change ((1 : ℝ) : LoopCircle) = ((3 / 4 : ℝ) : LoopCircle) at hx
    have hxreal := clock_eq_real_of_mem_Icc 1 (3 / 4) (by norm_num) (by norm_num) hx
    norm_num at hxreal
  · change torusSquare (triangleSquareB (faceMap (1 : Fin 3) z)) = torusSamplePoint at hz
    rw [triangleSquareB_face_one] at hz
    have hxy : ((3 / 4 : ℝ) : LoopCircle) = ((1 / 4 : ℝ) : LoopCircle) :=
      (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    have hxyreal := clock_eq_real_of_mem_Icc (3 / 4) (1 / 4)
      (by norm_num) (by norm_num) hxy
    norm_num at hxyreal
  · change torusSquare (triangleSquareB (faceMap (2 : Fin 3) z)) = torusSamplePoint at hz
    rw [triangleSquareB_face_two] at hz
    have hy := congrArg Prod.snd hz
    change ((0 : ℝ) : LoopCircle) = ((1 / 4 : ℝ) : LoopCircle) at hy
    have hyreal := clock_eq_real_of_mem_Icc 0 (1 / 4) (by norm_num) (by norm_num) hy
    norm_num at hyreal

/-- Positive barycentric coordinates in the actual original triangle domain. -/
def triangleBInteriorWitness : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 4 : ℝ), 1 / 2, 1 / 4]
  nonneg := by
    intro i
    fin_cases i <;> norm_num
  total := by
    norm_num [Finsupp.sum_fintype, Fin.sum_univ_three]

/-- The original B simplex takes this positive-weight point to the sample. -/
theorem triangleBInteriorWitness_image_and_positive :
    (torusSquare.comp triangleSquareB) triangleBInteriorWitness = torusSamplePoint ∧
      ∀ i : Fin 3, 0 < triangleBInteriorWitness.weights i := by
  constructor
  · change
      (((triangleBInteriorWitness.weights 1 + triangleBInteriorWitness.weights 2 : ℝ) : LoopCircle),
       ((triangleBInteriorWitness.weights 2 : ℝ) : LoopCircle)) = torusSamplePoint
    norm_num [triangleBInteriorWitness, torusSamplePoint]
  · intro i
    fin_cases i <;> norm_num [triangleBInteriorWitness]

#check torusTranslation
#check torusTranslationHomotopy
#check torus2ClassZ_translation
#check mappedTorus2ClassZ_translation
#check torusSamplePoint
#check torusTranslation_lifts_to_sample
#check diagonal_midpoint_translation_into_triangleB
#check torusSamplePoint_not_mem_triangleA_range
#check torusSamplePoint_not_mem_triangleB_face_range
#check triangleBInteriorWitness
#check triangleBInteriorWitness_image_and_positive
#print axioms torusTranslation
#print axioms torusTranslationHomotopy
#print axioms torus2ClassZ_translation
#print axioms mappedTorus2ClassZ_translation
#print axioms torusSamplePoint
#print axioms torusTranslation_lifts_to_sample
#print axioms diagonal_midpoint_translation_into_triangleB
#print axioms torusSamplePoint_not_mem_triangleA_range
#print axioms torusSamplePoint_not_mem_triangleB_face_range
#print axioms triangleBInteriorWitness
#print axioms triangleBInteriorWitness_image_and_positive
#print torusTranslationHomotopy
#print torus2ClassZ_translation
#print mappedTorus2ClassZ_translation
end KnotHolonomy.ProofExecution20261018.Task0302.TorusTranslation
