import KnotHolonomy.ProofExecution20261018.Task0302ReferenceGraphCarrierDeformation
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation

/-!
# Zero H₂ map for the actual reference-carrier pair Gauss map

The domain is the literal configuration space of two distinct points of the
actual compact Bowl-and-closed-slit carrier. The reference embedding is the
already constructed actual inverse-Bowl/graph carrier at parameters (1,1).
The explicit graph contraction followed by vertical flattening supplies
genuine Gauss homotopies on this fixed configuration space. Every difference
is nonzero by the actual carrier injections, including the planar endpoint.

At that endpoint the Gauss map misses the original fixed north pole. Actual
relative exactness and the original sphere global-to-local isomorphism then
give zero for the entire integral H₂ map. No original canonical00 comparison,
normal-framing identification, or numerical diagonal conclusion is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ReferenceCarrierGaussZero

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open DifferentialGeometry.Topology
open BowlVerticalFlattening ReferenceCarrierDeformation ReferenceGraphCarrierDeformation

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The literal ordered configuration space; the difference uses second minus first. -/
abbrev DistinctPair :=
  {q : ReferenceCarrier m hm × ReferenceCarrier m hm // q.1 ≠ q.2}

private def mapDifference (F : C(ReferenceCarrier m hm, R3))
    (q : DistinctPair m hm) : E3 := r3ToE3 (F q.val.2 - F q.val.1)

private theorem mapDifference_continuous (F : C(ReferenceCarrier m hm, R3)) :
    Continuous (mapDifference m hm F) :=
  continuous_r3ToE3.comp
    ((F.continuous.comp (continuous_snd.comp continuous_subtype_val)).sub
      (F.continuous.comp (continuous_fst.comp continuous_subtype_val)))

private theorem mapDifference_ne_zero (F : C(ReferenceCarrier m hm, R3))
    (hF : Injective F) (q : DistinctPair m hm) : mapDifference m hm F q ≠ 0 := by
  apply (r3ToE3_sub_ne_zero_iff _ _).2
  intro he
  exact q.property (hF he).symm

private def gaussOfMap (F : C(ReferenceCarrier m hm, R3)) (hF : Injective F) :
    C(DistinctPair m hm, Sphere2) :=
  normalizeToSphere2 (mapDifference m hm F) (mapDifference_continuous m hm F)
    (mapDifference_ne_zero m hm F hF)

private def familyDifference (F : C(unitInterval × ReferenceCarrier m hm, R3))
    (q : unitInterval × DistinctPair m hm) : E3 :=
  r3ToE3 (F (q.1, q.2.val.2) - F (q.1, q.2.val.1))

private theorem familyDifference_continuous
    (F : C(unitInterval × ReferenceCarrier m hm, R3)) :
    Continuous (familyDifference m hm F) :=
  continuous_r3ToE3.comp
    ((F.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).sub
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))))

private theorem familyDifference_ne_zero
    (F : C(unitInterval × ReferenceCarrier m hm, R3))
    (hF : ∀ t, Injective (fun p => F (t, p)))
    (q : unitInterval × DistinctPair m hm) : familyDifference m hm F q ≠ 0 := by
  apply (r3ToE3_sub_ne_zero_iff _ _).2
  intro he
  exact q.2.property (hF q.1 he).symm

private def gaussHomotopyOfFamily
    (F : C(unitInterval × ReferenceCarrier m hm, R3))
    (hF : ∀ t, Injective (fun p => F (t, p)))
    (f g : C(ReferenceCarrier m hm, R3)) (hf : Injective f) (hg : Injective g)
    (hzero : ∀ p, F (0, p) = f p) (hone : ∀ p, F (1, p) = g p) :
    (gaussOfMap m hm f hf).Homotopy (gaussOfMap m hm g hg) where
  toContinuousMap := normalizeToSphere2 (familyDifference m hm F)
    (familyDifference_continuous m hm F) (familyDifference_ne_zero m hm F hF)
  map_zero_left q := by
    apply Subtype.ext
    change ‖familyDifference m hm F (0, q)‖⁻¹ • familyDifference m hm F (0, q) =
      ‖mapDifference m hm f q‖⁻¹ • mapDifference m hm f q
    have he : familyDifference m hm F (0, q) = mapDifference m hm f q := by
      unfold familyDifference mapDifference
      rw [hzero, hzero]
    rw [he]
  map_one_left q := by
    apply Subtype.ext
    change ‖familyDifference m hm F (1, q)‖⁻¹ • familyDifference m hm F (1, q) =
      ‖mapDifference m hm g q‖⁻¹ • mapDifference m hm g q
    have he : familyDifference m hm F (1, q) = mapDifference m hm g q := by
      unfold familyDifference mapDifference
      rw [hone, hone]
    rw [he]

/-- The actual whole inverse-Bowl/graph carrier, with its fixed original domain. -/
def referenceEmbedding : C(ReferenceCarrier m hm, R3) :=
  ⟨fun p => graphCarrierMove m hm 1 1 (p : R3),
    (graphCarrierMove_joint_continuous m hm).comp
      ((continuous_const : Continuous (fun _ : ReferenceCarrier m hm => ((1 : ℝ), (1 : ℝ)))).prodMk
        continuous_id)⟩

theorem referenceEmbedding_injective : Injective (referenceEmbedding m hm) := by
  intro p q he
  exact Subtype.ext (graphCarrierMove_injOn m hm 1 1 (by norm_num)
    p.property q.property he)

/-- The original literal carrier inclusion. -/
def inclusionEmbedding : C(ReferenceCarrier m hm, R3) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem inclusionEmbedding_injective : Injective (inclusionEmbedding m hm) :=
  Subtype.val_injective

/-- The actual planar endpoint, including scale-zero injectivity on the whole carrier. -/
def planarEmbedding : C(ReferenceCarrier m hm, R3) :=
  ⟨fun p => verticalScale 0 (p : R3),
    (verticalScale_referenceCarrier_joint_continuous m hm).comp
      ((continuous_const : Continuous (fun _ : ReferenceCarrier m hm => (0 : ℝ))).prodMk
        continuous_id)⟩

theorem planarEmbedding_injective : Injective (planarEmbedding m hm) := by
  intro p q he
  exact Subtype.ext (verticalScale_injOn_referenceCarrier m hm 0 p.property q.property he)

def referenceGauss : C(DistinctPair m hm, Sphere2) :=
  gaussOfMap m hm (referenceEmbedding m hm) (referenceEmbedding_injective m hm)

def inclusionGauss : C(DistinctPair m hm, Sphere2) :=
  gaussOfMap m hm (inclusionEmbedding m hm) (inclusionEmbedding_injective m hm)

def planarGauss : C(DistinctPair m hm, Sphere2) :=
  gaussOfMap m hm (planarEmbedding m hm) (planarEmbedding_injective m hm)

/-- Exact actual normalization with the fixed second-minus-first convention. -/
theorem referenceGauss_apply (q : DistinctPair m hm) :
    (referenceGauss m hm q : E3) =
      let d := r3ToE3 (graphCarrierMove m hm 1 1 (q.val.2 : R3) -
        graphCarrierMove m hm 1 1 (q.val.1 : R3))
      ‖d‖⁻¹ • d := rfl

private def graphContraction : C(unitInterval × ReferenceCarrier m hm, R3) :=
  ⟨fun q => graphCarrierMove m hm (1 - (q.1 : ℝ)) (1 - (q.1 : ℝ)) (q.2 : R3),
    graphCarrier_contract_joint_continuous m hm⟩

/-- The actual graph/inverse-Bowl contraction induces a genuine configuration-space Gauss homotopy. -/
def referenceToInclusionHomotopy :
    (referenceGauss m hm).Homotopy (inclusionGauss m hm) :=
  gaussHomotopyOfFamily m hm (graphContraction m hm)
    (graphCarrier_contract_injective m hm)
    (referenceEmbedding m hm) (inclusionEmbedding m hm)
    (referenceEmbedding_injective m hm) (inclusionEmbedding_injective m hm)
    (by intro p; change graphCarrierMove m hm (1 - (0 : ℝ)) (1 - (0 : ℝ)) (p : R3) = _
        simp only [sub_zero]; rfl)
    (by intro p; change graphCarrierMove m hm (1 - (1 : ℝ)) (1 - (1 : ℝ)) (p : R3) = (p : R3)
        simpa only [sub_self] using graphCarrierMove_zero_zero m hm p)

private def verticalContraction : C(unitInterval × ReferenceCarrier m hm, R3) :=
  ⟨fun q => verticalScale (1 - (q.1 : ℝ)) (q.2 : R3),
    (verticalScale_referenceCarrier_joint_continuous m hm).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

private theorem verticalContraction_injective (t : unitInterval) :
    Injective (fun p => verticalContraction m hm (t, p)) := by
  intro p q he
  exact Subtype.ext (verticalScale_injOn_referenceCarrier m hm _ p.property q.property he)

/-- The actual vertical flattening keeps distinct pairs distinct, also at the planar endpoint. -/
def inclusionToPlanarHomotopy :
    (inclusionGauss m hm).Homotopy (planarGauss m hm) :=
  gaussHomotopyOfFamily m hm (verticalContraction m hm)
    (verticalContraction_injective m hm)
    (inclusionEmbedding m hm) (planarEmbedding m hm)
    (inclusionEmbedding_injective m hm) (planarEmbedding_injective m hm)
    (by intro p; change verticalScale (1 - (0 : ℝ)) (p : R3) = (p : R3)
        simpa only [sub_zero] using verticalScale_one (p : R3))
    (by intro p; change verticalScale (1 - (1 : ℝ)) (p : R3) = verticalScale 0 (p : R3)
        rw [sub_self])

def referenceToPlanarHomotopy :
    (referenceGauss m hm).Homotopy (planarGauss m hm) :=
  (referenceToInclusionHomotopy m hm).trans (inclusionToPlanarHomotopy m hm)

theorem planarGauss_height_zero (q : DistinctPair m hm) : (planarGauss m hm q : E3) 2 = 0 := by
  change ‖mapDifference m hm (planarEmbedding m hm) q‖⁻¹ *
    mapDifference m hm (planarEmbedding m hm) q 2 = 0
  have hd : mapDifference m hm (planarEmbedding m hm) q 2 = 0 := by
    change (0 : ℝ) * (q.val.2 : R3) 2 - 0 * (q.val.1 : R3) 2 = 0
    simp only [zero_mul, sub_self]
  rw [hd, mul_zero]

/-- Avoidance of the original fixed sphere north pole is derived from the literal planar height. -/
theorem planarGauss_mem_northComplement (q : DistinctPair m hm) :
    planarGauss m hm q ∈ NorthComplementZ := by
  change planarGauss m hm q ≠ standardNorthPoleZ
  intro he
  have hc := congrArg (fun p : Sphere2 => (p : E3) 2) he
  rw [planarGauss_height_zero m hm q] at hc
  norm_num [standardNorthPoleZ, EuclideanSpace.basisFun_apply] at hc

/-- Actual north-complement factorization and relative exactness kill the entire planar H₂ map. -/
theorem planarGauss_h2_eq_zero : integralSingularHomologyMap 2 (planarGauss m hm) = 0 := by
  let fA : C(DistinctPair m hm, NorthComplementZ) :=
    ⟨fun q => ⟨planarGauss m hm q, planarGauss_mem_northComplement m hm q⟩,
      (planarGauss m hm).continuous.subtype_mk (planarGauss_mem_northComplement m hm)⟩
  have hfac : (singularSubspaceInclusion NorthComplementZ).comp fA = planarGauss m hm := rfl
  apply LinearMap.ext
  intro c
  change integralSingularHomologyMap 2 (planarGauss m hm) c = 0
  apply sphereNorthGlobalToLocalZ.injective
  rw [sphereNorthGlobalToLocalZ_apply, map_zero]
  have hmap : integralSingularHomologyMap 2 (planarGauss m hm) c =
      integralSingularHomologyMap 2 (singularSubspaceInclusion NorthComplementZ)
        (integralSingularHomologyMap 2 fA c) := by
    have he := LinearMap.congr_fun
      (integralSingularHomologyMap_comp 2 fA (singularSubspaceInclusion NorthComplementZ)) c
    rw [hfac] at he
    simpa only [LinearMap.comp_apply] using he
  rw [hmap]
  exact (integralRelative_exact_absolute 2 NorthComplementZ).apply_apply_eq_zero _

/-- The actual reference-pair Gauss map induces the zero integral H₂ map.
All noncollision input was produced internally by the literal carrier deformation. -/
theorem referenceGauss_h2_eq_zero : integralSingularHomologyMap 2 (referenceGauss m hm) = 0 := by
  calc
    integralSingularHomologyMap 2 (referenceGauss m hm) =
        integralSingularHomologyMap 2 (planarGauss m hm) :=
      integralSingularHomologyMap_homotopic 2 ⟨referenceToPlanarHomotopy m hm⟩
    _ = 0 := planarGauss_h2_eq_zero m hm

end KnotHolonomy.ProofExecution20261018.Task0302.ReferenceCarrierGaussZero
