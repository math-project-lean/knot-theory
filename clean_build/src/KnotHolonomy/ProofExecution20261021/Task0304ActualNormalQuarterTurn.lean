import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic

/-!
SOURCE ONLY: this assigned draft has not been run in Lean or a printer.

For the SAME chosen manifold structure, immersion i, ambient reference e and
positive surface atlas C, construct the actual induced orientation of the actual
M319 ambient normal planes. The ambient quarter-turn is intrinsic rightAngleRotation
composed with the actual orthogonal projection. M327 supplies actual local ON frames;
one fixed sign on a smaller neighborhood yields positive ON frames. Their actual
rankOne formula proves operator continuity without a continuously chosen global frame.

This generic contract contains no complex coordinate c. A later original-packet
consumer MUST retain its SAME arbitrary c/w/P and prove the sign(det c) bridge
between c-positive meridians and this intrinsic normal rotation. Replacing c/P by
a positive isometric specialization needs an actual witness/packet transport proof.
No such bridge, global frame, coherent circle action, exact polar germ, tube, W,
Gauss/core result, or 03.06 conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function Module
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry SurfaceLocalGeometry

/-!
M332 private algebra fragment, source-only static draft.
No native/printer execution or kernel credit. All declarations are private.
The orientation below is only a foundational algebra input; the actual original-data
consumer must construct it from its SAME positive tangent atlas and ambient orientation.
-/


open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Task0304QuarterTurnAlgebraDraft


variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (N : Submodule ℝ E) [Fact (finrank ℝ N = 2)]

-- Rank two supplies finite dimensionality, completeness and the actual orthogonal
-- projection instance. None is an additional projection-existence premise.
attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private def ambientQuarterTurn (o : Orientation ℝ N (Fin 2)) : E →L[ℝ] E :=
  N.subtypeL ∘L
    (o.rightAngleRotation.toLinearIsometry.toContinuousLinearMap ∘L
      N.orthogonalProjectionOnto)

private theorem ambientQuarterTurn_apply (o : Orientation ℝ N (Fin 2)) (x : E) :
    ambientQuarterTurn N o x =
      (o.rightAngleRotation (N.orthogonalProjectionOnto x) : E) := rfl

private theorem ambientQuarterTurn_coe (o : Orientation ℝ N (Fin 2)) (x : N) :
    ambientQuarterTurn N o (x : E) = (o.rightAngleRotation x : E) := by
  rw [ambientQuarterTurn_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem positiveBasis_area (o : Orientation ℝ N (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = o) :
    o.areaForm (b 0) (b 1) = 1 := by
  rw [o.areaForm_to_volumeForm, o.volumeForm_robust b hb]
  have hvec : ![b 0, b 1] = (fun i => b.toBasis i) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact b.toBasis.det_self

private theorem quarterTurn_basis_zero (o : Orientation ℝ N (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 0) = b 1 := by
  have harea := positiveBasis_area N o b hb
  apply b.repr.injective
  ext i
  simp only [b.repr_apply_apply]
  fin_cases i
  · rw [o.inner_rightAngleRotation_right]
    simp [b.inner_eq_ite]
  · rw [real_inner_comm, o.inner_rightAngleRotation_left]
    change o.areaForm (b 0) (b 1) = ⟪b 1,b 1⟫_ℝ
    exact harea.trans (b.inner_eq_one 1).symm

private theorem quarterTurn_basis_one (o : Orientation ℝ N (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 1) = -b 0 := by
  rw [← quarterTurn_basis_zero N o b hb,
    o.rightAngleRotation_rightAngleRotation]

private theorem quarterTurn_apply_eq (o : Orientation ℝ N (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = o) (x : N) :
    o.rightAngleRotation x =
      ⟪b 0, x⟫ • b 1 - ⟪b 1, x⟫ • b 0 := by
  have hx : x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr' x).symm
  calc
    o.rightAngleRotation x =
        o.rightAngleRotation (⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1) :=
      congrArg o.rightAngleRotation hx
    _ = ⟪b 0, x⟫ • b 1 - ⟪b 1, x⟫ • b 0 := by
      rw [map_add, map_smul, map_smul, quarterTurn_basis_zero N o b hb,
        quarterTurn_basis_one N o b hb]
      simp only [smul_neg, sub_eq_add_neg]

private theorem ambientQuarterTurn_eq_rankOne (o : Orientation ℝ N (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = o) :
    ambientQuarterTurn N o =
      InnerProductSpace.rankOne ℝ (b 1 : E) (b 0 : E) -
        InnerProductSpace.rankOne ℝ (b 0 : E) (b 1 : E) := by
  ext x
  have hx := congrArg (fun z : N => (z : E))
    (quarterTurn_apply_eq N o b hb (N.orthogonalProjectionOnto x))
  simpa only [ambientQuarterTurn_apply, ContinuousLinearMap.sub_apply,
    InnerProductSpace.rankOne_apply, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using hx

private theorem ambientQuarterTurn_basis_independent (o : Orientation ℝ N (Fin 2))
    (b c : OrthonormalBasis (Fin 2) ℝ N)
    (hb : b.toBasis.orientation = o) (hc : c.toBasis.orientation = o) :
    InnerProductSpace.rankOne ℝ (b 1 : E) (b 0 : E) -
        InnerProductSpace.rankOne ℝ (b 0 : E) (b 1 : E) =
      InnerProductSpace.rankOne ℝ (c 1 : E) (c 0 : E) -
        InnerProductSpace.rankOne ℝ (c 0 : E) (c 1 : E) :=
  (ambientQuarterTurn_eq_rankOne N o b hb).symm.trans
    (ambientQuarterTurn_eq_rankOne N o c hc)

private theorem ambientQuarterTurn_apply_mem (o : Orientation ℝ N (Fin 2)) (x : E) :
    ambientQuarterTurn N o x ∈ N := by
  rw [ambientQuarterTurn_apply]
  exact (o.rightAngleRotation (N.orthogonalProjectionOnto x)).property

private theorem ambientQuarterTurn_sq (o : Orientation ℝ N (Fin 2)) :
    ambientQuarterTurn N o ∘L ambientQuarterTurn N o = -N.starProjection := by
  ext x
  change ambientQuarterTurn N o (ambientQuarterTurn N o x) = -(N.starProjection x)
  rw [ambientQuarterTurn_apply N o x, ambientQuarterTurn_coe,
    o.rightAngleRotation_rightAngleRotation]
  rfl

private theorem ambientQuarterTurn_range (o : Orientation ℝ N (Fin 2)) :
    (ambientQuarterTurn N o).range = N := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ambientQuarterTurn_apply_mem N o y
  · intro hx
    obtain ⟨y, hy⟩ := o.rightAngleRotation.surjective (⟨x, hx⟩ : N)
    refine ⟨(y : E), ?_⟩
    change ambientQuarterTurn N o (y : E) = x
    rw [ambientQuarterTurn_coe]
    exact congrArg (fun z : N => (z : E)) hy

private theorem ambientQuarterTurn_orthogonal (o : Orientation ℝ N (Fin 2))
    {x : E} (hx : x ∈ Nᗮ) : ambientQuarterTurn N o x = 0 := by
  rw [ambientQuarterTurn_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx, map_zero]
  rfl

private theorem ambientQuarterTurn_skew (o : Orientation ℝ N (Fin 2)) (x y : E) :
    ⟪ambientQuarterTurn N o x, y⟫ = -⟪x, ambientQuarterTurn N o y⟫ := by
  rw [ambientQuarterTurn_apply, ambientQuarterTurn_apply]
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      (K := N) (o.rightAngleRotation (N.orthogonalProjectionOnto x)) y,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (K := N) (o.rightAngleRotation (N.orthogonalProjectionOnto y)) x]
  exact o.inner_rightAngleRotation_swap' _ _

private theorem ambientQuarterTurn_inner_on (o : Orientation ℝ N (Fin 2)) (x y : N) :
    ⟪ambientQuarterTurn N o (x : E), ambientQuarterTurn N o (y : E)⟫ =
      ⟪(x : E), (y : E)⟫ := by
  rw [ambientQuarterTurn_coe, ambientQuarterTurn_coe]
  exact o.inner_comp_rightAngleRotation x y

private theorem ambientQuarterTurn_norm_on (o : Orientation ℝ N (Fin 2)) (x : N) :
    ‖ambientQuarterTurn N o (x : E)‖ = ‖(x : E)‖ := by
  rw [ambientQuarterTurn_coe]
  exact o.rightAngleRotation.norm_map x

private theorem normalProjector_eq_rankOne (b : OrthonormalBasis (Fin 2) ℝ N) :
    N.starProjection =
      InnerProductSpace.rankOne ℝ (b 0 : E) (b 0 : E) +
        InnerProductSpace.rankOne ℝ (b 1 : E) (b 1 : E) := by
  simpa only [Fin.sum_univ_two] using b.starProjection_eq_sum_rankOne

end Task0304QuarterTurnAlgebraDraft

/-!
SOURCE-ONLY M332 fragment, not registered or natively checked.
The ambient and domain below are definitionally the actual E4 and Plane aliases.
All hypotheses are ordinary linear/topological hypotheses on the supplied actual
M319 tangent family and M327 isometric normal family.  No orientation, positive
basis, determinant-continuity, or determinant-nonvanishing provider is assumed.
-/


namespace KnotHolonomy.ProofExecution20261021.M332LocalPositiveDeterminantFragment

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev ON2 := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The actual four-column map, with the tangent columns first. -/
private def blockMap (T B : Plane →L[ℝ] E4) : (Plane × Plane) →L[ℝ] E4 :=
  T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
    B.comp (ContinuousLinearMap.snd ℝ Plane Plane)

private theorem blockMap_apply (T B : Plane →L[ℝ] E4) (s t : Plane) :
    blockMap T B (s, t) = T s + B t := rfl

/-- This does not assume B is orthonormal.  Actual injectivity and orthogonality
of its image suffice. -/
private theorem blockMap_injective (T B : Plane →L[ℝ] E4)
    (hT : Function.Injective T) (hB : Function.Injective B)
    (horth : ∀ s t : Plane, inner ℝ (T s) (B t) = 0) :
    Function.Injective (blockMap T B) := by
  have hzero : ∀ x : Plane × Plane, blockMap T B x = 0 → x = 0 := by
    rintro ⟨s, t⟩ h
    change T s + B t = 0 at h
    have hself : inner ℝ (T s) (T s) = 0 := by
      have hh := congrArg (fun y : E4 => inner ℝ (T s) y) h
      simpa only [inner_add_right, horth s t, inner_zero_right, add_zero] using hh
    have hTs : T s = 0 := inner_self_eq_zero.mp hself
    have hBt : B t = 0 := by simpa only [hTs, zero_add] using h
    have hs : s = 0 := hT (by simpa only [map_zero] using hTs)
    have ht : t = 0 := hB (by simpa only [map_zero] using hBt)
    exact Prod.ext hs ht
  intro x y hxy
  have hsub : blockMap T B (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hzero (x - y) hsub)

private def frameEnd (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : Plane →L[ℝ] E4) : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
  e.symm.toContinuousLinearMap.comp (blockMap T B)

private def ambientDet (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : Plane →L[ℝ] E4) : ℝ :=
  LinearMap.det (frameEnd e T B).toLinearMap

/-- Nonzero determinant of the actual four columns in the given fixed ambient
chart.  There is no ON or desired-determinant hypothesis. -/
private theorem ambientDet_ne_zero (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : Plane →L[ℝ] E4)
    (hT : Function.Injective T) (hB : Function.Injective B)
    (horth : ∀ s t : Plane, inner ℝ (T s) (B t) = 0) :
    ambientDet e T B ≠ 0 := by
  have hinj : Function.Injective (frameEnd e T B) :=
    e.symm.injective.comp (blockMap_injective T B hT hB horth)
  intro hdet
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
    (LinearMap.ker_eq_bot.mpr hinj)

private theorem continuous_blockMap {X : Type*} [TopologicalSpace X]
    (T B : X → Plane →L[ℝ] E4) (hT : Continuous T) (hB : Continuous B) :
    Continuous (fun q => blockMap (T q) (B q)) :=
  (hT.clm_comp continuous_const).add (hB.clm_comp continuous_const)

/-- This is operator-norm determinant continuity, not pointwise-only continuity. -/
private theorem continuous_ambientDet {X : Type*} [TopologicalSpace X]
    (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : X → Plane →L[ℝ] E4) (hT : Continuous T) (hB : Continuous B) :
    Continuous (fun q => ambientDet e (T q) (B q)) := by
  change Continuous (fun q => (frameEnd e (T q) (B q)).det)
  exact ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp (continuous_blockMap T B hT hB))

private def coordinateProj (j : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) j

/-- A single fixed reflection; it changes the second normal column only. -/
private def normalReflection : Plane →L[ℝ] Plane :=
  (coordinateProj 0).smulRight (ON2 0) -
    (coordinateProj 1).smulRight (ON2 1)

@[simp] private theorem normalReflection_coord_zero (z : Plane) :
    (normalReflection z) 0 = z 0 := by
  simp [normalReflection, coordinateProj, ON2, EuclideanSpace.basisFun_apply]

@[simp] private theorem normalReflection_coord_one (z : Plane) :
    (normalReflection z) 1 = -(z 1) := by
  simp [normalReflection, coordinateProj, ON2, EuclideanSpace.basisFun_apply]

private theorem normalReflection_involutive : Function.Involutive normalReflection := by
  intro z
  apply PiLp.ext
  intro j
  fin_cases j <;> simp

@[simp] private theorem normalReflection_ON2_zero : normalReflection (ON2 0) = ON2 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [ON2, EuclideanSpace.basisFun_apply]

@[simp] private theorem normalReflection_ON2_one : normalReflection (ON2 1) = -(ON2 1) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [ON2, EuclideanSpace.basisFun_apply]

private def normalReflectionLinearEquiv : Plane ≃ₗ[ℝ] Plane :=
  { normalReflection.toLinearMap with
    invFun := normalReflection
    left_inv := normalReflection_involutive
    right_inv := normalReflection_involutive }

/-- The fixed reflection is an actual isometric equivalence, derived from its
explicit effect on the standard ON basis. -/
private def normalReflectionIso : Plane ≃ₗᵢ[ℝ] Plane :=
  normalReflectionLinearEquiv.isometryOfOrthonormal
    (v := ON2.toBasis)
    (by simpa only [OrthonormalBasis.coe_toBasis] using ON2.orthonormal)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      change inner ℝ (normalReflection (ON2 i)) (normalReflection (ON2 j)) = _
      fin_cases i <;> fin_cases j
      · change inner ℝ (normalReflection (ON2 0)) (normalReflection (ON2 0)) = 1
        calc
          _ = inner ℝ (ON2 0) (ON2 0) :=
            congrArg₂ (fun x y : Plane => inner ℝ x y)
              normalReflection_ON2_zero normalReflection_ON2_zero
          _ = 1 := (orthonormal_iff_ite.mp ON2.orthonormal) 0 0
      · change inner ℝ (normalReflection (ON2 0)) (normalReflection (ON2 1)) = 0
        calc
          _ = inner ℝ (ON2 0) (-(ON2 1)) :=
            congrArg₂ (fun x y : Plane => inner ℝ x y)
              normalReflection_ON2_zero normalReflection_ON2_one
          _ = -inner ℝ (ON2 0) (ON2 1) := inner_neg_right _ _
          _ = 0 := by
            rw [ON2.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), neg_zero]
      · change inner ℝ (normalReflection (ON2 1)) (normalReflection (ON2 0)) = 0
        calc
          _ = inner ℝ (-(ON2 1)) (ON2 0) :=
            congrArg₂ (fun x y : Plane => inner ℝ x y)
              normalReflection_ON2_one normalReflection_ON2_zero
          _ = -inner ℝ (ON2 1) (ON2 0) := inner_neg_left _ _
          _ = 0 := by
            rw [ON2.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), neg_zero]
      · change inner ℝ (normalReflection (ON2 1)) (normalReflection (ON2 1)) = 1
        calc
          _ = inner ℝ (-(ON2 1)) (-(ON2 1)) :=
            congrArg₂ (fun x y : Plane => inner ℝ x y)
              normalReflection_ON2_one normalReflection_ON2_one
          _ = inner ℝ (ON2 1) (ON2 1) := by
            rw [inner_neg_left, inner_neg_right, neg_neg]
          _ = 1 := (orthonormal_iff_ite.mp ON2.orthonormal) 1 1)

private theorem normalReflection_det :
    LinearMap.det normalReflection.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply,
    normalReflection, coordinateProj, ON2, EuclideanSpace.basisFun_apply]

private def domainReflection : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
  (ContinuousLinearMap.id ℝ Plane).prodMap normalReflection

private theorem domainReflection_det :
    LinearMap.det domainReflection.toLinearMap = -1 := by
  change LinearMap.det
    ((LinearMap.id : Plane →ₗ[ℝ] Plane).prodMap normalReflection.toLinearMap) = -1
  rw [LinearMap.det_prodMap, LinearMap.det_id, normalReflection_det, one_mul]

private theorem frameEnd_comp_reflection (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : Plane →L[ℝ] E4) :
    frameEnd e T (B.comp normalReflection) =
      (frameEnd e T B).comp domainReflection := by
  apply ContinuousLinearMap.ext
  rintro ⟨s, t⟩
  rfl

private theorem ambientDet_comp_reflection (e : (Plane × Plane) ≃L[ℝ] E4)
    (T B : Plane →L[ℝ] E4) :
    ambientDet e T (B.comp normalReflection) = -ambientDet e T B := by
  unfold ambientDet
  rw [frameEnd_comp_reflection]
  change LinearMap.det
    ((frameEnd e T B).toLinearMap.comp domainReflection.toLinearMap) =
      -LinearMap.det (frameEnd e T B).toLinearMap
  rw [LinearMap.det_comp, domainReflection_det, mul_neg_one]

private def signedFrame (flip : Bool) (A : Plane →ₗᵢ[ℝ] E4) : Plane →ₗᵢ[ℝ] E4 :=
  if flip then A.comp normalReflectionIso.toLinearIsometry else A

@[simp] private theorem signedFrame_first (flip : Bool) (A : Plane →ₗᵢ[ℝ] E4) :
    signedFrame flip A (ON2 0) = A (ON2 0) := by
  cases flip
  · rfl
  · change A (normalReflection (ON2 0)) = A (ON2 0)
    rw [normalReflection_ON2_zero]

@[simp] private theorem signedFrame_second (flip : Bool) (A : Plane →ₗᵢ[ℝ] E4) :
    signedFrame flip A (ON2 1) = if flip then -(A (ON2 1)) else A (ON2 1) := by
  cases flip
  · rfl
  · change A (normalReflection (ON2 1)) = -(A (ON2 1))
    rw [normalReflection_ON2_one, map_neg]

private theorem signedFrame_range (flip : Bool) (A : Plane →ₗᵢ[ℝ] E4) :
    LinearMap.range (signedFrame flip A).toLinearMap = LinearMap.range A.toLinearMap := by
  cases flip
  · rfl
  · change LinearMap.range
      (A.toLinearMap.comp normalReflectionIso.toLinearEquiv.toLinearMap) = _
    exact LinearMap.range_comp_of_range_eq_top A.toLinearMap
      (LinearMap.range_eq_top.mpr normalReflectionIso.surjective)

private theorem continuous_signedFrame {X : Type*} [TopologicalSpace X]
    (flip : Bool) (A : X → Plane →ₗᵢ[ℝ] E4)
    (hA : Continuous (fun q => (A q).toContinuousLinearMap)) :
    Continuous (fun q => (signedFrame flip (A q)).toContinuousLinearMap) := by
  cases flip
  · exact hA
  · change Continuous (fun q => (A q).toContinuousLinearMap.comp normalReflection)
    exact hA.clm_comp continuous_const

private theorem ambientDet_signed_true (e : (Plane × Plane) ≃L[ℝ] E4)
    (T : Plane →L[ℝ] E4) (A : Plane →ₗᵢ[ℝ] E4) :
    ambientDet e T (signedFrame true A).toContinuousLinearMap =
      -ambientDet e T A.toContinuousLinearMap := by
  change ambientDet e T (A.toContinuousLinearMap.comp normalReflection) = _
  exact ambientDet_comp_reflection e T A.toContinuousLinearMap

/-- An actual normal ON basis, constructed from A and the actual range equality.
No choice of a new unrelated basis and no continuity of such a choice is used. -/
private def actualNormalBasis (N : Submodule ℝ E4) (A : Plane →ₗᵢ[ℝ] E4)
    (hA : LinearMap.range A.toLinearMap = N) : OrthonormalBasis (Fin 2) ℝ N :=
  ON2.map (A.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hA))

private theorem actualNormalBasis_apply_coe (N : Submodule ℝ E4)
    (A : Plane →ₗᵢ[ℝ] E4) (hA : LinearMap.range A.toLinearMap = N) (j : Fin 2) :
    ((actualNormalBasis N A hA j : N) : E4) = A (ON2 j) := rfl

/-- A single fixed flip, selected at p, makes the actual normal frame positive
on an open neighborhood of p.  The same flip works for every q in that
neighborhood.  No separation, metric, compactness or normality assumption on X.
The basis family is in the actual given N(q), with continuous ambient columns. -/
private theorem exists_local_positive_actual_normal_basis
    {X : Type*} [TopologicalSpace X] (p : X)
    (e : (Plane × Plane) ≃L[ℝ] E4)
    (N : X → Submodule ℝ E4)
    (T : X → Plane →L[ℝ] E4)
    (A : X → Plane →ₗᵢ[ℝ] E4)
    (hT : Continuous T)
    (hA : Continuous (fun q => (A q).toContinuousLinearMap))
    (hTinj : ∀ q, Function.Injective (T q))
    (horth : ∀ q s t, inner ℝ (T q s) (A q t) = 0)
    (hRange : ∀ q, LinearMap.range (A q).toLinearMap = N q) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ ∃ flip : Bool,
      Continuous (fun q => (signedFrame flip (A q)).toContinuousLinearMap) ∧
      (∀ q, LinearMap.range (signedFrame flip (A q)).toLinearMap = N q) ∧
      ∃ B : ∀ q, OrthonormalBasis (Fin 2) ℝ (N q),
        (∀ q j, ((B q j : N q) : E4) = signedFrame flip (A q) (ON2 j)) ∧
        (∀ j, Continuous (fun q => ((B q j : N q) : E4))) ∧
        (∀ q ∈ V, 0 < ambientDet e (T q)
          (signedFrame flip (A q)).toContinuousLinearMap) := by
  let d : X → ℝ := fun q => ambientDet e (T q) (A q).toContinuousLinearMap
  have hd : Continuous d := continuous_ambientDet e T
    (fun q => (A q).toContinuousLinearMap) hT hA
  have hdp : d p ≠ 0 := ambientDet_ne_zero e (T p) (A p).toContinuousLinearMap
    (hTinj p) (A p).injective (horth p)
  have finish : ∀ (V : Set X) (flip : Bool), IsOpen V → p ∈ V →
      (∀ q ∈ V, 0 < ambientDet e (T q)
        (signedFrame flip (A q)).toContinuousLinearMap) →
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ ∃ flip : Bool,
        Continuous (fun q => (signedFrame flip (A q)).toContinuousLinearMap) ∧
        (∀ q, LinearMap.range (signedFrame flip (A q)).toLinearMap = N q) ∧
        ∃ B : ∀ q, OrthonormalBasis (Fin 2) ℝ (N q),
          (∀ q j, ((B q j : N q) : E4) = signedFrame flip (A q) (ON2 j)) ∧
          (∀ j, Continuous (fun q => ((B q j : N q) : E4))) ∧
          (∀ q ∈ V, 0 < ambientDet e (T q)
            (signedFrame flip (A q)).toContinuousLinearMap) := by
    intro V flip hV hp hpos
    have hrange : ∀ q, LinearMap.range (signedFrame flip (A q)).toLinearMap = N q :=
      fun q => (signedFrame_range flip (A q)).trans (hRange q)
    let B : ∀ q, OrthonormalBasis (Fin 2) ℝ (N q) :=
      fun q => actualNormalBasis (N q) (signedFrame flip (A q)) (hrange q)
    refine ⟨V, hV, hp, flip, continuous_signedFrame flip A hA, hrange,
      B, ?_, ?_, hpos⟩
    · intro q j
      exact actualNormalBasis_apply_coe (N q) (signedFrame flip (A q)) (hrange q) j
    · intro j
      change Continuous (fun q => signedFrame flip (A q) (ON2 j))
      exact (continuous_signedFrame flip A hA).clm_apply continuous_const
  rcases lt_or_gt_of_ne hdp with hneg | hpos
  · apply finish {q | d q < 0} true (isOpen_lt hd continuous_const) hneg
    intro q hq
    rw [ambientDet_signed_true]
    exact neg_pos.mpr hq
  · apply finish {q | 0 < d q} false (isOpen_lt continuous_const hd) hpos
    intro q hq
    exact hq

end KnotHolonomy.ProofExecution20261021.M332LocalPositiveDeterminantFragment

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

Isolated M332 private-helper draft.  The functions and derivatives are the
literal fixed-chart immersion functions and the literal ordered chart
transition from the SAME maximal atlas.  Only ordinary smoothness is used;
no global injectivity of i, derivative-continuity hypothesis, or transition
factorization provider is assumed.  The positive corollary consumes exactly
the original positive-chart guard, at an actually proved source member.

This file is a copyable private fragment; it is not a published module and does
not modify M332's public original-packet contract.
-/


open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.M332ChartDerivativeTransportDraft

open KnotHolonomy.Geometry SurfaceLocalGeometry

/-- The literal ordered transition is defined at the coordinate of every actual
point of the chart overlap, and takes it to the other chart coordinate. -/
private theorem fixedChart_transition_source
    {X : Type u} [TopologicalSpace X]
    (d1 d2 : OpenPartialHomeomorph X Plane) (p : X)
    (hp1 : p ∈ d1.source) (hp2 : p ∈ d2.source) :
    d1 p ∈ (d1.symm.trans d2).source ∧
      (d1.symm.trans d2) (d1 p) = d2 p := by
  constructor
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨d1.map_source hp1, ?_⟩
    simpa only [Set.mem_preimage, d1.left_inv hp1] using hp2
  · simp only [OpenPartialHomeomorph.trans_apply, d1.left_inv hp1]

/-- Actual tangent derivative transport between two fixed maximal charts.
Smoothness of i and of the two actual chart inverses supplies the chain rule.
The comparison of the two represented functions holds on the actual open
transition source, so their ordinary derivatives are equal there. -/
private theorem fixedChart_derivative_transport
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hC : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (d1 d2 : OpenPartialHomeomorph X Plane)
    (hd1 : d1 ∈ C) (hd2 : d2 ∈ C)
    (p : X) (hp1 : p ∈ d1.source) (hp2 : p ∈ d2.source) :
    d1 p ∈ (d1.symm.trans d2).source ∧
      fderiv ℝ (fun z : Plane => i (d1.symm z)) (d1 p) =
        (fderiv ℝ (fun z : Plane => i (d2.symm z)) (d2 p)).comp
          (fderiv ℝ (d1.symm.trans d2) (d1 p)) := by
  obtain ⟨hsource, hcoordinate⟩ := fixedChart_transition_source d1 d2 p hp1 hp2
  have hd1max : d1 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X := hC hd1
  have hd2max : d2 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X := hC hd2
  have hd1inv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d1.symm (d1 p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hd1max (d1.map_source hp1)
  have hd2at : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d2 (d1.symm (d1 p)) := by
    simpa only [d1.left_inv hp1] using
      (contMDiffAt_of_mem_maximalAtlas hd2max hp2)
  have htransition : DifferentiableAt ℝ (d1.symm.trans d2) (d1 p) := by
    change DifferentiableAt ℝ (d2 ∘ d1.symm) (d1 p)
    exact (hd2at.comp (d1 p) hd1inv).contDiffAt.differentiableAt (by simp)
  have hd2inv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d2.symm (d2 p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hd2max (d2.map_source hp2)
  have hiAt : ContMDiffAt (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i (d2.symm (d2 p)) :=
    hiSmooth.contMDiffAt
  have houter : DifferentiableAt ℝ (fun z : Plane => i (d2.symm z)) (d2 p) :=
    (hiAt.comp (d2 p) hd2inv).contDiffAt.differentiableAt (by simp)
  have houterAt : DifferentiableAt ℝ (fun z : Plane => i (d2.symm z))
      ((d1.symm.trans d2) (d1 p)) := by
    simpa only [hcoordinate] using houter
  have hlocal : (fun z : Plane => i (d1.symm z)) =ᶠ[𝓝 (d1 p)]
      ((fun z : Plane => i (d2.symm z)) ∘ (d1.symm.trans d2)) := by
    filter_upwards [(d1.symm.trans d2).open_source.mem_nhds hsource] with z hz
    have hz2 : d1.symm z ∈ d2.source := by
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact hz.2
    change i (d1.symm z) = i (d2.symm ((d1.symm.trans d2) z))
    rw [OpenPartialHomeomorph.trans_apply, d2.left_inv hz2]
  refine ⟨hsource, ?_⟩
  calc
    fderiv ℝ (fun z : Plane => i (d1.symm z)) (d1 p) =
        fderiv ℝ ((fun z : Plane => i (d2.symm z)) ∘
          (d1.symm.trans d2)) (d1 p) := hlocal.fderiv_eq
    _ = (fderiv ℝ (fun z : Plane => i (d2.symm z))
          ((d1.symm.trans d2) (d1 p))).comp
          (fderiv ℝ (d1.symm.trans d2) (d1 p)) :=
      fderiv_comp (d1 p) houterAt htransition
    _ = (fderiv ℝ (fun z : Plane => i (d2.symm z)) (d2 p)).comp
          (fderiv ℝ (d1.symm.trans d2) (d1 p)) := by rw [hcoordinate]

/-- The original actual positive transition guard applies at precisely the
source point used by the derivative factorization.  This is not a newly
assumed orientation/comparison provider. -/
private theorem fixedChart_positive_derivative_transport
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hC : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hpositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap)
    (d1 d2 : OpenPartialHomeomorph X Plane)
    (hd1 : d1 ∈ C) (hd2 : d2 ∈ C)
    (p : X) (hp1 : p ∈ d1.source) (hp2 : p ∈ d2.source) :
    d1 p ∈ (d1.symm.trans d2).source ∧
      fderiv ℝ (fun z : Plane => i (d1.symm z)) (d1 p) =
        (fderiv ℝ (fun z : Plane => i (d2.symm z)) (d2 p)).comp
          (fderiv ℝ (d1.symm.trans d2) (d1 p)) ∧
      0 < LinearMap.det
        (fderiv ℝ (d1.symm.trans d2) (d1 p)).toLinearMap := by
  obtain ⟨hsource, hchain⟩ := fixedChart_derivative_transport
    X i hiSmooth C hC d1 d2 hd1 hd2 p hp1 hp2
  exact ⟨hsource, hchain, hpositive d1 hd1 d2 hd2 (d1 p) hsource⟩

end KnotHolonomy.ProofExecution20261021.M332ChartDerivativeTransportDraft

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalQuarterTurn

open Task0304ActualPacketNormalPlanes Task0304ActualNormalLocalFrames
open Task0304QuarterTurnAlgebraDraft
open KnotHolonomy.ProofExecution20261021.M332LocalPositiveDeterminantFragment
  (exists_local_positive_actual_normal_basis signedFrame)
open KnotHolonomy.ProofExecution20261021.M332ChartDerivativeTransportDraft
  (fixedChart_transition_source fixedChart_derivative_transport)

-- M332 author draft; helper declarations to be assembled into the assigned source.
-- No Lean/native/printer execution has occurred.
private def normalColumns (a b : SphereChart.E4) : Plane →L[ℝ] SphereChart.E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b

private theorem normalColumns_apply (a b : SphereChart.E4) (z : Plane) :
    normalColumns a b z = z 0 • a + z 1 • b := rfl

private def planeBasis : Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private theorem normalColumns_basis (N : Submodule ℝ SphereChart.E4)
    (b : Basis (Fin 2) ℝ N) :
    (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).toLinearMap =
      N.subtype.comp (planeBasis.equiv b (Equiv.refl (Fin 2))).toLinearMap := by
  apply planeBasis.ext
  intro k
  change normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4) (planeBasis k) =
    ((planeBasis.equiv b (Equiv.refl (Fin 2))) (planeBasis k) : SphereChart.E4)
  rw [Basis.equiv_apply]
  fin_cases k <;>
    simp [normalColumns_apply, planeBasis, EuclideanSpace.basisFun_apply]

private theorem normalColumns_basis_injective (N : Submodule ℝ SphereChart.E4)
    (b : Basis (Fin 2) ℝ N) :
    Injective (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) := by
  intro z w h
  change (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).toLinearMap z =
    (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).toLinearMap w at h
  rw [normalColumns_basis N b] at h
  exact (planeBasis.equiv b (Equiv.refl (Fin 2))).injective (Subtype.ext h)

private def ambientNormalDet
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (T B : Plane →L[ℝ] SphereChart.E4) : ℝ :=
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      (T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        B.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap

private theorem ambientNormalDet_ne_zero
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (T B : Plane →L[ℝ] SphereChart.E4) (hT : Injective T) (hB : Injective B)
    (horth : ∀ s t : Plane, ⟪T s,B t⟫_ℝ = 0) : ambientNormalDet e T B ≠ 0 := by
  exact KnotHolonomy.ProofExecution20261021.M332LocalPositiveDeterminantFragment.ambientDet_ne_zero
    e T B hT hB horth

private theorem ambientNormalDet_comp_tangent
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (T B : Plane →L[ℝ] SphereChart.E4) (K : Plane →L[ℝ] Plane) :
    ambientNormalDet e (T.comp K) B =
      ambientNormalDet e T B * LinearMap.det K.toLinearMap := by
  have hblock :
      (e.symm.toContinuousLinearMap.comp
        ((T.comp K).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
          B.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap =
        (e.symm.toContinuousLinearMap.comp
          (T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
            B.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap.comp
              (K.toLinearMap.prodMap (LinearMap.id : Plane →ₗ[ℝ] Plane)) := by
    apply LinearMap.ext
    intro z
    rfl
  unfold ambientNormalDet
  rw [hblock, LinearMap.det_comp, LinearMap.det_prodMap]
  simp

private theorem ambientNormalDet_comp_normal
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (T B : Plane →L[ℝ] SphereChart.E4) (K : Plane →L[ℝ] Plane) :
    ambientNormalDet e T (B.comp K) =
      ambientNormalDet e T B * LinearMap.det K.toLinearMap := by
  have hblock :
      (e.symm.toContinuousLinearMap.comp
        (T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
          (B.comp K).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap =
        (e.symm.toContinuousLinearMap.comp
          (T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
            B.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap.comp
              ((LinearMap.id : Plane →ₗ[ℝ] Plane).prodMap K.toLinearMap) := by
    apply LinearMap.ext
    intro z
    rfl
  unfold ambientNormalDet
  rw [hblock, LinearMap.det_comp, LinearMap.det_prodMap]
  simp

private theorem ambientNormalDet_basis_change
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (T : Plane →L[ℝ] SphereChart.E4) (N : Submodule ℝ SphereChart.E4)
    (b0 b : Basis (Fin 2) ℝ N) :
    ambientNormalDet e T (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) =
      ambientNormalDet e T (normalColumns (b0 0 : SphereChart.E4) (b0 1 : SphereChart.E4)) *
        b0.det b := by
  let E0 : Plane ≃ₗ[ℝ] N := planeBasis.equiv b0 (Equiv.refl (Fin 2))
  let G : N ≃ₗ[ℝ] N := b0.equiv b (Equiv.refl (Fin 2))
  let D : Plane ≃ₗ[ℝ] Plane := (E0.trans G).trans E0.symm
  let Dc : Plane →L[ℝ] Plane := D.toLinearMap.toContinuousLinearMap
  have hdet : LinearMap.det Dc.toLinearMap = b0.det b := by
    change LinearMap.det (E0.symm.toLinearMap.comp (G.toLinearMap.comp E0.toLinearMap)) = _
    calc
      _ = LinearMap.det G.toLinearMap := by
        simpa only [LinearEquiv.symm_symm] using
          (LinearMap.det_conj G.toLinearMap E0.symm)
      _ = b0.det b := b.det_basis b0
  have hE : (planeBasis.equiv b (Equiv.refl (Fin 2))).toLinearMap =
      G.toLinearMap.comp E0.toLinearMap := by
    apply planeBasis.ext
    intro k
    simp [E0, G]
  have hcolumns : normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4) =
      (normalColumns (b0 0 : SphereChart.E4) (b0 1 : SphereChart.E4)).comp Dc := by
    apply ContinuousLinearMap.ext
    intro z
    change (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).toLinearMap z =
      (normalColumns (b0 0 : SphereChart.E4) (b0 1 : SphereChart.E4)).toLinearMap
        (Dc.toLinearMap z)
    rw [normalColumns_basis, normalColumns_basis, hE]
    change (G (E0 z) : SphereChart.E4) =
      (E0 (E0.symm (G (E0 z))) : SphereChart.E4)
    rw [E0.apply_symm_apply]
  rw [hcolumns, ambientNormalDet_comp_normal, hdet]

private theorem orientation_of_actual_determinants
    (N : Submodule ℝ SphereChart.E4) (b0 : Basis (Fin 2) ℝ N)
    (D : Basis (Fin 2) ℝ N → ℝ)
    (hne : D b0 ≠ 0)
    (hchange : ∀ b, D b = D b0 * b0.det b) :
    ∃ o : Orientation ℝ N (Fin 2), ∀ b : Basis (Fin 2) ℝ N,
      b.orientation = o ↔ 0 < D b := by
  classical
  by_cases hp : 0 < D b0
  · refine ⟨b0.orientation, ?_⟩
    intro b
    rw [hchange b, mul_pos_iff]
    have hn : ¬D b0 < 0 := not_lt_of_ge hp.le
    simp only [hp, hn, true_and, false_and, or_false]
    exact (Iff.trans (eq_comm) (b0.orientation_eq_iff_det_pos b))
  · have hn : D b0 < 0 := (lt_or_gt_of_ne hne).resolve_right hp
    refine ⟨-b0.orientation, ?_⟩
    intro b
    rw [hchange b, mul_pos_iff]
    simp only [hp, hn, false_and, true_and, false_or]
    rw [← b0.orientation_ne_iff_eq_neg b.orientation]
    constructor
    · intro h
      have hnot : ¬0 < b0.det b := by
        intro ht
        exact h ((b0.orientation_eq_iff_det_pos b).mpr ht).symm
      exact (lt_or_gt_of_ne (b0.isUnit_det b).ne_zero).resolve_right hnot
    · intro ht heq
      exact (not_lt_of_ge ht.le) ((b0.orientation_eq_iff_det_pos b).mp heq.symm)

private def actualChartTangent {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (d : OpenPartialHomeomorph X Plane) (p : X) :
    Plane →L[ℝ] SphereChart.E4 :=
  fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)

private def actualNormalDet {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (d : OpenPartialHomeomorph X Plane) (p : X)
    (b : Basis (Fin 2) ℝ (normalPlane X i p)) : ℝ :=
  ambientNormalDet e (actualChartTangent i d p)
    (normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4))

private theorem actualChartTangent_recenter
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hp : p ∈ d.source) :
    fderiv ℝ
      (Task0304BallSafeNormalTransitions.surfaceParameterization i d p) 0 =
        actualChartTangent i d p := by
  have hinv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm (d p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hp)
  have houter : DifferentiableAt ℝ (fun z : Plane => i (d.symm z)) (d p) :=
    (hiSmooth.contMDiffAt.comp (d p) hinv).contDiffAt.differentiableAt (by simp)
  have houter0 : DifferentiableAt ℝ (fun z : Plane => i (d.symm z))
      ((0 : Plane) + d p) := by simpa only [zero_add] using houter
  have hinner : HasFDerivAt (fun z : Plane => z + d p)
      (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
    (hasFDerivAt_id (0 : Plane)).add_const (d p)
  have hcomp := houter0.hasFDerivAt.comp (0 : Plane) hinner
  change fderiv ℝ (fun z : Plane => i (d.symm (z + d p))) 0 =
    fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)
  simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_id]
    using hcomp.fderiv

private theorem actualChartTangent_facts
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hp : p ∈ d.source) :
    Injective (actualChartTangent i d p) ∧
      (actualChartTangent i d p).range = tangentPlane X i p := by
  have h := (fixedChart_derivative_family X i hiSmooth hiImm d hd).2
    (d p) (d.map_source hp)
  simpa only [actualChartTangent, d.left_inv hp] using h

private theorem normalColumns_mem
    (N : Submodule ℝ SphereChart.E4) (b : Basis (Fin 2) ℝ N) (z : Plane) :
    normalColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4) z ∈ N := by
  rw [normalColumns_apply]
  exact N.add_mem (N.smul_mem _ (b 0).property) (N.smul_mem _ (b 1).property)

private theorem actualNormalDet_ne_zero
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hp : p ∈ d.source)
    (b : Basis (Fin 2) ℝ (normalPlane X i p)) :
    actualNormalDet i e d p b ≠ 0 := by
  obtain ⟨hT, hTrange⟩ := actualChartTangent_facts X i hiSmooth hiImm d hd p hp
  apply ambientNormalDet_ne_zero e _ _ hT
    (normalColumns_basis_injective (normalPlane X i p) b)
  intro s t
  have hb := normalColumns_mem (normalPlane X i p) b t
  change _ ∈ (tangentPlane X i p)ᗮ at hb
  apply ((tangentPlane X i p).mem_orthogonal _).mp hb
  rw [← hTrange]
  exact ⟨s, rfl⟩

private theorem actualNormalDet_chart_change
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (d1 d2 : OpenPartialHomeomorph X Plane) (hd1 : d1 ∈ C) (hd2 : d2 ∈ C)
    (p : X) (hp1 : p ∈ d1.source) (hp2 : p ∈ d2.source)
    (b : Basis (Fin 2) ℝ (normalPlane X i p)) :
    actualNormalDet i e d1 p b = actualNormalDet i e d2 p b *
      LinearMap.det (fderiv ℝ (d1.symm.trans d2) (d1 p)).toLinearMap := by
  have hchain := (fixedChart_derivative_transport X i hiSmooth C hMax
    d1 d2 hd1 hd2 p hp1 hp2).2
  unfold actualNormalDet actualChartTangent
  rw [hchain, ambientNormalDet_comp_tangent]

private theorem actualNormalDet_chart_positive_iff
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hPositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap)
    (d1 d2 : OpenPartialHomeomorph X Plane) (hd1 : d1 ∈ C) (hd2 : d2 ∈ C)
    (p : X) (hp1 : p ∈ d1.source) (hp2 : p ∈ d2.source)
    (b : Basis (Fin 2) ℝ (normalPlane X i p)) :
    0 < actualNormalDet i e d1 p b ↔ 0 < actualNormalDet i e d2 p b := by
  have hk := hPositive d1 hd1 d2 hd2 (d1 p)
    (fixedChart_transition_source d1 d2 p hp1 hp2).1
  rw [actualNormalDet_chart_change X i hiSmooth e C hMax d1 d2 hd1 hd2 p hp1 hp2 b]
  simp only [mul_pos_iff, hk, not_lt_of_ge hk.le, and_true, and_false, or_false]

private theorem actual_normal_orientation_exists
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hCover : ∀ p : X, ∃ d ∈ C, p ∈ d.source)
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hPositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) :
    ∃ o : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2),
      ∀ (p : X) (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
        ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
          b.orientation = o p ↔ 0 < actualNormalDet i e d p b := by
  classical
  have hex : ∀ p : X, ∃ op : Orientation ℝ (normalPlane X i p) (Fin 2),
      ∀ (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
        ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
          b.orientation = op ↔ 0 < actualNormalDet i e d p b := by
    intro p
    obtain ⟨d0, hd0, hp0⟩ := hCover p
    let b0 : Basis (Fin 2) ℝ (normalPlane X i p) :=
      Module.finBasisOfFinrankEq ℝ (normalPlane X i p)
        (normalPlane_finrank X i p (hiImm p))
    obtain ⟨op, hop⟩ := orientation_of_actual_determinants (normalPlane X i p) b0
      (actualNormalDet i e d0 p)
      (actualNormalDet_ne_zero X i hiSmooth hiImm e d0 (hMax hd0) p hp0 b0)
      (fun b => ambientNormalDet_basis_change e (actualChartTangent i d0 p)
        (normalPlane X i p) b0 b)
    refine ⟨op, ?_⟩
    intro d hd hp b
    exact (hop b).trans (actualNormalDet_chart_positive_iff X i hiSmooth e C hMax
      hPositive d0 d hd0 hd p hp0 hp b)
  choose o ho using hex
  exact ⟨o, ho⟩

private def actualQuarterTurnField
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (o : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2)) :
    X → (SphereChart.E4 →L[ℝ] SphereChart.E4) := fun p => by
  letI : Fact (Module.finrank ℝ (normalPlane X i p) = 2) :=
    ⟨normalPlane_finrank X i p (hiImm p)⟩
  exact ambientQuarterTurn (normalPlane X i p) (o p)

private theorem actualQuarterTurnField_rankOne
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (o : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p))
    (hb : b.toBasis.orientation = o p) :
    actualQuarterTurnField X i hiImm o p =
      InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4) := by
  letI : Fact (Module.finrank ℝ (normalPlane X i p) = 2) :=
    ⟨normalPlane_finrank X i p (hiImm p)⟩
  exact ambientQuarterTurn_eq_rankOne (normalPlane X i p) (o p) b hb

private theorem actualQuarterTurnField_laws
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (o : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2)) (p : X) :
    (actualQuarterTurnField X i hiImm o p).comp (actualQuarterTurnField X i hiImm o p) =
        -(normalProjector X i p) ∧
      (actualQuarterTurnField X i hiImm o p).range = normalPlane X i p ∧
      (∀ v ∈ tangentPlane X i p, actualQuarterTurnField X i hiImm o p v = 0) ∧
      (∀ v w : SphereChart.E4,
        ⟪actualQuarterTurnField X i hiImm o p v,w⟫_ℝ =
          -⟪v,actualQuarterTurnField X i hiImm o p w⟫_ℝ) ∧
      (∀ v ∈ normalPlane X i p, ‖actualQuarterTurnField X i hiImm o p v‖ = ‖v‖) := by
  letI : Fact (Module.finrank ℝ (normalPlane X i p) = 2) :=
    ⟨normalPlane_finrank X i p (hiImm p)⟩
  refine ⟨ambientQuarterTurn_sq (normalPlane X i p) (o p),
    ambientQuarterTurn_range (normalPlane X i p) (o p), ?_, ?_, ?_⟩
  · intro v hv
    apply ambientQuarterTurn_orthogonal (normalPlane X i p) (o p)
    change v ∈ (tangentPlane X i p)ᗮᗮ
    exact (Submodule.le_orthogonal_orthogonal (tangentPlane X i p)) hv
  · exact ambientQuarterTurn_skew (normalPlane X i p) (o p)
  · intro v hv
    exact ambientQuarterTurn_norm_on (normalPlane X i p) (o p) (⟨v, hv⟩ : normalPlane X i p)

private theorem actualIsometry_eq_columns (A : Plane →ₗᵢ[ℝ] SphereChart.E4) :
    A.toContinuousLinearMap =
      normalColumns (A (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [normalColumns_apply]
  have hz : z = z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z).symm
  calc
    A z = A (z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg A hz
    _ = _ := by simp only [map_add, map_smul]

private theorem actualQuarterTurnField_continuous
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hCover : ∀ p : X, ∃ d ∈ C, p ∈ d.source)
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (o : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (ho : ∀ (p : X) (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
      ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
        b.orientation = o p ↔ 0 < actualNormalDet i e d p b) :
    Continuous (actualQuarterTurnField X i hiImm o) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨d, hd, hpd⟩ := hCover p
  obtain ⟨U, hU, hpU, a, b, A, hA, hAcols, hArange, hAunit⟩ :=
    actual_normal_local_orthonormal_frames X i hiSmooth hiImm p
  let W : Set X := U ∩ d.source
  have hW : IsOpen W := hU.inter d.open_source
  have hpW : p ∈ W := ⟨hpU, hpd⟩
  let inc : W → U := fun q => ⟨q.val, q.property.1⟩
  have hinc : Continuous inc :=
    continuous_subtype_val.subtype_mk (fun q => q.property.1)
  let Tw : W → Plane →L[ℝ] SphereChart.E4 := fun q => actualChartTangent i d q.val
  let Aw : W → Plane →ₗᵢ[ℝ] SphereChart.E4 := fun q => A (inc q)
  have hTon : ContinuousOn (actualChartTangent i d) d.source := by
    exact (fixedChart_derivative_family X i hiSmooth hiImm d (hMax hd)).1.comp
      d.continuousOn (fun q hq => d.map_source hq)
  have hTw : Continuous Tw := by
    change Continuous (W.domRestrict (actualChartTangent i d))
    exact (hTon.mono (fun q hq => hq.2)).domRestrict
  have hAw : Continuous (fun q => (Aw q).toContinuousLinearMap) := hA.comp hinc
  have hTinj : ∀ q : W, Injective (Tw q) := fun q =>
    (actualChartTangent_facts X i hiSmooth hiImm d (hMax hd) q.val q.property.2).1
  have hRange : ∀ q : W, (Aw q).toLinearMap.range = normalPlane X i q.val :=
    fun q => hArange (inc q)
  have horth : ∀ (q : W) (s t : Plane), ⟪Tw q s, Aw q t⟫_ℝ = 0 := by
    intro q s t
    have hmem : Aw q t ∈ normalPlane X i q.val := by
      rw [← hRange q]
      exact ⟨t, rfl⟩
    change _ ∈ (tangentPlane X i q.val)ᗮ at hmem
    apply ((tangentPlane X i q.val).mem_orthogonal _).mp hmem
    rw [← (actualChartTangent_facts X i hiSmooth hiImm d (hMax hd)
      q.val q.property.2).2]
    exact ⟨s, rfl⟩
  obtain ⟨V, hV, hpV, flip, hSigned, hSignedRange, B, hBcols, hBcont, hpos⟩ :=
    exists_local_positive_actual_normal_basis (⟨p, hpW⟩ : W) e
      (fun q : W => normalPlane X i q.val) Tw Aw hTw hAw hTinj horth hRange
  let F : W → (SphereChart.E4 →L[ℝ] SphereChart.E4) := fun q =>
    InnerProductSpace.rankOne ℝ (B q 1 : SphereChart.E4) (B q 0 : SphereChart.E4) -
      InnerProductSpace.rankOne ℝ (B q 0 : SphereChart.E4) (B q 1 : SphereChart.E4)
  have hF : Continuous F :=
    (((InnerProductSpace.rankOne ℝ).continuous.comp (hBcont 1)).clm_apply (hBcont 0)).sub
      (((InnerProductSpace.rankOne ℝ).continuous.comp (hBcont 0)).clm_apply (hBcont 1))
  have hJF : ∀ q ∈ V, actualQuarterTurnField X i hiImm o q.val = F q := by
    intro q hq
    apply actualQuarterTurnField_rankOne X i hiImm o q.val (B q)
    apply (ho q.val d hd q.property.2 (B q).toBasis).mpr
    have hcolumns : normalColumns (B q 0 : SphereChart.E4) (B q 1 : SphereChart.E4) =
        (signedFrame flip (Aw q)).toContinuousLinearMap := by
      rw [hBcols q 0, hBcols q 1]
      exact (actualIsometry_eq_columns (signedFrame flip (Aw q))).symm
    change 0 < ambientNormalDet e (Tw q)
      (normalColumns (B q 0 : SphereChart.E4) (B q 1 : SphereChart.E4))
    rw [hcolumns]
    exact hpos q hq
  have hJOn : ContinuousOn (fun q : W => actualQuarterTurnField X i hiImm o q.val) V :=
    hF.continuousOn.congr (fun q hq => hJF q hq)
  have hJAt : ContinuousAt (W.domRestrict (actualQuarterTurnField X i hiImm o))
      (⟨p, hpW⟩ : W) := hJOn.continuousAt (hV.mem_nhds hpV)
  have hJWithin : ContinuousWithinAt (actualQuarterTurnField X i hiImm o) W p :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ hpW).mpr hJAt
  exact hJWithin.continuousAt (hW.mem_nhds hpW)

/-- The actual SAME-data normal orientation and continuous ambient quarter-turn.
The input atlas positivity is geometric tangent-chart data, not a desired normal
orientation, J, framing, or circle-action provider. -/
theorem actual_normal_orientation_and_quarter_turn :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hCover : ∀ p : X, ∃ d ∈ C, p ∈ d.source)
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hPositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap),
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph X Plane → X →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4)),
  Continuous J ∧
  (∀ (p : X) (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)),
    b.toBasis.orientation = oN p →
      J p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : X, (J p).comp (J p) = -(normalProjector X i p) ∧
    (J p).range = normalPlane X i p ∧
    (∀ v ∈ tangentPlane X i p, J p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane X i p, ‖J p v‖ = ‖v‖)) := by
  intro X _ _ _ i hiSmooth hiImm e C hCover hMax hPositive
  dsimp only
  obtain ⟨o, ho⟩ := actual_normal_orientation_exists X i hiSmooth hiImm e C hCover hMax hPositive
  refine ⟨o, actualQuarterTurnField X i hiImm o, ?_, ?_, ?_, ?_⟩
  · exact actualQuarterTurnField_continuous X i hiSmooth hiImm e C hCover hMax o ho
  · exact ho
  · intro p b hb
    exact actualQuarterTurnField_rankOne X i hiImm o p b hb
  · intro p
    exact actualQuarterTurnField_laws X i hiImm o p

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalQuarterTurn
