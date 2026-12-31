import KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
import KnotHolonomy.Dots.Development.ImmersedCobordism.AmbientCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
open Set Function Filter Topology
open scoped ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM normalDirections normalPlane_mem_iff
  normalDirections_mem cofactorCross minor3 unitTangent secondNormal)
open KnotHolonomy.Family.KnotNormalFrame (ambientPosition angularTangent unitNormal)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open private unknotAngularTangent unknotUnitNormal_const from
  KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundUnknotSplitsItsActualSourcePlane

private theorem rotatedCross (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (z : E4) :
    cofactorCross
      (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1)
      (-b • EuclideanSpace.single 0 1 + a • EuclideanSpace.single 1 1) z =
        WithLp.toLp 2 ![0,0,-z 3,z 2] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [cofactorCross,minor3,PiLp.add_apply,PiLp.smul_apply]
  · linear_combination -(z 3) * h
  · linear_combination (z 2) * h

private theorem roundSecond (s : Circle) :
    secondNormal unknotRepresentative s =
      WithLp.toLp 2 ![0,0,-unitNormal unknotRepresentative 1 3,unitNormal unknotRepresentative 1 2] := by
  have hpos : ambientPosition unknotRepresentative s =
      (s : ℂ).re • EuclideanSpace.single 0 1 + (s : ℂ).im • EuclideanSpace.single 1 1 :=
    TauCeti.coe_unknot_apply s
  have ht : unitTangent unknotRepresentative s =
      (-(s : ℂ).im) • EuclideanSpace.single 0 1 + (s : ℂ).re • EuclideanSpace.single 1 1 := by
    rw [unitTangent, unknotAngularTangent, TauCeti.complexToEuclideanFour.norm_map,
      norm_mul, Circle.norm_coe, Complex.norm_I, one_mul, inv_one, one_smul,
      TauCeti.complexToEuclideanFour_apply]
    simp [Complex.mul_re, Complex.mul_im]
  have hs : (s : ℂ).re ^ 2 + (s : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, Circle.norm_coe, pow_two] using Complex.normSq_eq_norm_sq (s : ℂ)
  rw [secondNormal,hpos,ht,unknotUnitNormal_const s 1]
  exact rotatedCross _ _ hs _

private theorem roundMap (s : Circle) :
    normalDirectionsCLM unknotRepresentative s = normalDirectionsCLM unknotRepresentative 1 := by
  simp only [normalDirectionsCLM,unknotUnitNormal_const s 1,roundSecond s,roundSecond 1]

private theorem roundIntersection (a b : E2)
    (h : sourcePlane a = normalDirectionsCLM unknotRepresentative 1 b) : a = 0 := by
  have hm := normalDirections_mem unknotRepresentative 1 b
  rw [show normalDirections unknotRepresentative 1 b = sourcePlane a from h.symm] at hm
  have ho := (normalPlane_mem_iff _ _ _).mp hm
  have hpos : ambientPosition unknotRepresentative 1 = EuclideanSpace.single 0 1 := by
    change ((TauCeti.unknot 1 : S3) : E4) = _
    rw [TauCeti.coe_unknot_apply]
    simp
  have ht : angularTangent unknotRepresentative 1 = EuclideanSpace.single 1 1 := by
    rw [unknotAngularTangent,TauCeti.complexToEuclideanFour_apply]
    simp
  rw [hpos,ht,sourcePlane_coordinates] at ho
  simp [EuclideanSpace.inner_single_left] at ho
  apply PiLp.ext
  intro i
  fin_cases i
  · exact ho.1
  · exact ho.2

theorem the_round_unknot_splits_its_actual_source_plane :
  ∀ s : Circle, normalDirectionsCLM unknotRepresentative s =
    normalDirectionsCLM unknotRepresentative 1 ∧
    ∃ R : E4 →L[ℝ] E2, (∀ z : Circle, ∀ v, R (normalDirectionsCLM unknotRepresentative z v) = v) ∧
      (∀ x : E4, R x = 0 ↔ x ∈ LinearMap.range sourcePlane.toLinearMap) ∧
      ∀ x : E4, ∃! p : E2 × E2,
        sourcePlane p.1 + normalDirectionsCLM unknotRepresentative s p.2 = x := by
  intro s
  let N := normalDirectionsCLM unknotRepresentative 1
  let L := sourcePlane.coprod N
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨a,b⟩ h
    change sourcePlane a + N b = 0 at h
    have ha := roundIntersection a (-b) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)
    subst a
    rw [map_zero, zero_add] at h
    have hb : b = 0 := (normalDirections unknotRepresentative 1).injective
      (by rw [map_zero]; exact h)
    subst b
    rfl
  have hs : Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, E2, E4, KnotHolonomy.Unknotting.SphereChart.E4]) (f := L.toLinearMap)).mp hinj
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hs⟩).toContinuousLinearEquiv
  let R := (ContinuousLinearMap.snd ℝ E2 E2).comp e.symm.toContinuousLinearMap
  have hR (a b : E2) : R (sourcePlane a + N b) = b :=
    congrArg Prod.snd (e.symm_apply_apply (a,b))
  refine ⟨roundMap s,R,?_,?_,?_⟩
  · intro z v
    rw [roundMap z]
    simpa only [map_zero,zero_add] using hR 0 v
  · intro x
    constructor
    · intro hx
      refine ⟨(e.symm x).1,?_⟩
      have he : sourcePlane (e.symm x).1 + N (e.symm x).2 = x := e.apply_symm_apply x
      change (e.symm x).2 = 0 at hx
      rw [hx,map_zero,add_zero] at he
      exact he
    · rintro ⟨a,rfl⟩
      change R (sourcePlane a) = 0
      simpa only [map_zero,add_zero] using hR a 0
  · intro x
    rw [roundMap s]
    exact ⟨e.symm x,e.apply_symm_apply x,fun p hp => e.injective (hp.trans (e.apply_symm_apply x).symm)⟩

private theorem checkedExpected :
  ∀ s : Circle, normalDirectionsCLM unknotRepresentative s =
    normalDirectionsCLM unknotRepresentative 1 ∧
    ∃ R : E4 →L[ℝ] E2, (∀ z : Circle, ∀ v, R (normalDirectionsCLM unknotRepresentative z v) = v) ∧
      (∀ x : E4, R x = 0 ↔ x ∈ LinearMap.range sourcePlane.toLinearMap) ∧
      ∀ x : E4, ∃! p : E2 × E2,
        sourcePlane p.1 + normalDirectionsCLM unknotRepresentative s p.2 = x := the_round_unknot_splits_its_actual_source_plane

end KnotHolonomy.ProofExecution20261113.OriginalRoundUnknotSplitsItsActualSourcePlane
