import KnotHolonomy.Geometry.ImmersedDiskReparametrization
import KnotHolonomy.Geometry.CollaredIsotopyAttachment
import KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192
open scoped EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Geometry.ImmersedDiskReparametrization
open KnotHolonomy.Geometry.RadialDiskReparametrization
open KnotHolonomy.Geometry.DoublePointTransversality
set_option maxHeartbeats 14500000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskSourceChangesPreserveTheTwoActualDoubleImageCounts

private theorem jacobian_pair_pos (H : E2 ≃ₘ[ℝ] E2) (p q : E2) :
    0 < sourceJacobian H p * sourceJacobian H q := by
  have hdet : sourceJacobian H =
      fun x => LinearMap.det (fderiv ℝ H x).toLinearMap := by
    funext x
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    unfold sourceJacobian
    apply congrArg Matrix.det
    ext i j
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, basis2]
  have hc : Continuous (sourceJacobian H) := by
    rw [hdet]
    exact ContinuousLinearMap.continuous_det.comp (H.contDiff.continuous_fderiv (by simp))
  have hn (x : E2) : sourceJacobian H x ≠ 0 := by
    rw [hdet]
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr (diffeomorph_fderiv_injective H x))
  by_contra! h
  obtain ⟨x, hx⟩ := intermediate_value_univ p q (hc.mul (continuous_const
    (y := sourceJacobian H q))) (show (0 : ℝ) ∈ Icc
      (sourceJacobian H p * sourceJacobian H q)
      (sourceJacobian H q * sourceJacobian H q) from ⟨h, mul_self_nonneg _⟩)
  exact mul_ne_zero (hn x) (hn q) hx

theorem an_actual_radial_source_diffeomorphism_preserves_both_double_image_counts_in_either_orientation :
  ∀ (K L : Representative) (D : ImmersedDisk K)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle), (∀ z, K (e z) = L z) →
    ∀ H : E2 ≃ₘ[ℝ] E2, (∀ p, ‖H p‖ = ‖p‖) →
    (∀ r : ℝ, 1/2 ≤ r → ∀ z : Circle, H (r • circlePoint z) = r • circlePoint (e z)) →
    ∃ D' : ImmersedDisk L, totalDoublePointCount D' = totalDoublePointCount D ∧
      positiveDoublePointCount D' = positiveDoublePointCount D := by
  intro K L D e he H hnorm hcollar
  have hclosed : H '' closedD2 ⊆ closedD2 := by
    rintro _ ⟨p, hp, rfl⟩
    simpa only [closedD2, Metric.mem_closedBall, dist_zero_right, hnorm] using hp
  have hi (p : E2) : H p ∈ interiorD2 ↔ p ∈ interiorD2 := by
    simp only [interiorD2, Metric.mem_ball, dist_zero_right, hnorm]
  have hinv (p : E2) (hp : p ∈ interiorD2) : H.symm p ∈ interiorD2 := by
    apply (hi _).mp
    rwa [H.apply_symm_apply]
  have hcover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → D.map p = D.map q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2 := by
    intro p hp q hq _ _
    exact ⟨⟨_, hinv p hp, H.apply_symm_apply p⟩, ⟨_, hinv q hq, H.apply_symm_apply q⟩⟩
  let f := reparametrizedMap 1 D.map H
  have hf (p : E2) : f p = D.map (H p) := one_smul ℝ _
  have hdet (p q : E2) : doublePointDeterminant f p q =
      doublePointDeterminant D.map (H p) (H q) * (sourceJacobian H p * sourceJacobian H q) := by
    rw [show f = reparametrizedMap 1 D.map H from rfl,
      reparametrizedMap_doublePointDeterminant 1 D.map D.smooth H p q, one_pow, one_mul, mul_assoc]
  have hpos (p q : E2) : 0 < doublePointDeterminant f p q ↔
      0 < doublePointDeterminant D.map (H p) (H q) := by
    rw [hdet]
    exact mul_pos_iff_of_pos_right (jacobian_pair_pos H p q)
  have himage : positiveDoubleImages f = positiveDoubleImages D.map := by
    ext x
    constructor
    · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hd⟩
      exact ⟨H p, (hi p).mpr hp, H q, (hi q).mpr hq, H.injective.ne hpq,
        (hf p).symm.trans hpx, (hf q).symm.trans hqx, (hpos p q).mp hd⟩
    · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hd⟩
      refine ⟨H.symm p, hinv p hp, H.symm q, hinv q hq, H.symm.injective.ne hpq,
        ?_, ?_, (hpos _ _).mpr ?_⟩
      · rwa [hf, H.apply_symm_apply]
      · rwa [hf, H.apply_symm_apply]
      · rwa [H.apply_symm_apply, H.apply_symm_apply]
  let D' : ImmersedDisk L := {
    map := f
    smooth := reparametrizedMap_smooth 1 D.map D.smooth H
    regular := reparametrizedMap_regular 1 one_pos D.map D.smooth D.regular H hclosed
    interior_mem := by
      intro p hp
      rw [hf]
      exact D.interior_mem (H p) ((hi p).mpr hp)
    collarWidth := min D.collarWidth (1/2)
    collarWidth_pos := lt_min D.collarWidth_pos (by norm_num)
    collarWidth_lt_one := lt_of_le_of_lt (min_le_left _ _) D.collarWidth_lt_one
    collar_eq := by
      intro r hr z
      have hr' : 1/2 ≤ r := by
        linarith [hr.1, min_le_right D.collarWidth (1/2 : ℝ)]
      have hmem : r ∈ Icc (1 - D.collarWidth) 1 :=
        ⟨(sub_le_sub_left (min_le_left _ _) _).trans hr.1, hr.2⟩
      rw [hf, hcollar r hr' z, D.collar_eq r hmem (e z)]
      unfold ambientKnot
      rw [he]
    noTriple := reparametrizedMap_noTriple 1 one_pos D.map D.noTriple H hclosed
    transverse := by
      intro p hp q hq hpq heq
      rw [hf, hf] at heq
      rw [hdet]
      exact mul_ne_zero (D.transverse _ ((hi p).mpr hp) _ ((hi q).mpr hq)
        (H.injective.ne hpq) heq) (jacobian_pair_pos H p q).ne'
    finiteDoubleImages := reparametrizedMap_doubleImages_finite 1 one_pos D.map H
      hclosed hcover D.finiteDoubleImages }
  exact ⟨D', reparametrizedMap_doubleImages_ncard 1 one_pos D.map H hclosed hcover,
    congrArg Set.ncard himage⟩

end KnotHolonomy.ProofExecution20261113.OriginalDiskSourceChangesPreserveTheTwoActualDoubleImageCounts
