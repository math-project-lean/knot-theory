import P015OutgoingPhysicalInitialOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

theorem physicalFourVolume_standard_basis :
    physicalFourVolume (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 := by
  rw [physicalFourVolume_apply]
  have hm : (fun i j : Fin 4 => ((EuclideanSpace.basisFun (Fin 4) ℝ) j).ofLp i) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [EuclideanSpace.basisFun_apply,Matrix.one_apply]
  rw [hm,Matrix.det_one]

theorem collarLinear4_standard_frame (v : EuclideanSpace ℝ (Fin 4)) :
    (fun i => GC01.collarLinear4 v ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) =
      Fin.cons v (fun j : Fin 3 =>
        GC01.tangentialInsertCLM4 ((Pi.basisFun ℝ (Fin 3)) j)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hb : (EuclideanSpace.basisFun (Fin 4) ℝ) 0 = GC01.normalUnit4 := by
      ext k
      simp [EuclideanSpace.basisFun_apply,GC01.normalUnit4]
    rw [hb,GC01.collarLinear4_apply]
    change GC01.normalUnit4 + (1 : ℝ) • (v-GC01.normalUnit4) = v
    simp
  · have hb : (EuclideanSpace.basisFun (Fin 4) ℝ) j.succ =
        GC01.tangentialInsertCLM4 ((Pi.basisFun ℝ (Fin 3)) j) := by
      ext k
      cases k using Fin.cases with
      | zero => simp [EuclideanSpace.basisFun_apply,
          GC01.tangentialInsert4_zero]
      | succ k => simp [EuclideanSpace.basisFun_apply,
          GC01.tangentialInsert4_succ,Pi.basisFun_apply,Pi.single_apply]
    rw [hb,GC01.collarLinear4_apply,GC01.tangentialInsert4_zero,zero_smul,add_zero]
    rfl

/-- A positive ambient calibration and a positive inward defining-function
speed induce the opposite outward-normal-first boundary sign. Every slot is
the original ordered GC01 tangential insertion. -/
theorem outgoingBoundary_calibration_negative
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1)
    (ell c : ℝ) (hell : 0 < ell)
    (hclock : ∀ v : EuclideanSpace ℝ (Fin 4),
      -2 * inner ℝ q (L v) = v.ofLp 0 * ell)
    (hc : 0 < c * L.toLinearMap.det) :
    c * physicalFourVolume (Fin.cons q (fun j : Fin 3 =>
      L (GC01.tangentialInsertCLM4 ((Pi.basisFun ℝ (Fin 3)) j)))) < 0 := by
  have hdet : L.toLinearMap.det ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hc
    exact lt_irrefl _ hc
  let e := LinearMap.equivOfIsUnitDet (f := L.toLinearMap) (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨v,hv⟩ := e.surjective q
  have hLv : L v = q := by
    change L.toLinearMap v = q
    simpa only [e,LinearMap.equivOfIsUnitDet_apply] using hv
  have hs := hclock v
  rw [hLv,real_inner_self_eq_norm_sq,hq] at hs
  have hvneg : v.ofLp 0 < 0 := by nlinarith
  have hf : (L ∘ (GC01.collarLinear4 v ∘ (EuclideanSpace.basisFun (Fin 4) ℝ))) =
      Fin.cons q (fun j : Fin 3 =>
        L (GC01.tangentialInsertCLM4 ((Pi.basisFun ℝ (Fin 3)) j))) := by
    rw [show (GC01.collarLinear4 v ∘ (EuclideanSpace.basisFun (Fin 4) ℝ)) =
      Fin.cons v (fun j : Fin 3 =>
        GC01.tangentialInsertCLM4 ((Pi.basisFun ℝ (Fin 3)) j)) from
          collarLinear4_standard_frame v]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hLv
    · rfl
  rw [← hf,physicalFourVolume_linear,physicalFourVolume_linear,
    GC01.collarLinear4_det,physicalFourVolume_standard_basis,mul_one,← mul_assoc]
  exact mul_neg_of_pos_of_neg hc hvneg

#print axioms outgoingBoundary_calibration_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
