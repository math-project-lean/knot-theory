import KnotHolonomy.ProofExecution20261021.Task0304InteriorProductSurfaceOrdinaryAtlas
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Logic.Function.Basic

noncomputable section
set_option autoImplicit false
open Set Function Manifold IsManifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential

/-- Fixed Plane coordinates on the actual circle-times-real seam model. -/
def seam_plane_to_native_model :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  Task0304InteriorProductSurfaceOrdinaryAtlas.nativeProductToPlane.symm.trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).prodCongr
      (PiLp.equivOfUnique (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 => ℝ)))

/-- The two ordinary differential facts for a fixed native seam parametrization. -/
theorem native_seam_plane_differential
    (eta : ℝ)
    (G : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) →
      EuclideanSpace ℝ (Fin 4))
    (hG : ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ G)
    (hGinj : ∀ x : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ),
      Function.Injective
        (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G x))
    (p : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (q : EuclideanSpace ℝ (Fin 2))
    (hq : seam_plane_to_native_model q ∈
      (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target) :
    let phi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun z =>
      G ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm (seam_plane_to_native_model z))
    ContDiffAt ℝ ∞ phi q ∧ Function.Injective (fderiv ℝ phi q) := by
  let I := (𝓡 1).prod (𝓘(ℝ))
  let e := extChartAt I p
  let y := seam_plane_to_native_model q
  let psi : (EuclideanSpace ℝ (Fin 1) × ℝ) → EuclideanSpace ℝ (Fin 4) :=
    fun x => G (e.symm x)
  have hIrange : Set.range I = Set.univ := by
    change Set.range ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).prod (𝓘(ℝ, ℝ))) = Set.univ
    rw [ModelWithCorners.range_prod]
    simp
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) I ∞ e.symm y := by
    have hw := contMDiffWithinAt_extChartAt_symm_range
      (I := I) (n := ∞) p (y := y) hq
    rw [hIrange] at hw
    exact contMDiffWithinAt_univ.mp hw
  have hsInv :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) I e.symm y).IsInvertible := by
    have hi := isInvertible_mfderivWithin_extChartAt_symm
      (I := I) (x := p) (y := y) hq
    rw [hIrange, mfderivWithin_univ] at hi
    exact hi
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hGat : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ G (e.symm y) :=
    hG.contMDiffAt
  have hpsiM : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ psi y :=
    hGat.comp y hs
  have hpsiOrd : ContDiffAt ℝ ∞ psi y := hpsiM.contDiffAt
  have hpsiM_inj : Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) psi y) := by
    change Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (G ∘ e.symm) y)
    rw [mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ))
      (I' := I) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      y (hGat.mdifferentiableAt hn) (hs.mdifferentiableAt hn)]
    exact (hGinj (e.symm y)).comp hsInv.injective
  have hpsiD_inj : Function.Injective (fderiv ℝ psi y) := by
    have ht := hpsiM_inj
    rw [mfderiv_eq_fderiv] at ht
    change Function.Injective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (psi y)).symm ∘
        ((fderiv ℝ psi y) ∘ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y))) at ht
    have hmid : Function.Injective
        ((fderiv ℝ psi y) ∘ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y)) :=
      ht.of_comp
    exact hmid.of_comp_right (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).surjective
  change ContDiffAt ℝ ∞ (fun z => psi (seam_plane_to_native_model z)) q ∧
    Function.Injective (fderiv ℝ (fun z => psi (seam_plane_to_native_model z)) q)
  refine ⟨ContDiffAt.comp
    (f := (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 1) × ℝ)))
    (g := psi) q hpsiOrd
    (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × ℝ)).contDiff.contDiffAt, ?_⟩
  have hchain :
      fderiv ℝ (fun z => psi (seam_plane_to_native_model z)) q =
        (fderiv ℝ psi y).comp
          (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →L[ℝ]
            (EuclideanSpace ℝ (Fin 1) × ℝ)) := by
    have hpsiD : HasFDerivAt psi (fderiv ℝ psi y) y :=
      (hpsiOrd.differentiableAt (by simp)).hasFDerivAt
    have hC : HasFDerivAt
        (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →
          (EuclideanSpace ℝ (Fin 1) × ℝ))
        (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          (EuclideanSpace ℝ (Fin 1) × ℝ)) q :=
      (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × ℝ)).hasFDerivAt
    have hcomp : HasFDerivAt
        (fun z => psi (seam_plane_to_native_model z))
        ((fderiv ℝ psi y).comp
          (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →L[ℝ]
            (EuclideanSpace ℝ (Fin 1) × ℝ))) q :=
      HasFDerivAt.comp
        (f := (seam_plane_to_native_model : EuclideanSpace ℝ (Fin 2) →
          (EuclideanSpace ℝ (Fin 1) × ℝ)))
        (g := psi) q hpsiD hC
    exact hcomp.fderiv
  rw [hchain]
  exact hpsiD_inj.comp seam_plane_to_native_model.injective

end KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
