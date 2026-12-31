import KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate
import KnotHolonomy.ProofExecution20261021.Task0304RoundingProductJacobianSign
import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPhysicalPlaneChart
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304AnnulusSeamTransition

open Task0304AnnulusLiteralRealCoordinate
open Task0304NativeSeamPlaneDifferential
open Task0304RoundingProductJacobianSign

private theorem native_plane_fst (x : EuclideanSpace ℝ (Fin 2)) :
    (seam_plane_to_native_model x).1 0 = x 0 := by
  rfl

private theorem native_plane_snd (x : EuclideanSpace ℝ (Fin 2)) :
    (seam_plane_to_native_model x).2 = x 1 := by
  rfl

private theorem native_plane_rho {T V : TopologicalSpace.Opens ℝ}
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞)
    (y : EuclideanSpace ℝ (Fin 2)) :
    seam_plane_to_native_model (actualRhoProd rho y) =
      ((seam_plane_to_native_model y).1,
        actualRhoReal rho (seam_plane_to_native_model y).2) := by
  apply Prod.ext
  · ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    rw [native_plane_fst, native_plane_fst]
    simp [actualRhoProd]
  · rw [native_plane_snd, native_plane_snd]
    simp [actualRhoProd]

/-- The literal annulus and actual native seam charts on the SAME physical Sigma
have the actual rho product as transition.  The two original applications are
(r0,sigma)=(1,1) for GF and (-1,-1) for GS.  Only existing inverse formulas and
original rho order conditions are inputs; no transition-orientation premise is used. -/
theorem actual_annulus_seam_transition_from_same_physical_inverses
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (H : Circle × ℝ → EuclideanSpace ℝ (Fin 4)) (hH : Injective H)
    (eta : ℝ) (heta : 0 < eta) (V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ)
      ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ↥V ∞)
    (r0 sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (hzero : (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = r0)
    (hnonpos : ∀ s, s.val ≤ 0 ↔ sigma * ((rho s : ℝ) - r0) ≤ 0)
    (hnonneg : ∀ s, 0 ≤ s.val ↔ 0 ≤ sigma * ((rho s : ℝ) - r0))
    (p : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (chiAI : OpenPartialHomeomorph ↥ActualAnnulusInterior (EuclideanSpace ℝ (Fin 2)))
    (hAI : ∀ a : ↥ActualAnnulusInterior,
      chiAI a = seam_plane_to_native_model.symm
        ((extChartAt (𝓡 1) p.1) a.val.1, a.val.2.val))
    (chiA chiG : OpenPartialHomeomorph
      (ULift.{u} ↥K) (EuclideanSpace ℝ (Fin 2)))
    (hAtarget : chiA.target = chiAI.target)
    (hAinv : ∀ x : EuclideanSpace ℝ (Fin 2), (chiA.symm x).down.val =
      H ((chiAI.symm x).val.1, (chiAI.symm x).val.2.val))
    (hGtarget : chiG.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target)
    (hGinv : ∀ y : EuclideanSpace ℝ (Fin 2),
      let q : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
        (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm (seam_plane_to_native_model y)
      (chiG.symm y).down.val = H (q.1, (rho q.2 : ℝ))) :
    ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ chiG.target → chiG.symm y ∈ chiA.source →
      chiA (chiG.symm y) = actualRhoProd rho y ∧
        0 < sigma * LinearMap.det
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) => chiA (chiG.symm z)) y).toLinearMap := by
  have hid : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ chiG.target → chiG.symm y ∈ chiA.source →
      chiA (chiG.symm y) = actualRhoProd rho y := by
    intro y hy hya
    let x := chiA (chiG.symm y)
    let a := chiAI.symm x
    let q := (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm
      (seam_plane_to_native_model y)
    have hx : x ∈ chiAI.target := hAtarget ▸ chiA.map_source hya
    have hphys : (chiA.symm x).down.val = (chiG.symm y).down.val :=
      congrArg (fun z : ULift.{u} ↥K => z.down.val) (chiA.left_inv hya)
    have hpair : (a.val.1, a.val.2.val) = (q.1, (rho q.2 : ℝ)) := by
      apply hH
      exact (hAinv x).symm.trans (hphys.trans (hGinv y))
    have hcoords : ((extChartAt (𝓡 1) p.1) q.1, q.2.val) =
        seam_plane_to_native_model y := by
      have hy' : seam_plane_to_native_model y ∈
          (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target := by
        simpa only [hGtarget, mem_preimage] using hy
      have hh := (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).right_inv hy'
      rw [extChartAt_prod] at hh
      change ((extChartAt (𝓡 1) p.1) q.1, q.2.val) =
        seam_plane_to_native_model y at hh
      exact hh
    have hAx : ((extChartAt (𝓡 1) p.1) a.val.1, a.val.2.val) =
        seam_plane_to_native_model x := by
      have hh := chiAI.right_inv hx
      rw [hAI] at hh
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        congrArg seam_plane_to_native_model hh
    have hc : a.val.1 = q.1 := congrArg Prod.fst hpair
    have hr : a.val.2.val = (rho q.2 : ℝ) := congrArg Prod.snd hpair
    have hs : q.2.val = (seam_plane_to_native_model y).2 := congrArg Prod.snd hcoords
    have hrho : actualRhoReal rho (seam_plane_to_native_model y).2 = (rho q.2 : ℝ) := by
      rw [← hs]
      simp [actualRhoReal, q.2.property]
    apply seam_plane_to_native_model.injective
    change seam_plane_to_native_model x = seam_plane_to_native_model (actualRhoProd rho y)
    rw [native_plane_rho, ← hAx, hc, hr, ← hrho]
    exact congrArg (fun z => (z, actualRhoReal rho (seam_plane_to_native_model y).2))
      (congrArg Prod.fst hcoords)
  intro y hy hya
  refine ⟨hid y hy hya, ?_⟩
  have htarget : ∀ᶠ z in 𝓝 y, z ∈ chiG.target := chiG.open_target.mem_nhds hy
  have hevent : ∀ᶠ z in 𝓝 y, z ∈ chiG.target ∧ chiG.symm z ∈ chiA.source :=
    htarget.and
      ((chiG.continuousAt_symm hy).eventually (chiA.open_source.mem_nhds hya))
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) => chiA (chiG.symm z)) =ᶠ[𝓝 y]
      actualRhoProd rho := hevent.mono fun z hz => hid z hz.1 hz.2
  rw [heq.fderiv_eq]
  have hparam : y 1 ∈ (⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := by
    have hy' : seam_plane_to_native_model y ∈
        (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target := by
      simpa only [hGtarget, mem_preimage] using hy
    have hh := (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).right_inv hy'
    rw [extChartAt_prod] at hh
    change ((extChartAt (𝓡 1) p.1)
        ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm
          (seam_plane_to_native_model y)).1,
      (((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm
          (seam_plane_to_native_model y)).2).val) = seam_plane_to_native_model y at hh
    have hs := congrArg Prod.snd hh
    rw [native_plane_snd] at hs
    exact hs ▸ ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm
      (seam_plane_to_native_model y)).2.property
  exact actual_rounding_product_jacobian_sign_from_existing_order eta heta V rho r0 sigma
    hsigma hzero hnonpos hnonneg y hparam

end KnotHolonomy.ProofExecution20261021.Task0304AnnulusSeamTransition
