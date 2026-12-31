import KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelMaximalRechart
import KnotHolonomy.ProofExecution20261021.Task0304MixedOriginalChartDerivative
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304PositiveScalarNormalRechart
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceRegularSublevelAtlas
open KnotHolonomy.ProofExecution20261021.Task0304MixedOriginalChartDerivative

private def signedCoordinates (σ : ℝ) (v : Plane) : Plane :=
  v 0 • normalVector + (σ * v 1) • tangentVector

private theorem signedCoordinates_normal (σ : ℝ) (v : Plane) :
    signedCoordinates σ v 0 = v 0 := by
  simp [signedCoordinates]

private theorem signedCoordinates_tangent (σ : ℝ) (v : Plane) :
    signedCoordinates σ v 1 = σ * v 1 := by
  simp [signedCoordinates]

private theorem signedCoordinates_involutive (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Function.Involutive (signedCoordinates σ) := by
  intro v
  ext i
  fin_cases i <;> rcases hσ with rfl | rfl <;>
    simp [signedCoordinates]

private def signedLinearEquiv (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Plane ≃ₗ[ℝ] Plane where
  toFun := signedCoordinates σ
  invFun := signedCoordinates σ
  left_inv := signedCoordinates_involutive σ hσ
  right_inv := signedCoordinates_involutive σ hσ
  map_add' := by
    intro v w
    ext i
    fin_cases i
    · simp [signedCoordinates]
    · simp [signedCoordinates]
      ring
  map_smul' := by
    intro c v
    ext i
    fin_cases i
    · simp [signedCoordinates]
    · simp [signedCoordinates]
      ring

private def signedEquiv (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Plane ≃L[ℝ] Plane :=
  (signedLinearEquiv σ hσ).toContinuousLinearEquiv

private theorem signedEquiv_apply (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (v : Plane) :
    signedEquiv σ hσ v = signedCoordinates σ v := rfl

private theorem signedEquiv_symm_apply (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (v : Plane) :
    (signedEquiv σ hσ).symm v = signedCoordinates σ v := rfl

private theorem signedEquiv_det (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    LinearMap.det (signedEquiv σ hσ).toContinuousLinearMap.toLinearMap = σ := by
  rw [det_eq_coordinate_formula]
  change signedCoordinates σ normalVector 0 * signedCoordinates σ tangentVector 1 -
    signedCoordinates σ tangentVector 0 * signedCoordinates σ normalVector 1 = σ
  simp [signedCoordinates]

private def signedHalfHomeomorph (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    HalfPlane ≃ₜ HalfPlane :=
  (signedEquiv σ hσ).toHomeomorph.subtype (fun v => by
    change 0 ≤ v 0 ↔ 0 ≤ signedCoordinates σ v 0
    rw [signedCoordinates_normal])

private theorem signedHalfHomeomorph_value (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (y : HalfPlane) :
    boundaryModel (signedHalfHomeomorph σ hσ y) =
      signedCoordinates σ (boundaryModel y) := rfl

private theorem signedHalfHomeomorph_symm_value (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (y : HalfPlane) :
    boundaryModel ((signedHalfHomeomorph σ hσ).symm y) =
      signedCoordinates σ (boundaryModel y) := rfl

private theorem signedHalfHomeomorph_symm_model (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (y : HalfPlane) :
    (signedHalfHomeomorph σ hσ).symm y =
      boundaryModel.symm (signedCoordinates σ (boundaryModel y)) := by
  exact Eq.trans (boundaryModel.left_inv ((signedHalfHomeomorph σ hσ).symm y)).symm
    (congrArg boundaryModel.symm (signedHalfHomeomorph_symm_value σ hσ y))

private theorem signedHalfHomeomorph_contMDiff (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ContMDiff boundaryModel boundaryModel ∞ (signedHalfHomeomorph σ hσ) := by
  have hB : ContMDiff boundaryModel ordinaryModel ∞
      (fun y : HalfPlane => signedEquiv σ hσ (boundaryModel y)) :=
    (signedEquiv σ hσ).contDiff.contMDiff.comp boundaryModel.contMDiff
  have hR : ∀ y : HalfPlane, signedEquiv σ hσ (boundaryModel y) ∈
      Set.range boundaryModel := fun y => ⟨signedHalfHomeomorph σ hσ y, rfl⟩
  have hM := boundaryModel.contMDiffOn_symm.comp_contMDiff hB hR
  apply hM.congr
  intro y
  change signedHalfHomeomorph σ hσ y =
    boundaryModel.symm (boundaryModel (signedHalfHomeomorph σ hσ y))
  exact (boundaryModel.left_inv _).symm

private theorem signedHalfHomeomorph_symm_contMDiff (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    ContMDiff boundaryModel boundaryModel ∞ (signedHalfHomeomorph σ hσ).symm := by
  have hB : ContMDiff boundaryModel ordinaryModel ∞
      (fun y : HalfPlane => (signedEquiv σ hσ).symm (boundaryModel y)) :=
    (signedEquiv σ hσ).symm.contDiff.contMDiff.comp boundaryModel.contMDiff
  have hR : ∀ y : HalfPlane, (signedEquiv σ hσ).symm (boundaryModel y) ∈
      Set.range boundaryModel := fun y => ⟨(signedHalfHomeomorph σ hσ).symm y, rfl⟩
  have hM := boundaryModel.contMDiffOn_symm.comp_contMDiff hB hR
  apply hM.congr
  intro y
  change (signedHalfHomeomorph σ hσ).symm y =
    boundaryModel.symm (boundaryModel ((signedHalfHomeomorph σ hσ).symm y))
  exact (boundaryModel.left_inv _).symm

theorem positive_scalar_normal_rechart_of_given_packet
 (S : CompactOrientedSurface.{u})
 (h : C^∞⟮boundaryModel,S.core.carrier;𝓘(ℝ),ℝ⟯)
 (hBoundary : ∀ p : S.core.carrier, boundaryModel.IsBoundaryPoint p → h p = 1)
 (d : ℝ) (hd : d < 1)
 (hRegular : ∀ p : S.core.carrier, h p = d → ¬IsCritical h p)
 (q : Sublevel h d) (U : Set S.core.carrier) (hU : U ∈ 𝓝 q.val)
 (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
 (hE : E ∈ S.core.orientation.charts) :
 letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
 ∀ (χ : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
   (η : OpenPartialHomeomorph (Sublevel h d) HalfPlane),
 (sublevelToInterior h hBoundary d hd q ∈ χ.source ∧ q ∈ η.source ∧
  IsOpen ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' χ.source) ∧
  ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' χ.source) ⊆ U ∧
  ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
  ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
  (∀ p ∈ χ.source, h (p : S.core.carrier) ≤ d ↔ 0 ≤ normalCoordinate (χ p)) ∧
  η.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ.source ∧
  η.target = boundaryModel ⁻¹' χ.target ∧
  (∀ r ∈ η.source, boundaryModel (η r) = χ (sublevelToInterior h hBoundary d hd r)) ∧
  (∀ y ∈ η.target, sublevelToInterior h hBoundary d hd (η.symm y) = χ.symm (boundaryModel y)) ∧
  ContMDiffOn boundaryModel ordinaryModel ∞
    (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η.symm y)) η.target ∧
  ((h q.val = d ∧ χ (sublevelToInterior h hBoundary d hd q) = 0 ∧
    ∀ p ∈ χ.source, normalCoordinate (χ p) = d - h (p : S.core.carrier)) ∨
   (h q.val < d ∧ χ (sublevelToInterior h hBoundary d hd q) = normalVector ∧
    ∀ p ∈ χ.source, h (p : S.core.carrier) < d ∧ 0 < normalCoordinate (χ p))) ∧
  η ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d)) → (∀ p ∈ χ.source, (p : S.core.carrier) ∈ E.source) →
 ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
 let ρ : Plane → Plane := fun v => v 0 • normalVector + (σ * v 1) • tangentVector
 ∃ (O : TopologicalSpace.Opens Plane)
   (χ1 : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
   (η1 : OpenPartialHomeomorph (Sublevel h d) HalfPlane),
   χ (sublevelToInterior h hBoundary d hd q) ∈ O ∧ (O : Set Plane) ⊆ χ.target ∧
   ρ 0 = 0 ∧ ρ normalVector = normalVector ∧ (∀ v : Plane, (ρ v) 0 = v 0) ∧
   χ1.source = χ.source ∩ χ ⁻¹' (O : Set Plane) ∧ χ1.target = ρ '' (O : Set Plane) ∧
   η1.source = η.source ∩
     (fun r : Sublevel h d => χ (sublevelToInterior h hBoundary d hd r)) ⁻¹' (O : Set Plane) ∧
   (∀ p ∈ χ1.source, χ1 p = ρ (χ p)) ∧
   (∀ y ∈ χ1.target, χ1.symm y = χ.symm (ρ y)) ∧
   (∀ r ∈ η1.source, boundaryModel (η1 r) = ρ (boundaryModel (η r))) ∧
   (∀ y ∈ η1.target,
     η1.symm y = η.symm (boundaryModel.symm (ρ (boundaryModel y)))) ∧
  (sublevelToInterior h hBoundary d hd q ∈ χ1.source ∧ q ∈ η1.source ∧
   IsOpen ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' χ1.source) ∧
   ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' χ1.source) ⊆ U ∧
   ContMDiffOn ordinaryModel ordinaryModel ∞ χ1 χ1.source ∧
   ContMDiffOn ordinaryModel ordinaryModel ∞ χ1.symm χ1.target ∧
   (∀ p ∈ χ1.source, h (p : S.core.carrier) ≤ d ↔ 0 ≤ normalCoordinate (χ1 p)) ∧
   η1.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ1.source ∧
   η1.target = boundaryModel ⁻¹' χ1.target ∧
   (∀ r ∈ η1.source, boundaryModel (η1 r) = χ1 (sublevelToInterior h hBoundary d hd r)) ∧
   (∀ y ∈ η1.target, sublevelToInterior h hBoundary d hd (η1.symm y) = χ1.symm (boundaryModel y)) ∧
   ContMDiffOn boundaryModel ordinaryModel ∞
     (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η1.symm y)) η1.target ∧
   ((h q.val = d ∧ χ1 (sublevelToInterior h hBoundary d hd q) = 0 ∧
     ∀ p ∈ χ1.source, normalCoordinate (χ1 p) = d - h (p : S.core.carrier)) ∨
    (h q.val < d ∧ χ1 (sublevelToInterior h hBoundary d hd q) = normalVector ∧
     ∀ p ∈ χ1.source, h (p : S.core.carrier) < d ∧ 0 < normalCoordinate (χ1 p))) ∧
   η1 ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d)) ∧ (∀ r ∈ η1.source, r.val ∈ E.source) ∧
 (∀ y ∈ χ1.target,
   0 < LinearMap.det (fderiv ℝ
     (fun v : Plane => E.extend boundaryModel (χ1.symm v).val) y).toLinearMap) ∧
 let C : Plane → Plane := fun v =>
   E.extend boundaryModel (((η1.extend boundaryModel).symm v).val)
 ∀ x ∈ (η1.extend boundaryModel).target,
   0 < LinearMap.det
     (fderivWithin ℝ C (η1.extend boundaryModel).target x).toLinearMap := by
  classical
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  have : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  intro χ η hPacket hContain
  rcases hPacket with
    ⟨hqχ, _hqη, _hOpen, hUχ, hχ, hχinv, hLe, hSource, hTarget,
      hForward, hInverse, hInverseSmooth, hCases, hMax⟩
  let j := sublevelToInterior h hBoundary d hd
  let x0 : Plane := χ (j q)
  have hx0 : x0 ∈ χ.target := χ.map_source hqχ
  let F : Plane → Plane := fun v => E.extend boundaryModel (χ.symm v).val
  have hIχ : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun v : Plane => (χ.symm v).val) χ.target :=
    interior_inclusion_contMDiff.comp_contMDiffOn hχinv
  have hF : ContDiffOn ℝ ∞ F χ.target := by
    exact ((E.contMDiffOn_extend (S.core.orientation.smooth hE)).comp hIχ
      (fun v hv => hContain (χ.symm v) (χ.map_target hv))).contDiffOn
  let Δ : Plane → ℝ := fun v => LinearMap.det (fderiv ℝ F v).toLinearMap
  have hΔ : ContinuousOn Δ χ.target :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen χ.open_target (by simp))
  have hΔat : ContinuousAt Δ x0 := hΔ.continuousAt (χ.open_target.mem_nhds hx0)
  have hΔne : Δ x0 ≠ 0 := by
    obtain ⟨A, hA⟩ :=
      mixed_original_chart_derivative_invertible S E hE χ hχ hχinv hContain x0 hx0
    change LinearMap.det (fderiv ℝ F x0).toLinearMap ≠ 0
    rw [← hA]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  let σ : ℝ := if 0 < Δ x0 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    unfold σ
    split_ifs <;> simp
  have hPositive : 0 < Δ x0 * σ := by
    unfold σ
    split_ifs with hp
    · simpa using hp
    · have hn : Δ x0 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hΔne
      simpa using neg_pos.mpr hn
  have hSign : ∀ᶠ v in 𝓝 x0, 0 < Δ v * σ :=
    continuousAt_const.eventually_lt (hΔat.mul continuousAt_const) hPositive
  have hU0 : (fun v : Plane => (χ.symm v).val) ⁻¹' U ∈ 𝓝 x0 := by
    have hAt : ContinuousAt (fun v : Plane => (χ.symm v).val) x0 :=
      hIχ.continuousOn.continuousAt (χ.open_target.mem_nhds hx0)
    have hPoint : (χ.symm x0).val = q.val :=
      Eq.trans (congrArg
        (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier)
        (χ.left_inv hqχ))
        (sublevelToInterior_val h hBoundary d hd q)
    apply hAt.preimage_mem_nhds
    rw [hPoint]
    exact hU
  have hN : ({v : Plane | v ∈ χ.target ∧ 0 < Δ v * σ} ∩
      (fun v : Plane => (χ.symm v).val) ⁻¹' U) ∈ 𝓝 x0 :=
    Filter.inter_mem (Filter.inter_mem (χ.open_target.mem_nhds hx0) hSign) hU0
  obtain ⟨Oset, hOset, hOopen, hxO⟩ := mem_nhds_iff.mp hN
  let O : TopologicalSpace.Opens Plane := ⟨Oset, hOopen⟩
  have hOχ : (O : Set Plane) ⊆ χ.target := fun v hv => (hOset hv).1.1
  have hOpos : ∀ v ∈ (O : Set Plane), 0 < Δ v * σ := fun v hv => (hOset hv).1.2
  let ρ : Plane → Plane := signedCoordinates σ
  let A : Plane ≃L[ℝ] Plane := signedEquiv σ hσ
  let H : HalfPlane ≃ₜ HalfPlane := signedHalfHomeomorph σ hσ
  let χO := (χ.symm.restrOpen (O : Set Plane) O.isOpen).symm
  let ηO := (η.symm.restrOpen (boundaryModel ⁻¹' (O : Set Plane))
    (O.isOpen.preimage boundaryModel.continuous)).symm
  let χ1 := χO.transHomeomorph A.toHomeomorph
  let η1 := ηO.transHomeomorph H
  have hρρ : Function.Involutive ρ := signedCoordinates_involutive σ hσ
  have hHsymmValue : ∀ y : HalfPlane, boundaryModel (H.symm y) = ρ (boundaryModel y) :=
    signedHalfHomeomorph_symm_value σ hσ
  have hρ0 : ρ 0 = 0 := by simp [ρ, signedCoordinates]
  have hρN : ρ normalVector = normalVector := by
    ext i
    fin_cases i <;> simp [ρ, signedCoordinates]
  have hρnormal : ∀ v : Plane, (ρ v) 0 = v 0 := signedCoordinates_normal σ
  have hχ1Source : χ1.source = χ.source ∩ χ ⁻¹' (O : Set Plane) := rfl
  have hχ1Target : χ1.target = ρ '' (O : Set Plane) := by
    ext y
    change (ρ y ∈ χ.target ∧ ρ y ∈ (O : Set Plane)) ↔ y ∈ ρ '' (O : Set Plane)
    constructor
    · intro hy
      exact ⟨ρ y, hy.2, hρρ y⟩
    · rintro ⟨v, hv, rfl⟩
      rw [hρρ v]
      exact ⟨hOχ hv, hv⟩
  have hη1Source : η1.source = η.source ∩
      (fun r : Sublevel h d => χ (j r)) ⁻¹' (O : Set Plane) := by
    ext r
    change (r ∈ η.source ∧ boundaryModel (η r) ∈ (O : Set Plane)) ↔
      r ∈ η.source ∧ χ (j r) ∈ (O : Set Plane)
    constructor
    · rintro ⟨hr, hv⟩
      exact ⟨hr, (hForward r hr) ▸ hv⟩
    · rintro ⟨hr, hv⟩
      exact ⟨hr, (hForward r hr).symm ▸ hv⟩
  have hχ1Value : ∀ p, χ1 p = ρ (χ p) := fun _ => rfl
  have hχ1Inv : ∀ y, χ1.symm y = χ.symm (ρ y) := fun _ => rfl
  have hη1Value : ∀ r, boundaryModel (η1 r) = ρ (boundaryModel (η r)) :=
    fun r => signedHalfHomeomorph_value σ hσ (η r)
  have hη1Inv : ∀ y, η1.symm y =
      η.symm (boundaryModel.symm (ρ (boundaryModel y))) := by
    intro y
    exact congrArg η.symm (signedHalfHomeomorph_symm_model σ hσ y)
  have hηTarget : η1.target = boundaryModel ⁻¹' χ1.target := by
    ext y
    change (H.symm y ∈ η.target ∧ boundaryModel (H.symm y) ∈ (O : Set Plane)) ↔
      ρ (boundaryModel y) ∈ χ.target ∧ ρ (boundaryModel y) ∈ (O : Set Plane)
    simp only [hTarget, Set.mem_preimage, hHsymmValue]
  have hηSource : η1.source = j ⁻¹' χ1.source := by
    rw [hη1Source, hχ1Source]
    ext r
    change (r ∈ η.source ∧ χ (j r) ∈ (O : Set Plane)) ↔
      j r ∈ χ.source ∧ χ (j r) ∈ (O : Set Plane)
    constructor
    · rintro ⟨hr, hv⟩
      refine ⟨?_, hv⟩
      change r ∈ sublevelToInterior h hBoundary d hd ⁻¹' χ.source
      rw [← hSource]
      exact hr
    · rintro ⟨hr, hv⟩
      exact ⟨show r ∈ η.source from hSource.symm ▸ hr, hv⟩
  have hχ1Smooth : ContMDiffOn ordinaryModel ordinaryModel ∞ χ1 χ1.source :=
    A.contDiff.contMDiff.comp_contMDiffOn
      (hχ.mono (fun p hp => hp.1))
  have hχ1InvSmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ χ1.symm χ1.target :=
    hχinv.comp A.symm.contDiff.contMDiff.contMDiffOn (fun y hy => hy.1)
  have hHSmooth : ContMDiff boundaryModel boundaryModel ∞ H :=
    signedHalfHomeomorph_contMDiff σ hσ
  have hHInvSmooth : ContMDiff boundaryModel boundaryModel ∞ H.symm :=
    signedHalfHomeomorph_symm_contMDiff σ hσ
  have hη1Smooth : ContMDiffOn boundaryModel boundaryModel ∞ η1 η1.source :=
    hHSmooth.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hMax).mono (fun r hr => hr.1))
  have hη1InvSmooth : ContMDiffOn boundaryModel boundaryModel ∞ η1.symm η1.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hMax).comp hHInvSmooth.contMDiffOn
      (fun y hy => hy.1)
  have hη1Max : η1 ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) :=
    η1.mem_maximalAtlas_of_contMDiffOn hη1Smooth hη1InvSmooth
  have hForward1 : ∀ r ∈ η1.source, boundaryModel (η1 r) = χ1 (j r) := by
    intro r hr
    rw [hη1Value, hχ1Value, hForward r hr.1]
  have hInverse1 : ∀ y ∈ η1.target, j (η1.symm y) = χ1.symm (boundaryModel y) := by
    intro y hy
    change j (η.symm (H.symm y)) = χ.symm (ρ (boundaryModel y))
    exact Eq.trans (hInverse (H.symm y) hy.1)
      (congrArg χ.symm (hHsymmValue y))
  have hInverseSmooth1 : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun y : HalfPlane => j (η1.symm y)) η1.target :=
    hInverseSmooth.comp hHInvSmooth.contMDiffOn (fun y hy => hy.1)
  have hqχ1 : j q ∈ χ1.source := ⟨hqχ, hxO⟩
  have hqη1 : q ∈ η1.source := by
    rw [hηSource]
    exact hqχ1
  have hOpen1 : IsOpen
      ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' χ1.source) :=
    interior_inclusion_isOpenEmbedding.isOpenMap _ χ1.open_source
  have hU1 : ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) ''
      χ1.source) ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hUχ ⟨p, hp.1, rfl⟩
  have hLe1 : ∀ p ∈ χ1.source,
      h (p : S.core.carrier) ≤ d ↔ 0 ≤ normalCoordinate (χ1 p) := by
    intro p hp
    change h p.val ≤ d ↔ 0 ≤ ρ (χ p) 0
    rw [hρnormal]
    exact hLe p hp.1
  have hCases1 :
      ((h q.val = d ∧ χ1 (j q) = 0 ∧
        ∀ p ∈ χ1.source, normalCoordinate (χ1 p) = d - h (p : S.core.carrier)) ∨
       (h q.val < d ∧ χ1 (j q) = normalVector ∧
        ∀ p ∈ χ1.source, h (p : S.core.carrier) < d ∧
          0 < normalCoordinate (χ1 p))) := by
    rcases hCases with ⟨heq, hzero, hscalar⟩ | ⟨hlt, hn, hstrict⟩
    · left
      refine ⟨heq, ?_, ?_⟩
      · rw [hχ1Value, hzero, hρ0]
      · intro p hp
        change ρ (χ p) 0 = d - h p.val
        rw [hρnormal]
        exact hscalar p hp.1
    · right
      refine ⟨hlt, ?_, ?_⟩
      · rw [hχ1Value, hn, hρN]
      · intro p hp
        have hs := hstrict p hp.1
        refine ⟨hs.1, ?_⟩
        change 0 < ρ (χ p) 0
        rw [hρnormal]
        exact hs.2
  have hContain1 : ∀ r ∈ η1.source, r.val ∈ E.source := by
    intro r hr
    exact hContain (j r) (show j r ∈ χ.source from (hηSource ▸ hr).1)
  let F1 : Plane → Plane := fun v => E.extend boundaryModel (χ1.symm v).val
  have hF1Diff : ∀ y ∈ χ1.target, DifferentiableAt ℝ F1 y := by
    intro y hy
    have hFy : DifferentiableAt ℝ F (ρ y) :=
      (hF.contDiffAt (show χ.target ∈ 𝓝 (ρ y) from χ.open_target.mem_nhds hy.1)).differentiableAt
        (by simp)
    exact hFy.comp y A.toContinuousLinearMap.differentiableAt
  have hJac : ∀ y ∈ χ1.target,
      0 < LinearMap.det (fderiv ℝ F1 y).toLinearMap := by
    intro y hy
    have hFy : DifferentiableAt ℝ F (ρ y) :=
      (hF.contDiffAt (χ.open_target.mem_nhds hy.1)).differentiableAt (by simp)
    have hder : fderiv ℝ F1 y =
        (fderiv ℝ F (ρ y)).comp A.toContinuousLinearMap := by
      exact (fderiv_comp y hFy A.toContinuousLinearMap.differentiableAt).trans
        (congrArg (fun L : Plane →L[ℝ] Plane => (fderiv ℝ F (ρ y)).comp L)
          (A.toContinuousLinearMap.fderiv (x := y)))
    rw [hder]
    change 0 < LinearMap.det
      ((fderiv ℝ F (ρ y)).toLinearMap.comp A.toContinuousLinearMap.toLinearMap)
    rw [LinearMap.det_comp, signedEquiv_det]
    exact hOpos (ρ y) hy.2
  let C : Plane → Plane := fun v =>
    E.extend boundaryModel (((η1.extend boundaryModel).symm v).val)
  have hCF : Set.EqOn C F1 (η1.extend boundaryModel).target := by
    intro x hx
    rw [η1.extend_target] at hx
    have hi := hInverse1 (boundaryModel.symm x) hx.1
    have hix : boundaryModel (boundaryModel.symm x) = x := boundaryModel.right_inv hx.2
    have hv : (η1.symm (boundaryModel.symm x)).val = (χ1.symm x).val := by
      have hiVal := congrArg
        (Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) hi
      change (sublevelToInterior h hBoundary d hd
        (η1.symm (boundaryModel.symm x)) : S.core.carrier) =
          (χ1.symm (boundaryModel (boundaryModel.symm x))).val at hiVal
      rw [sublevelToInterior_val, hix] at hiVal
      exact hiVal
    exact congrArg (E.extend boundaryModel) hv
  have hUnique : UniqueDiffOn ℝ (η1.extend boundaryModel).target := by
    rw [η1.extend_target]
    exact boundaryModel.uniqueDiffOn_preimage η1.open_target
  have hWithin : ∀ x ∈ (η1.extend boundaryModel).target,
      0 < LinearMap.det
        (fderivWithin ℝ C (η1.extend boundaryModel).target x).toLinearMap := by
    intro x hx
    have hxχ : x ∈ χ1.target := by
      rw [η1.extend_target] at hx
      have ht := hηTarget ▸ hx.1
      exact (boundaryModel.right_inv hx.2) ▸ ht
    have hd : fderivWithin ℝ C (η1.extend boundaryModel).target x = fderiv ℝ F1 x := by
      exact (fderivWithin_congr' hCF hx).trans
        (fderivWithin_eq_fderiv (hUnique x hx) (hF1Diff x hxχ))
    rw [hd]
    exact hJac x hxχ
  refine ⟨σ, hσ, O, χ1, η1, hxO, hOχ, hρ0, hρN, hρnormal,
    hχ1Source, hχ1Target, hη1Source, ?_, ?_, ?_, ?_, ?_, hContain1, hJac, hWithin⟩
  · exact fun p _ => hχ1Value p
  · exact fun y _ => hχ1Inv y
  · exact fun r _ => hη1Value r
  · exact fun y _ => hη1Inv y
  · exact ⟨hqχ1, hqη1, hOpen1, hU1, hχ1Smooth, hχ1InvSmooth, hLe1,
      hηSource, hηTarget, hForward1, hInverse1, hInverseSmooth1, hCases1, hη1Max⟩

end KnotHolonomy.ProofExecution20261021.Task0304PositiveScalarNormalRechart
