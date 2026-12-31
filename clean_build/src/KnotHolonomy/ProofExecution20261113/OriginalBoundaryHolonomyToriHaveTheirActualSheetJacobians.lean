import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothSheetPartition
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Set Filter Function Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff Topology BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians

private def sheetCoordinatesLinear : (ℝ × ℂ) ≃ₗ[ℝ] R3 where
  toFun p := ![p.1, p.2.re, p.2.im]
  invFun x := (x 0, ⟨x 1, x 2⟩)
  left_inv p := Prod.ext rfl (Complex.ext rfl rfl)
  right_inv x := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' a p := by
    funext i
    fin_cases i
    · rfl
    · change (a • p.2).re = a * p.2.re
      exact Complex.smul_re _ _
    · change (a • p.2).im = a * p.2.im
      exact Complex.smul_im _ _

private theorem sheetCoordinates_volume :
    MeasurePreserving (fun p : ℝ × ℂ => ![p.1, p.2.re, p.2.im])
      (volume : Measure (ℝ × ℂ)) (volume : Measure R3) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  have hQ : MeasurePreserving q.symm :=
    MeasurePreserving.symm q (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hProd := (MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi
  have h := hQ.comp hProd
  have hEq : (fun p : ℝ × ℂ => ![p.1, p.2.re, p.2.im]) =
      q.symm ∘ Prod.map id Complex.measurableEquivPi := by
    funext p i
    fin_cases i <;> rfl
  rw [hEq]
  exact h

private theorem inverse_determinant_pos {F G : R3 → R3} {U T : Set R3}
    (hU : IsOpen U) (hT : IsOpen T) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G T)
    (hInv : ∀ y ∈ T, G y ∈ U ∧ F (G y) = y) (y : R3) (hy : y ∈ T) :
    0 < |LinearMap.det (fderiv ℝ G y).toLinearMap| := by
  have hDiffF : DifferentiableAt ℝ F (G y) :=
    (hF.differentiableOn (by simp) (G y) (hInv y hy).1).differentiableAt
      (hU.mem_nhds (hInv y hy).1)
  have hDiffG : DifferentiableAt ℝ G y :=
    (hG.differentiableOn (by simp) y hy).differentiableAt (hT.mem_nhds hy)
  have hComp := hDiffF.hasFDerivAt.comp y hDiffG.hasFDerivAt
  have hId : F ∘ G =ᶠ[nhds y] id := by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact (hInv z hz).2
  have hDer := (hComp.congr_of_eventuallyEq hId.symm).unique (hasFDerivAt_id y)
  have hDet := congrArg (fun L : R3 →L[ℝ] R3 => LinearMap.det L.toLinearMap) hDer
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hDet
  change _ * _ = LinearMap.det (LinearMap.id : R3 →ₗ[ℝ] R3) at hDet
  rw [LinearMap.det_id] at hDet
  apply abs_pos.mpr
  intro h
  rw [h, mul_zero] at hDet
  exact zero_ne_one hDet

private theorem measure_pushforward_of_inverse_sheets {F G : R3 → R3} {U T : Set R3}
    (hU : IsOpen U) (hT : IsOpen T) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G T)
    (hLeft : ∀ x ∈ U, F x ∈ T ∧ G (F x) = x) (hRight : ∀ y ∈ T, G y ∈ U ∧ F (G y) = y) :
    Measure.map F ((volume : Measure R3).restrict U) =
      ((volume : Measure R3).restrict T).withDensity
        (fun y => ENNReal.ofReal |LinearMap.det (fderiv ℝ G y).toLinearMap|) := by
  let ν := ((volume : Measure R3).restrict T).withDensity
    (fun y => ENNReal.ofReal |LinearMap.det (fderiv ℝ G y).toLinearMap|)
  have hImage : G '' T = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hRight y hy).1
    · intro hx
      exact ⟨F x, (hLeft x hx).1, (hLeft x hx).2⟩
  have hInj : InjOn G T := by
    intro y hy z hz heq
    calc
      y = F (G y) := (hRight y hy).2.symm
      _ = F (G z) := congrArg F heq
      _ = z := (hRight z hz).2
  have hGder (y : R3) (hy : y ∈ T) : HasFDerivWithinAt G (fderiv ℝ G y) T y :=
    ((hG.differentiableOn (by simp) y hy).differentiableAt (hT.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
  have hMap : Measure.map G ν = (volume : Measure R3).restrict U := by
    dsimp only [ν]
    rw [map_withDensity_abs_det_fderiv_eq_addHaar volume hT.measurableSet.nullMeasurableSet hGder hInj,
      hImage]
  have hνac : ν ≪ (volume : Measure R3).restrict T := withDensity_absolutelyContinuous _ _
  have hFmeas : AEMeasurable F (Measure.map G ν) :=
    hMap.symm ▸ hF.continuousOn.aemeasurable hU.measurableSet
  have hGmeas : AEMeasurable G ν :=
    (hG.continuousOn.aemeasurable hT.measurableSet).mono_ac hνac
  have hFG : F ∘ G =ᵐ[ν] id := by
    have hIn : ∀ᵐ y ∂ν, y ∈ T := hνac.ae_le (ae_restrict_mem hT.measurableSet)
    filter_upwards [hIn] with y hy
    exact (hRight y hy).2
  rw [← hMap, AEMeasurable.map_map_of_aemeasurable hFmeas hGmeas, Measure.map_congr hFG, Measure.map_id]

theorem the_same_original_boundary_holonomy_tori_have_their_actual_sheet_jacobians :
let D := ℝ × ℂ
  let R3 := KnotHolonomy.Dots.Development.SphereIntegration.R3
  ∃ L : D ≃L[ℝ] R3,
    (∀ tz : D, L tz = ![tz.1, tz.2.re, tz.2.im]) ∧
    (∀ x : R3, L.symm x = (x 0, ⟨x 1, x 2⟩)) ∧
    MeasurePreserving L (volume : Measure D) (volume : Measure R3) ∧
    ∀ (K : Representative) (P : IntrinsicGenerator K) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
      ∀ (z₀ : Circle) (i : Fin P.arity),
        let q := P.tori.q i
        let A := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
        let E := complementCoordinateDiffeomorph K z₀
        let e := complementCoordinates K z₀
        ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph D (Complement K))
          (w : Fin n → D → ℝ),
          (∀ j, Set.EqOn (H j) q (H j).source ∧
            ContDiff ℝ ∞ (w j) ∧ HasCompactSupport (w j) ∧ tsupport (w j) ⊆ (H j).source ∧
            ∀ tz : D, w j tz ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ tz ∈ A, ∑ j : Fin n, w j tz = 1) ∧
          ∀ j : Fin n,
            let U := {x : R3 | L.symm x ∈ (H j).source}
            let T := e '' (H j).target
            let F := fun x : R3 => e (q (L.symm x))
            let G := fun y : R3 => if h : y ∈ complementCoordinateOpen K z₀ then
              L ((H j).symm (E.symm ⟨y,h⟩)) else 0
            IsOpen U ∧ IsOpen T ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ G T ∧
            (∀ x ∈ U, F x ∈ T ∧ G (F x) = x) ∧
            (∀ y ∈ T, G y ∈ U ∧ F (G y) = y) ∧
            (∀ y ∈ T, 0 < |LinearMap.det (fderiv ℝ G y).toLinearMap|) ∧
            Measure.map F ((volume : Measure R3).restrict U) =
              ((volume : Measure R3).restrict T).withDensity
                (fun y => ENNReal.ofReal |LinearMap.det (fderiv ℝ G y).toLinearMap|) := by
  intro D R3
  let L : D ≃L[ℝ] R3 := sheetCoordinatesLinear.toContinuousLinearEquiv
  refine ⟨L, fun _ => rfl, fun _ => rfl, sheetCoordinates_volume, ?_⟩
  intro K P ρ hρ hρ₁ z₀ i q A E e
  obtain ⟨n, H, w, _, hSheets, hPartition, _⟩ := KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothSheetPartition.the_same_original_boundary_holonomy_tori_have_their_actual_smooth_sheet_partition.{0} K P ρ hρ hρ₁ i
  refine ⟨n, H, w, ?_, hPartition, ?_⟩
  · intro j
    rcases hSheets j with ⟨_, heq, _, _, _, _, hs, hc, hsupp, hrange⟩
    exact ⟨heq, hs, hc, hsupp, hrange⟩
  intro j U T F G
  let O := complementCoordinateOpen K z₀
  obtain ⟨_, heq, hQ, hInvQ, hQRight, hQLeft, _, _, _, _⟩ := hSheets j
  have hU : IsOpen U := (H j).open_source.preimage L.symm.continuous
  have heOpen : IsOpenMap e :=
    O.isOpen.isOpenMap_subtype_val.comp E.toHomeomorph.isOpenMap
  have hT : IsOpen T := heOpen _ (H j).open_target
  have hTO (y : R3) (hy : y ∈ T) : y ∈ O := by
    rcases hy with ⟨p, _, rfl⟩
    exact complementCoordinates_mem K z₀ p
  have hTarget (y : R3) (hy : y ∈ T) : E.symm ⟨y, hTO y hy⟩ ∈ (H j).target := by
    rcases hy with ⟨p, hp, rfl⟩
    change E.symm (E p) ∈ (H j).target
    rw [E.symm_apply_apply]
    exact hp
  have hGFormula (y : R3) (hy : y ∈ O) : G y = L ((H j).symm (E.symm ⟨y, hy⟩)) := by
    have hy' : y ∈ complementCoordinateOpen K z₀ := hy
    simp only [G, dite_eq_left hy']
  have hF : ContDiffOn ℝ ∞ F U := by
    apply ContMDiffOn.contDiffOn
    intro x hx
    have hqAt : ContMDiffAt 𝓘(ℝ, D) (𝓡 3) ∞ q (L.symm x) :=
      (hQ (L.symm x) hx).contMDiffAt ((H j).open_source.mem_nhds hx)
    have hLAt : ContMDiffAt 𝓘(ℝ, R3) 𝓘(ℝ, D) ∞ L.symm x :=
      L.symm.contDiff.contMDiff.contMDiffAt
    exact ((complementCoordinates_contMDiff K z₀).contMDiffAt.comp x
      (hqAt.comp x hLAt)).contMDiffWithinAt
  have hG : ContDiffOn ℝ ∞ G T := by
    apply ContMDiffOn.contDiffOn
    intro y hy
    let yO : O := ⟨y, hTO y hy⟩
    have hGEq : (fun z : O => G z) = fun z => L ((H j).symm (E.symm z)) := by
      funext z
      exact hGFormula z z.property
    have hGAt : ContMDiffAt 𝓘(ℝ, R3) 𝓘(ℝ, R3) ∞ (fun z : O => G z) yO := by
      rw [hGEq]
      have hp := hTarget y hy
      have hInvAt : ContMDiffAt (𝓡 3) 𝓘(ℝ, D) ∞ (H j).symm (E.symm yO) :=
        (hInvQ _ hp).contMDiffAt ((H j).open_target.mem_nhds hp)
      exact L.contDiff.contMDiff.contMDiffAt.comp yO
        (hInvAt.comp yO E.symm.contMDiff.contMDiffAt)
    exact (contMDiffAt_subtype_iff.mp hGAt).contMDiffWithinAt
  have hLeft (x : R3) (hx : x ∈ U) : F x ∈ T ∧ G (F x) = x := by
    have hEq : (H j) (L.symm x) = q (L.symm x) := heq hx
    have hp : q (L.symm x) ∈ (H j).target := by
      rw [← hEq]
      exact (H j).map_source hx
    refine ⟨⟨q (L.symm x), hp, rfl⟩, ?_⟩
    rw [hGFormula (F x) (complementCoordinates_mem K z₀ _)]
    change L ((H j).symm (E.symm (E (q (L.symm x))))) = x
    have hQR : (H j).symm (q (L.symm x)) = L.symm x := hQLeft _ hx
    rw [E.symm_apply_apply, hQR, L.apply_symm_apply]
  have hRight (y : R3) (hy : y ∈ T) : G y ∈ U ∧ F (G y) = y := by
    let yO : O := ⟨y, hTO y hy⟩
    have hp := hTarget y hy
    rw [hGFormula y (hTO y hy)]
    constructor
    · change L.symm (L ((H j).symm (E.symm yO))) ∈ (H j).source
      rw [L.symm_apply_apply]
      exact (H j).map_target hp
    · change e (q (L.symm (L ((H j).symm (E.symm yO))))) = y
      have hQR : q ((H j).symm (E.symm yO)) = E.symm yO := hQRight _ hp
      rw [L.symm_apply_apply, hQR]
      exact congrArg Subtype.val (E.apply_symm_apply yO)
  exact ⟨hU, hT, hF, hG, hLeft, hRight, inverse_determinant_pos hU hT hF hG hRight,
    measure_pushforward_of_inverse_sheets hU hT hF hG hLeft hRight⟩

#print axioms the_same_original_boundary_holonomy_tori_have_their_actual_sheet_jacobians

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians
