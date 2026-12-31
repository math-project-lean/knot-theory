import KnotHolonomy.ProofExecution20261021.Task0304PositiveScalarNormalRechart
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
open Set Function Manifold IsManifold
open scoped Manifold ContDiff _root_.Topology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelPositiveOverlap
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceRegularSublevelAtlas

/-- Smoothness on the actual full extended target; the inverse is only used
within that target, and the inclusion is the original subtype inclusion. -/
private theorem full_target_inclusion_contDiffOn
    (S : CompactOrientedSurface.{u})
    (h : C^∞⟮boundaryModel,S.core.carrier;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ p : S.core.carrier, boundaryModel.IsBoundaryPoint p → h p = 1)
    (d : ℝ) (hd : d < 1)
    (hRegular : ∀ p : S.core.carrier, h p = d → ¬IsCritical h p)
    (η : OpenPartialHomeomorph (Sublevel h d) HalfPlane)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    η ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) →
    E ∈ S.core.orientation.charts →
    (∀ r ∈ η.source, r.val ∈ E.source) →
    ContDiffOn ℝ ∞
      (fun v : Plane => E.extend boundaryModel
        (((η.extend boundaryModel).symm v).val))
      (η.extend boundaryModel).target := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  have : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  intro hη hE hContain
  have hInv : ContMDiffOn ordinaryModel boundaryModel ∞
      (η.extend boundaryModel).symm (η.extend boundaryModel).target := by
    rw [η.extend_target']
    exact contMDiffOn_extend_symm hη
  have hInc : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : Sublevel h d → S.core.carrier) :=
    native_sublevel_original_inclusion_contMDiff h hBoundary d hd hRegular
  have hBase : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun v : Plane => ((η.extend boundaryModel).symm v).val)
      (η.extend boundaryModel).target :=
    hInc.comp_contMDiffOn hInv
  have hFinal : ContMDiffOn ordinaryModel ordinaryModel ∞
      (fun v : Plane => E.extend boundaryModel
        (((η.extend boundaryModel).symm v).val))
      (η.extend boundaryModel).target := by
    apply (E.contMDiffOn_extend (S.core.orientation.smooth hE)).comp hBase
    intro v hv
    have hq : (η.extend boundaryModel).symm v ∈ η.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using
        (η.extend boundaryModel).map_target hv
    exact hContain _ hq
  exact hFinal.contDiffOn

theorem native_sublevel_transition_positive_of_given_inclusion_charts
    (S : CompactOrientedSurface.{u})
    (h : C^∞⟮boundaryModel,S.core.carrier;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ p : S.core.carrier, boundaryModel.IsBoundaryPoint p → h p = 1)
    (d : ℝ) (hd : d < 1)
    (hRegular : ∀ p : S.core.carrier, h p = d → ¬IsCritical h p) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ∀ (ηi ηj : OpenPartialHomeomorph (Sublevel h d) HalfPlane)
      (Ei Ej : OpenPartialHomeomorph S.core.carrier HalfPlane),
      ηi ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) →
      ηj ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) →
      Ei ∈ S.core.orientation.charts → Ej ∈ S.core.orientation.charts →
      (∀ r ∈ ηi.source, r.val ∈ Ei.source) →
      (∀ r ∈ ηj.source, r.val ∈ Ej.source) →
      (∀ x ∈ (ηi.extend boundaryModel).target,
        0 < LinearMap.det
          (fderivWithin ℝ
            (fun v : Plane => Ei.extend boundaryModel
              (((ηi.extend boundaryModel).symm v).val))
            (ηi.extend boundaryModel).target x).toLinearMap) →
      (∀ y ∈ (ηj.extend boundaryModel).target,
        0 < LinearMap.det
          (fderivWithin ℝ
            (fun v : Plane => Ej.extend boundaryModel
              (((ηj.extend boundaryModel).symm v).val))
            (ηj.extend boundaryModel).target y).toLinearMap) →
      ∀ x ∈ (boundaryModel.extendCoordChange ηi ηj).source,
        0 < LinearMap.det (transitionDerivative ηi ηj x).toLinearMap := by
  classical
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  have : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  intro ηi ηj Ei Ej hηi hηj hEi hEj hContainI hContainJ hJI hJJ x hx
  let Ui : Set Plane := (ηi.extend boundaryModel).target
  let Uj : Set Plane := (ηj.extend boundaryModel).target
  let G : PartialEquiv Plane Plane := boundaryModel.extendCoordChange ηi ηj
  let Z : Set Plane := G.source
  let T : PartialEquiv Plane Plane := boundaryModel.extendCoordChange Ei Ej
  let Ci : Plane → Plane := fun v =>
    Ei.extend boundaryModel (((ηi.extend boundaryModel).symm v).val)
  let Cj : Plane → Plane := fun v =>
    Ej.extend boundaryModel (((ηj.extend boundaryModel).symm v).val)
  have hDom : ∀ y ∈ Z,
      y ∈ Ui ∧ (ηi.extend boundaryModel).symm y ∈ ηj.source := by
    intro y hy
    change y ∈ (ηi.extend boundaryModel).target ∧
      (ηi.extend boundaryModel).symm y ∈ (ηj.extend boundaryModel).source at hy
    exact ⟨hy.1, by simpa only [OpenPartialHomeomorph.extend_source] using hy.2⟩
  have hZUi : Z ⊆ Ui := fun y hy => (hDom y hy).1
  have hMapsG : Set.MapsTo G Z Uj := by
    intro y hy
    have hqj : (ηi.extend boundaryModel).symm y ∈
        (ηj.extend boundaryModel).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (hDom y hy).2
    exact (ηj.extend boundaryModel).map_source hqj
  have hMapsCi : Set.MapsTo Ci Z T.source := by
    intro y hy
    let q : Sublevel h d := (ηi.extend boundaryModel).symm y
    have hqi : q ∈ ηi.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using
        (ηi.extend boundaryModel).map_target (hDom y hy).1
    have hqj : q ∈ ηj.source := (hDom y hy).2
    change Ei.extend boundaryModel q.val ∈
      (boundaryModel.extendCoordChange Ei Ej).source
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨q.val, ⟨hContainI q hqi, hContainJ q hqj⟩, rfl⟩
  have hEq : Set.EqOn (Cj ∘ G) (T ∘ Ci) Z := by
    intro y hy
    let q : Sublevel h d := (ηi.extend boundaryModel).symm y
    have hqi : q ∈ ηi.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using
        (ηi.extend boundaryModel).map_target (hDom y hy).1
    have hqj : q ∈ (ηj.extend boundaryModel).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (hDom y hy).2
    have hqEi : q.val ∈ (Ei.extend boundaryModel).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using hContainI q hqi
    change Ej.extend boundaryModel
        (((ηj.extend boundaryModel).symm ((ηj.extend boundaryModel) q)).val) =
      Ej.extend boundaryModel
        ((Ei.extend boundaryModel).symm ((Ei.extend boundaryModel) q.val))
    rw [(ηj.extend boundaryModel).left_inv hqj,
      (Ei.extend boundaryModel).left_inv hqEi]
  have hCiSmooth : ContDiffOn ℝ ∞ Ci Ui :=
    full_target_inclusion_contDiffOn S h hBoundary d hd hRegular ηi Ei
      hηi hEi hContainI
  have hCjSmooth : ContDiffOn ℝ ∞ Cj Uj :=
    full_target_inclusion_contDiffOn S h hBoundary d hd hRegular ηj Ej
      hηj hEj hContainJ
  have hGSmooth : ContDiffOn ℝ ∞ G Z :=
    boundaryModel.contDiffOn_extendCoordChange hηi hηj
  have hTSmooth : ContDiffOn ℝ ∞ T T.source :=
    boundaryModel.contDiffOn_extendCoordChange
      (S.core.orientation.smooth hEi) (S.core.orientation.smooth hEj)
  let dCi : Plane →L[ℝ] Plane := fderivWithin ℝ Ci Ui x
  let dCj : Plane →L[ℝ] Plane := fderivWithin ℝ Cj Uj (G x)
  let dG : Plane →L[ℝ] Plane := fderivWithin ℝ G Z x
  let dT : Plane →L[ℝ] Plane := fderivWithin ℝ T T.source (Ci x)
  have hxZ : x ∈ Z := hx
  have hCiHas : HasFDerivWithinAt Ci dCi Ui x :=
    (hCiSmooth.differentiableOn (by simp) x (hZUi hxZ)).hasFDerivWithinAt
  have hCjHas : HasFDerivWithinAt Cj dCj Uj (G x) :=
    (hCjSmooth.differentiableOn (by simp) (G x) (hMapsG hxZ)).hasFDerivWithinAt
  have hGHas : HasFDerivWithinAt G dG Z x :=
    (hGSmooth.differentiableOn (by simp) x hxZ).hasFDerivWithinAt
  have hTHas : HasFDerivWithinAt T dT T.source (Ci x) :=
    (hTSmooth.differentiableOn (by simp) (Ci x) (hMapsCi hxZ)).hasFDerivWithinAt
  have hL : HasFDerivWithinAt (Cj ∘ G) (dCj.comp dG) Z x :=
    hCjHas.comp x hGHas hMapsG
  have hR : HasFDerivWithinAt (T ∘ Ci) (dT.comp dCi) Z x :=
    hTHas.comp x (hCiHas.mono hZUi) hMapsCi
  have hUnique : UniqueDiffOn ℝ Z :=
    boundaryModel.uniqueDiffOn_extendCoordChange_source (e := ηi) (e' := ηj)
  have hCoeff : dCj.comp dG = dT.comp dCi :=
    (hUnique x hxZ).eq hL (hR.congr' hEq hxZ)
  have hDet :
      LinearMap.det dCj.toLinearMap * LinearMap.det dG.toLinearMap =
        LinearMap.det dT.toLinearMap * LinearMap.det dCi.toLinearMap := by
    have heq := congrArg
      (fun L : Plane →L[ℝ] Plane => LinearMap.det L.toLinearMap) hCoeff
    change LinearMap.det (dCj.toLinearMap.comp dG.toLinearMap) =
      LinearMap.det (dT.toLinearMap.comp dCi.toLinearMap) at heq
    simpa only [LinearMap.det_comp] using heq
  have hCiPos : 0 < LinearMap.det dCi.toLinearMap := hJI x (hZUi hxZ)
  have hCjPos : 0 < LinearMap.det dCj.toLinearMap := hJJ (G x) (hMapsG hxZ)
  have hTPos : 0 < LinearMap.det dT.toLinearMap :=
    S.core.orientation.positive Ei hEi Ej hEj (Ci x) (hMapsCi hxZ)
  have hProductPos :
      0 < LinearMap.det dCj.toLinearMap * LinearMap.det dG.toLinearMap := by
    rw [hDet]
    exact mul_pos hTPos hCiPos
  change 0 < LinearMap.det dG.toLinearMap
  exact (mul_pos_iff_of_pos_left hCjPos).mp hProductPos

end KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelPositiveOverlap
