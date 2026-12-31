import KnotHolonomy.ProofExecution20261113.OriginalRoundUnknotSplitsItsActualSourcePlane
import KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedBoundaryMaps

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
open KnotHolonomy.ProofExecution20261113.OriginalRoundUnknotSplitsItsActualSourcePlane
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalInnerRimExtendsItsActualNormalCoordinates

private theorem inverseDerivative (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (p : E4) (hp : p ∈ e.source) :
    let L := fderiv ℝ e p
    let T := fderiv ℝ e.symm (e p)
    (∀ x, T (L x) = x) ∧ (∀ x, L (T x) = x) := by
  intro L T
  have hL : HasFDerivAt e L p := (he.differentiable (by simp) p).hasFDerivAt
  have hT : HasFDerivAt e.symm T (e p) :=
    ((hi.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)).hasFDerivAt
  have hleft : HasFDerivAt id (T.comp L) p := by
    apply (hT.comp p hL).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with z hz
    exact (e.left_inv hz).symm
  have hright : HasFDerivAt id (L.comp T) (e p) := by
    have hl : HasFDerivAt e L (e.symm (e p)) := by rw [e.left_inv hp]; exact hL
    apply (hl.comp (e p) hT).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with z hz
    exact (e.right_inv hz).symm
  exact ⟨fun x => congrArg (fun A : E4 →L[ℝ] E4 => A x) (hleft.unique (hasFDerivAt_id p)),
    fun x => congrArg (fun A : E4 →L[ℝ] E4 => A x) (hright.unique (hasFDerivAt_id (e p)))⟩

private theorem orientedPlaneDerivative {K : Representative} (d : ImmersedDisk K)
    (g : PunctureGeometry d) (u a : E2) :
    fderiv ℝ g.chart (sourcePlane u) (sourcePlane a) = fderiv ℝ d.map (g.center + u) a := by
  have h1 := (g.smooth.differentiable (by simp) (sourcePlane u)).hasFDerivAt.comp u
    (sourcePlane.hasFDerivAt (x := u))
  have h2 := (d.smooth.differentiable (by simp) (g.center + u)).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_add g.center)
  have h3 := h1.congr_of_eventuallyEq
    (show (d.map ∘ fun z => g.center + z) =ᶠ[𝓝 u] (g.chart ∘ sourcePlane) from
      Filter.Eventually.of_forall fun z => (g.plane z).symm)
  exact congrArg (fun A : E2 →L[ℝ] E4 => A a) (h3.unique h2)

theorem the_actual_inner_rim_extends_its_nonzero_normal_coordinates :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let g := punctureGeometry d
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let A := fun p => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (w : E2 → E2) (R : E4 →L[ℝ] E2),
      (∀ u, w u = R (fderiv ℝ g.chart.symm (d.map (g.center + u))
        (F (g.center + u) (basis2 0)))) ∧
      (∀ u ∈ Metric.closedBall (0 : E2) g.radius, ContDiffAt ℝ ∞ w u ∧ w u ≠ 0 ∧
        ∀ (s : Circle) (v : E2),
          (A (g.center + u)).mkQ (fderiv ℝ g.chart (sourcePlane u)
            (normalDirectionsCLM unknotRepresentative s v)) =
          (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ v = w u) ∧
      0 < g.radius ∧
      ∀ s : Circle,
        let u := g.radius • circlePoint s
        let p : E2 := (innerSourceCircle d s : E2)
        p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
        ∀ v : E2,
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
          (A p).mkQ (F p (basis2 0)) ↔ v = g.radius⁻¹ • w u := by
  intro K d g F A
  obtain ⟨_,R,hRead,hKer,_⟩ := the_round_unknot_splits_its_actual_source_plane 1
  obtain ⟨D,hD⟩ := (original_immersed_disk_has_its_actual_positive_radial_normal_frame d).choose_spec
  let w := fun u => R (fderiv ℝ g.chart.symm (d.map (g.center + u)) (F (g.center + u) (basis2 0)))
  have hAll (u : E2) (hu : u ∈ Metric.closedBall (0 : E2) g.radius) :
      ContDiffAt ℝ ∞ w u ∧ w u ≠ 0 ∧ ∀ (s : Circle) (v : E2),
        (A (g.center + u)).mkQ (fderiv ℝ g.chart (sourcePlane u)
          (normalDirectionsCLM unknotRepresentative s v)) =
        (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ v = w u := by
    let p := g.center + u
    have hp : p ∈ closedD2 := by
      apply interiorD2_subset_closedD2
      apply g.source_ball
      simpa [p,Metric.mem_closedBall,dist_eq_norm] using hu
    have hsu : sourcePlane u ∈ g.chart.source := by
      apply g.chart_ball
      simpa [Metric.mem_closedBall] using hu
    have ht : d.map p ∈ g.chart.target := by
      rw [show d.map p = g.chart (sourcePlane u) from (g.plane u).symm]
      exact g.chart.map_source hsu
    obtain ⟨hf,_,hn,hleft,_,_⟩ := hD p hp
    have hF : ContDiffAt ℝ ∞ F p := hf
    have hAdd : ContDiffAt ℝ ∞ (fun z => g.center + z) u := contDiffAt_const.add contDiffAt_id
    have hI := (g.smooth_symm.contDiffAt (g.chart.open_target.mem_nhds ht)).fderiv_right
      (m := ∞) (by simp)
    have hw : ContDiffAt ℝ ∞ w u :=
      R.contDiff.contDiffAt.comp u ((hI.comp u (d.smooth.contDiffAt.comp u hAdd)).clm_apply
        ((hF.comp u hAdd).clm_apply contDiffAt_const))
    let L := fderiv ℝ g.chart (sourcePlane u)
    let T := fderiv ℝ g.chart.symm (d.map p)
    have hi : (∀ x, T (L x) = x) ∧ (∀ x, L (T x) = x) := by
      dsimp only [T,p]
      rw [← g.plane u]
      exact inverseDerivative g.chart g.smooth g.smooth_symm _ hsu
    have hk (x : E4) : R (T x) = 0 ↔ x ∈ A p := by
      rw [hKer]
      constructor
      · rintro ⟨a,ha⟩
        change sourcePlane a = T x at ha
        refine ⟨a,?_⟩
        exact (orientedPlaneDerivative d g u a).symm.trans
          ((congrArg L ha).trans (hi.2 x))
      · rintro ⟨a,rfl⟩
        refine ⟨a,?_⟩
        exact (hi.1 (sourcePlane a)).symm.trans
          (congrArg T (orientedPlaneDerivative d g u a))
    refine ⟨hw,?_,?_⟩
    · intro hz
      have hm : F p (basis2 0) ∈ A p := (hk _).mp hz
      have ho : F p (basis2 0) ∈ (A p)ᗮ := hn _
      have hnz : F p (basis2 0) = 0 := inner_self_eq_zero.mp (ho _ hm)
      have he : D p (F p (basis2 0)) = basis2 0 := hleft _
      rw [hnz,map_zero] at he
      have bad := congrArg (fun x : E2 => x 0) he
      simp [basis2] at bad
    · intro s v
      let b := normalDirectionsCLM unknotRepresentative s v
      change (A p).mkQ (L b) = (A p).mkQ (F p (basis2 0)) ↔ v = w u
      rw [show (A p).mkQ (L b) = (A p).mkQ (F p (basis2 0)) ↔
        L b - F p (basis2 0) ∈ A p from Submodule.Quotient.eq (A p)]
      rw [← hk,map_sub,hi.1,map_sub,sub_eq_zero]
      exact congrArg (fun x => x = w u) (hRead s v) |>.to_iff
  refine ⟨w,R,fun _ => rfl,hAll,g.radius_pos,?_⟩
  intro s u p
  have hu : u ∈ Metric.closedBall (0 : E2) g.radius := by
    simp [Metric.mem_closedBall,u,norm_smul,Real.norm_eq_abs,abs_of_pos g.radius_pos]
  refine ⟨rfl,hu,?_⟩
  intro v
  let a := ambientKnot unknotRepresentative s
  let b := normalDirectionsCLM unknotRepresentative s v
  have hd := (g.smooth.differentiable (by simp) (g.radius • a)).hasFDerivAt.comp a
    ((hasFDerivAt_id (𝕜 := ℝ) a).const_smul g.radius)
  have hev : fderiv ℝ (fun x : E4 => g.chart (g.radius • x)) a b =
      fderiv ℝ g.chart (sourcePlane u)
        (normalDirectionsCLM unknotRepresentative s (g.radius • v)) := by
    rw [map_smul (normalDirectionsCLM unknotRepresentative s) g.radius v,show sourcePlane u = g.radius • a from by
      dsimp only [u,a]; rw [map_smul,sourcePlane_circlePoint]]
    exact congrArg (fun L : E4 →L[ℝ] E4 => L b) hd.fderiv
  change (A (g.center + u)).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x)) a b) =
    (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ _
  rw [hev,(hAll u hu).2.2]
  constructor
  · intro h
    rw [← h,inv_smul_smul₀ g.radius_pos.ne']
  · intro h
    rw [h,smul_inv_smul₀ g.radius_pos.ne']

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let g := punctureGeometry d
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let A := fun p => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (w : E2 → E2) (R : E4 →L[ℝ] E2),
      (∀ u, w u = R (fderiv ℝ g.chart.symm (d.map (g.center + u))
        (F (g.center + u) (basis2 0)))) ∧
      (∀ u ∈ Metric.closedBall (0 : E2) g.radius, ContDiffAt ℝ ∞ w u ∧ w u ≠ 0 ∧
        ∀ (s : Circle) (v : E2),
          (A (g.center + u)).mkQ (fderiv ℝ g.chart (sourcePlane u)
            (normalDirectionsCLM unknotRepresentative s v)) =
          (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ v = w u) ∧
      0 < g.radius ∧
      ∀ s : Circle,
        let u := g.radius • circlePoint s
        let p : E2 := (innerSourceCircle d s : E2)
        p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
        ∀ v : E2,
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
          (A p).mkQ (F p (basis2 0)) ↔ v = g.radius⁻¹ • w u := the_actual_inner_rim_extends_its_nonzero_normal_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalInnerRimExtendsItsActualNormalCoordinates
