import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
import KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Set Function Filter _root_.Topology Manifold IsManifold
open scoped Manifold ContDiff

noncomputable section
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarJacobianNonzero

open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse SurfaceOuterCollar SurfaceBoundaryAtlas
open SurfaceNativeDiskRecognition
open Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
open Task0304NativeSeamPlaneDifferential Task0304NativeCircleChartClockFactor

/-- The actual inclusion of an open subset of the given surface is smooth. -/
private theorem opens_subtype_val_mdifferentiableAt
    (S : CompactOrientedSurface.{u})
    (U : TopologicalSpace.Opens S.core.carrier) (v : U) :
    MDifferentiableAt boundaryModel boundaryModel
      (Subtype.val : U → S.core.carrier) v := by
  have h : ContMDiffAt boundaryModel boundaryModel ∞
      (Subtype.val : U → S.core.carrier) v :=
    (contMDiff_subtype_val (I := boundaryModel) (n := ∞) (U := U)).contMDiffAt
  exact h.mdifferentiableAt (by simp)

/-- The actual open-subset inclusion has injective manifold differential.
Its tangent spaces retain their actual subtype and surface basepoint tags. -/
private theorem opens_subtype_val_mfderiv_injective
    (S : CompactOrientedSurface.{u})
    (U : TopologicalSpace.Opens S.core.carrier) (v : U) :
    Function.Injective
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : U → S.core.carrier) v) := by
  let e : OpenPartialHomeomorph U S.core.carrier :=
    U.openPartialHomeomorphSubtypeCoe ⟨v⟩
  have hsource : ∀ w : U, w ∈ e.source := by
    intro w
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      Set.mem_univ]
  have hrestrict :
      (fun w : U => e.symm (w : S.core.carrier)) = (fun w : U => w) := by
    funext w
    change e.symm (e w) = w
    exact e.left_inv (hsource w)
  have hinverse : ∀ w : U,
      ContMDiffAt boundaryModel boundaryModel ∞ e.symm (w : S.core.carrier) := by
    intro w
    apply (contMDiffAt_subtype_iff (I := boundaryModel) (I' := boundaryModel)
      (n := ∞) (U := U) (f := e.symm) (x := w)).mp
    change ContMDiffAt boundaryModel boundaryModel ∞
      (fun w : U => e.symm (w : S.core.carrier)) w
    rw [hrestrict]
    exact contMDiffAt_id
  have he : e.MDifferentiable boundaryModel boundaryModel := by
    constructor
    · intro w hw
      change MDifferentiableWithinAt boundaryModel boundaryModel
        (Subtype.val : U → S.core.carrier) e.source w
      exact (opens_subtype_val_mdifferentiableAt S U w).mdifferentiableWithinAt
    · intro x hx
      have hxU : x ∈ (U : Set S.core.carrier) := by
        simpa only [e,
          TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using! hx
      exact ((hinverse ⟨x, hxU⟩).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  change Function.Injective (mfderiv boundaryModel boundaryModel e v)
  exact he.mfderiv_injective (hsource v)


/-- The actual native chart of an open subset of the real line has scalar value val. -/
private theorem opens_real_extChartAt_apply_for_product
    (T : TopologicalSpace.Opens ℝ) (c s : T) :
    extChartAt 𝓘(ℝ) c s = (s : ℝ) := by
  rw [extChartAt_coe, modelWithCornersSelf_coe]
  change (chartAt ℝ c) s = (s : ℝ)
  rw [TopologicalSpace.Opens.chartAt_eq]
  change (chartAt ℝ (c : ℝ)) (s : ℝ) = (s : ℝ)
  rw [chartAt_self_eq]
  rfl

/-- Every point of T lies in every one of its actual native chart sources. -/
private theorem opens_real_extChartAt_mem_source_for_product
    (T : TopologicalSpace.Opens ℝ) (c s : T) :
    s ∈ (extChartAt 𝓘(ℝ) c).source := by
  rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]
  change (s : ℝ) ∈ (chartAt ℝ (c : ℝ)).source
  rw [chartAt_self_eq]
  exact Set.mem_univ _

/-- Forward coordinates of the same actual Circle times open-real product chart. -/
private theorem circle_opens_real_extChartAt_apply
    (T : TopologicalSpace.Opens ℝ) (p : _root_.Circle × T)
    (w : _root_.Circle) (s : T) :
    extChartAt ((𝓡 1).prod 𝓘(ℝ)) p (w, s) =
      ((extChartAt (𝓡 1) p.1) w, (s : ℝ)) := by
  rw [extChartAt_prod]
  change ((extChartAt (𝓡 1) p.1) w, (extChartAt 𝓘(ℝ) p.2) s) =
    ((extChartAt (𝓡 1) p.1) w, (s : ℝ))
  rw [opens_real_extChartAt_apply_for_product]

/-- The product source condition reduces to the actual Circle chart source condition. -/
private theorem circle_opens_real_extChartAt_mem_source
    (T : TopologicalSpace.Opens ℝ) (p : _root_.Circle × T)
    (w : _root_.Circle) (s : T)
    (hw : w ∈ (extChartAt (𝓡 1) p.1).source) :
    (w, s) ∈ (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p).source := by
  rw [extChartAt_prod]
  change w ∈ (extChartAt (𝓡 1) p.1).source ∧
    s ∈ (extChartAt 𝓘(ℝ) p.2).source
  exact ⟨hw, opens_real_extChartAt_mem_source_for_product T p.2 s⟩


private theorem clock_time_coordinates_hasFDerivAt_injective (z : Circle) (t : ℝ) :
    let Ec := extChartAt (𝓡 1) z
    let A : Plane → (EuclideanSpace ℝ (Fin 1) × ℝ) := fun x =>
      (Ec (z * Circle.exp (x 0)), x 1 - t)
    ∃ A' : Plane →L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ),
      HasFDerivAt A A' (t • tangentVector) ∧ Function.Injective A' := by
  dsimp only
  let Ec := extChartAt (𝓡 1) z
  let g : ℝ → ℝ := fun s => (Ec (z * Circle.exp s)) 0
  have hc :=
    KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor.actual_native_circle_chart_clock_local_phase z
  dsimp only at hc
  obtain ⟨delta, hdelta, phase, _, hclock⟩ := hc
  have hpositive : 0 < phase * deriv g 0 :=
    (hclock 0 (by simpa using hdelta)).2
  have hne : deriv g 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hpositive
    exact (lt_irrefl 0) hpositive
  let d : ℝ := deriv g 0
  have hd : d ≠ 0 := hne
  have hg : HasDerivAt g d 0 :=
    (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  let c : Plane := t • tangentVector
  let p0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 1) := (d • p0).smulRight v
  let D : Plane →L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) := L.prod p1
  have hc0 : c 0 = 0 := by
    simp [c, tangentVector, PiLp.single_apply]
  have h0 : HasFDerivAt (fun x : Plane => x 0) p0 c := p0.hasFDerivAt
  have hg_at : HasDerivAt g d (c 0) := by
    simpa only [hc0] using hg
  have hscalar : HasFDerivAt (g ∘ (fun x : Plane => x 0)) (d • p0) c :=
    HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (𝕜' := ℝ)
      (h₂ := g) (h₂' := d) (f := fun x : Plane => x 0) (f' := p0) c hg_at h0
  have hleft_eq : (fun x : Plane => Ec (z * Circle.exp (x 0))) =
      (fun x : Plane => g (x 0) • v) := by
    funext x
    ext i
    fin_cases i
    simp [g, v, PiLp.single_apply]
  have hleft : HasFDerivAt (fun x : Plane => Ec (z * Circle.exp (x 0))) L c := by
    rw [hleft_eq]
    simpa only [Function.comp_def, L] using hscalar.smul_const v
  have h1 : HasFDerivAt (fun x : Plane => x 1) p1 c := p1.hasFDerivAt
  have hright : HasFDerivAt (fun x : Plane => x 1 - t) p1 c := h1.sub_const t
  have hA : HasFDerivAt
      (fun x : Plane => (Ec (z * Circle.exp (x 0)), x 1 - t)) D c :=
    hleft.prodMk hright
  refine ⟨D, hA, ?_⟩
  intro x y hxy
  have hsecond : x 1 = y 1 := by
    simpa [D, p1, PiLp.proj, PiLp.projₗ] using congrArg Prod.snd hxy
  have hfirst : d * x 0 = d * y 0 := by
    have h := congrArg (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => q.1 0) hxy
    simpa [D, L, p0, v, PiLp.proj, PiLp.projₗ, PiLp.single_apply] using h
  have hzero : x 0 = y 0 := mul_left_cancel₀ hd hfirst
  ext i
  fin_cases i
  · exact hzero
  · exact hsecond


/-- The actual centered Euclidean written map of the given collar diffeomorphism.
All manifold derivatives retain the D, open-subtype, and original-surface tags. -/
private theorem centered_written_diffeomorphism
    (S : CompactOrientedSurface.{u}) (T : TopologicalSpace.Opens ℝ)
    (U : TopologicalSpace.Opens S.core.carrier)
    (D : Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) boundaryModel (Circle × ↥T) ↥U ∞)
    (B : Plane ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ))
    (p : Circle × ↥T) (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts) (hp : (D p).val ∈ E.source) :
    let I0 := (𝓡 1).prod 𝓘(ℝ)
    let qD : Plane := B.symm ((extChartAt I0 p) p)
    let W : Plane → Plane := fun y =>
      E.extend boundaryModel ((D ((extChartAt I0 p).symm (B y))).val)
    ContDiffAt ℝ ∞ W qD ∧ Function.Injective (fderiv ℝ W qD) := by
  let I0 := (𝓡 1).prod 𝓘(ℝ)
  let Ivec := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ)
  let IP := 𝓘(ℝ, Plane)
  let F : Circle × ↥T → S.core.carrier := fun r => (D r).val
  let J : Circle × ↥T → Plane := fun r => E.extend boundaryModel (F r)
  let c0 := (extChartAt I0 p) p
  let W0 : (EuclideanSpace ℝ (Fin 1) × ℝ) → Plane :=
    fun y => J ((extChartAt I0 p).symm y)
  let qD : Plane := B.symm c0
  have hEmax : E ∈ IsManifold.maximalAtlas boundaryModel ∞ S.core.carrier :=
    S.core.orientation.smooth hE
  have hEone : E ∈ IsManifold.maximalAtlas boundaryModel 1 S.core.carrier :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hEmax
  have hF : ContMDiff I0 boundaryModel ∞ F :=
    contMDiff_subtype_val.comp D.contMDiff
  have hEc : ContMDiffAt boundaryModel IP ∞ (E.extend boundaryModel) (F p) :=
    E.contMDiffAt_extend hEmax hp
  have hJ : ContMDiffAt I0 IP ∞ J p := hEc.comp p hF.contMDiffAt
  have hDmd : MDifferentiableAt I0 boundaryModel D p :=
    D.contMDiffAt.mdifferentiableAt (by simp)
  have hVmd := opens_subtype_val_mdifferentiableAt S U (D p)
  have hEmd := hEc.mdifferentiableAt (by simp)
  have hDinj : Function.Injective (mfderiv I0 boundaryModel D p) :=
    (D.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (by simp)
  have hVinj := opens_subtype_val_mfderiv_injective S U (D p)
  have hEinj : Function.Injective
      (mfderiv boundaryModel IP (E.extend boundaryModel) (F p)) :=
    (isInvertible_mfderiv_extend hEone hp).injective
  have hJinj : Function.Injective (mfderiv I0 IP J p) := by
    have hJF : mfderiv I0 IP J p =
        (mfderiv boundaryModel IP (E.extend boundaryModel) (F p)).comp
          (mfderiv I0 boundaryModel F p) := by
      simpa only [J,Function.comp_def] using!
        (mfderiv_comp p hEmd (hF.contMDiffAt.mdifferentiableAt (by simp)))
    have hFD : mfderiv I0 boundaryModel F p =
        (mfderiv boundaryModel boundaryModel (Subtype.val : U → S.core.carrier) (D p)).comp
          (mfderiv I0 boundaryModel D p) := by
      simpa only [F,Function.comp_def] using! (mfderiv_comp p hVmd hDmd)
    rw [hJF,hFD]
    exact hEinj.comp (hVinj.comp hDinj)
  have hc0 : c0 ∈ (extChartAt I0 p).target :=
    (extChartAt I0 p).map_source (mem_extChartAt_source (I := I0) p)
  have hleft : (extChartAt I0 p).symm c0 = p :=
    (extChartAt I0 p).left_inv (mem_extChartAt_source (I := I0) p)
  have hInv : ContMDiffAt Ivec I0 ∞ (extChartAt I0 p).symm c0 :=
    (contMDiffOn_extChartAt_symm (I := I0) (n := ∞) p).contMDiffAt
      (extChartAt_target_mem_nhds' hc0)
  have hJinv : ContMDiffAt I0 IP ∞ J ((extChartAt I0 p).symm c0) := by
    simpa only [hleft] using hJ
  have hW0m : ContMDiffAt Ivec IP ∞ W0 c0 := hJinv.comp c0 hInv
  have hIinj : Function.Injective (mfderiv Ivec I0 (extChartAt I0 p).symm c0) := by
    have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I0) (x := p) hc0
    rw [I0.range_eq_univ, mfderivWithin_univ] at hi
    exact hi.injective
  have hJinvinj : Function.Injective
      (mfderiv I0 IP J ((extChartAt I0 p).symm c0)) := by
    rw [hleft]
    exact hJinj
  have hW0minj : Function.Injective (mfderiv Ivec IP W0 c0) := by
    change Function.Injective (mfderiv Ivec IP (J ∘ (extChartAt I0 p).symm) c0)
    rw [mfderiv_comp c0 (hJinv.mdifferentiableAt (by simp))
      (hInv.mdifferentiableAt (by simp))]
    exact hJinvinj.comp hIinj
  have hW0finj : Function.Injective (fderiv ℝ W0 c0) := by
    intro v w hvw
    let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) c0
    have hmfd : mfderiv Ivec IP W0 c0 =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (W0 c0)).symm.toContinuousLinearMap.comp
          ((fderiv ℝ W0 c0).comp A.toContinuousLinearMap) := by
      simpa only [Ivec,IP,A] using!
        (mfderiv_eq_fderiv (𝕜 := ℝ) (f := W0) (x := c0))
    have hAv : A.toContinuousLinearMap (A.symm v) = v := A.apply_symm_apply v
    have hAw : A.toContinuousLinearMap (A.symm w) = w := A.apply_symm_apply w
    have hm : mfderiv Ivec IP W0 c0 (A.symm v) =
        mfderiv Ivec IP W0 c0 (A.symm w) := by
      rw [hmfd]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hAv,hAw]
      simpa only [IP] using!
        congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (W0 c0)).symm hvw
    exact A.symm.injective (hW0minj hm)
  have hW0 : ContDiffAt ℝ ∞ W0 c0 := hW0m.contDiffAt
  have hBq : B qD = c0 := B.apply_symm_apply c0
  have hW0at : ContDiffAt ℝ ∞ W0 (B qD) := by simpa only [hBq] using hW0
  have hW : ContDiffAt ℝ ∞ (fun y : Plane => W0 (B y)) qD :=
    hW0at.comp qD B.contDiff.contDiffAt
  have hWderiv : fderiv ℝ (fun y : Plane => W0 (B y)) qD =
      (fderiv ℝ W0 c0).comp B.toContinuousLinearMap := by
    simpa only [hBq,Function.comp_def] using!
      ((hW0at.differentiableAt (by simp)).hasFDerivAt.comp qD B.hasFDerivAt).fderiv
  change ContDiffAt ℝ ∞ (fun y : Plane => W0 (B y)) qD ∧
    Function.Injective (fderiv ℝ (fun y : Plane => W0 (B y)) qD)
  refine ⟨hW, ?_⟩
  rw [hWderiv]
  exact hW0finj.comp B.injective


/-- The same absolute-time original collar has nonsingular ordinary Jacobian
at every strict positive time in its actual collar width. -/
theorem original_collar_ordinary_jacobian_ne_zero
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (z : Circle) (t : ℝ)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    let eps := collarWidth f bc
    let q_e : Circle → Boundary (S := S.core.carrier) := fun w =>
      ⟨S.boundary.map (e w), by rw [← S.boundary.wholeBoundary]; exact ⟨e w,rfl⟩⟩
    0 < t → t < eps → curve f bc (q_e z,t) ∈ E.source →
    let P : Plane → Plane := fun x =>
      E.extend boundaryModel (curve f bc (q_e (z * Circle.exp (x 0)),x 1))
    LinearMap.det (fderiv ℝ P (t • tangentVector)).toLinearMap ≠ 0 := by
  dsimp only
  intro ht hte hp
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let q_e : Circle → Boundary (S := S.core.carrier) := fun w =>
    ⟨S.boundary.map (e w), by rw [← S.boundary.wholeBoundary]; exact ⟨e w,rfl⟩⟩
  let P : Plane → Plane := fun x =>
    E.extend boundaryModel (curve f bc (q_e (z * Circle.exp (x 0)),x 1))
  let c : Plane := t • tangentVector
  change LinearMap.det (fderiv ℝ P c).toLinearMap ≠ 0
  change curve f bc (q_e z,t) ∈ E.source at hp
  obtain ⟨eta, heta, _, _, D, hD, _, _⟩ :=
    original_surface_reparametrized_two_sided_cut_collar S e t ht hte
  let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta,isOpen_Ioo⟩
  let U : TopologicalSpace.Opens S.core.carrier :=
    ⟨{y | |(1 - f y) - t| < eta},
      isOpen_lt (((continuous_const.sub f.contMDiff.continuous).sub
        continuous_const).abs) continuous_const⟩
  let I0 := (𝓡 1).prod 𝓘(ℝ)
  change Diffeomorph I0 boundaryModel (Circle × ↥T) ↥U ∞ at D
  change (∀ r : Circle × ↥T,
    (D r).val = curve f bc (q_e r.1,t + r.2.val)) at hD
  have hzT : (0 : ℝ) ∈ T := by constructor <;> linarith
  let p : Circle × ↥T := (z,⟨0,hzT⟩)
  let B := seam_plane_to_native_model
  let Ec := extChartAt (𝓡 1) z
  let qD : Plane := B.symm ((extChartAt I0 p) p)
  let W : Plane → Plane := fun y =>
    E.extend boundaryModel ((D ((extChartAt I0 p).symm (B y))).val)
  have hpD : (D p).val ∈ E.source := by
    rw [hD p]
    simpa only [p, add_zero] using hp
  have hW := centered_written_diffeomorphism S T U D B p E hE hpD
  change ContDiffAt ℝ ∞ W qD ∧ Function.Injective (fderiv ℝ W qD) at hW
  obtain ⟨hWc,hWinj⟩ := hW
  let A : Plane → (EuclideanSpace ℝ (Fin 1) × ℝ) := fun x =>
    (Ec (z * Circle.exp (x 0)),x 1 - t)
  let C : Plane → Plane := fun x => B.symm (A x)
  obtain ⟨A',hA,hAinj⟩ := clock_time_coordinates_hasFDerivAt_injective z t
  change HasFDerivAt A A' c at hA
  let C' : Plane →L[ℝ] Plane := B.symm.toContinuousLinearMap.comp A'
  have hC : HasFDerivAt C C' c := B.symm.hasFDerivAt.comp c hA
  have hCinj : Function.Injective C' := B.symm.injective.comp hAinj
  have hAc : A c = (extChartAt I0 p) p := by
    have hh := circle_opens_real_extChartAt_apply T p p.1 p.2
    change (extChartAt I0 p) p = (Ec z,(0 : ℝ)) at hh
    rw [hh]
    change (Ec (z * Circle.exp (c 0)),c 1 - t) = (Ec z,0)
    have hc0 : c 0 = 0 := by simp [c,tangentVector,PiLp.single_apply]
    have hc1 : c 1 = t := by simp [c,tangentVector,PiLp.single_apply]
    rw [hc0,hc1]
    simp only [Circle.exp_zero,mul_one,sub_self]
  have hCc : C c = qD := congrArg B.symm hAc
  have htime : ∀ᶠ x : Plane in 𝓝 c, x 1 - t ∈ T := by
    have hc1 : c 1 - t = 0 := by simp [c,tangentVector,PiLp.single_apply]
    have hn : (T : Set ℝ) ∈ 𝓝 (c 1 - t) := by
      rw [hc1]
      exact T.isOpen.mem_nhds hzT
    have hh : ContinuousAt (fun x : Plane => x 1 - t) c :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous.continuousAt).sub_const t
    exact hh.preimage_mem_nhds hn
  have hclock := actual_native_circle_chart_clock_local_phase z
  dsimp only at hclock
  obtain ⟨delta,hdelta,phase,_,hclock⟩ := hclock
  have hangle : ∀ᶠ x : Plane in 𝓝 c, |x 0| < delta := by
    have hh : ContinuousAt (fun x : Plane => |x 0|) c :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous.continuousAt.abs
    have hn : Iio delta ∈ 𝓝 (|c 0|) :=
      isOpen_Iio.mem_nhds (by simpa [c,tangentVector,PiLp.single_apply] using hdelta)
    exact hh.preimage_mem_nhds hn
  have heq : P =ᶠ[𝓝 c] (W ∘ C) := by
    filter_upwards [htime,hangle] with x hxT hxangle
    let r : Circle × ↥T := (z * Circle.exp (x 0),⟨x 1 - t,hxT⟩)
    have hr : r ∈ (extChartAt I0 p).source :=
      circle_opens_real_extChartAt_mem_source T p r.1 r.2 (hclock (x 0) hxangle).1
    have hAr : A x = (extChartAt I0 p) r := by
      rw [circle_opens_real_extChartAt_apply T p r.1 r.2]
    have hBC : B (C x) = A x := B.apply_symm_apply (A x)
    have hcr : (extChartAt I0 p).symm (B (C x)) = r := by
      rw [hBC,hAr]
      exact (extChartAt I0 p).left_inv hr
    change P x = W (C x)
    dsimp only [W]
    rw [hcr,hD r]
    have hshift : t + (x 1 - t) = x 1 := by linarith
    change E.extend boundaryModel (curve f bc (q_e (z * Circle.exp (x 0)),x 1)) =
      E.extend boundaryModel (curve f bc (q_e (z * Circle.exp (x 0)),t + (x 1 - t)))
    rw [hshift]
  have hWdiff : DifferentiableAt ℝ W (C c) := by
    simpa only [hCc] using hWc.differentiableAt (by simp)
  have hWC : HasFDerivAt (W ∘ C) ((fderiv ℝ W qD).comp C') c := by
    simpa only [hCc] using hWdiff.hasFDerivAt.comp c hC
  have hP : HasFDerivAt P ((fderiv ℝ W qD).comp C') c :=
    hWC.congr_of_eventuallyEq heq
  have hPinj : Function.Injective (fderiv ℝ P c) := by
    rw [hP.fderiv]
    exact hWinj.comp hCinj
  intro hdet
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hdet
  have hker : (fderiv ℝ P c).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hPinj
  simpa only [hker,lt_self_iff_false] using hk

end KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarJacobianNonzero
