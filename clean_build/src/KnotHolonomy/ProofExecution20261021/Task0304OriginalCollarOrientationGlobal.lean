import KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarOrientationTransport
import KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarJacobianNonzero
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceBoundaryAtlas
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarOrientationGlobal

private theorem time_halfspace_mem_nhds {t : ℝ} (ht : 0 < t) :
    {x : Plane | 0 ≤ x 1} ∈ 𝓝 (t • tangentVector) := by
  have hprojection : Continuous (fun x : Plane => x 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous
  have hopen : IsOpen {x : Plane | 0 < x 1} :=
    isOpen_lt continuous_const hprojection
  have hmem : t • tangentVector ∈ {x : Plane | 0 < x 1} := by
    simpa using ht
  apply Filter.mem_of_superset (hopen.mem_nhds hmem)
  intro x hx
  change 0 ≤ x 1
  change 0 < x 1 at hx
  exact le_of_lt hx

/-- Actual oriented native chart changes multiply an ordinary parameter Jacobian
by a positive factor. The chart transition is differentiated on its actual source. -/
private theorem oriented_chart_jacobian_factor
    (S : CompactOrientedSurface.{u}) (A : Plane → S.core.carrier) (x : Plane)
    (hA : ContMDiffAt 𝓘(ℝ, Plane) boundaryModel ∞ A x)
    (E E' : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts) (hE' : E' ∈ S.core.orientation.charts)
    (hp : A x ∈ E.source) (hp' : A x ∈ E'.source) :
    ∃ a : ℝ, 0 < a ∧
      LinearMap.det (fderiv ℝ (fun y => E'.extend boundaryModel (A y)) x).toLinearMap =
        a * LinearMap.det
          (fderiv ℝ (fun y => E.extend boundaryModel (A y)) x).toLinearMap := by
  let T : PartialEquiv Plane Plane := boundaryModel.extendCoordChange E E'
  let PE : Plane → Plane := fun y => E.extend boundaryModel (A y)
  let PE' : Plane → Plane := fun y => E'.extend boundaryModel (A y)
  have hmem (p : S.core.carrier) (hpE : p ∈ E.source) (hpE' : p ∈ E'.source) :
      E.extend boundaryModel p ∈ T.source := by
    change E.extend boundaryModel p ∈ (boundaryModel.extendCoordChange E E').source
    rw [boundaryModel.extendCoordChange_source]
    refine ⟨E p, ?_, rfl⟩
    change E p ∈ E.symm.source ∧ E.symm (E p) ∈ E'.source
    exact ⟨E.map_source hpE, by simpa only [E.left_inv hpE] using hpE'⟩
  have htx : PE x ∈ T.source := hmem (A x) hp hp'
  have hsource : ∀ᶠ y in 𝓝 x, A y ∈ E.source ∩ E'.source :=
    hA.continuousAt ((E.open_source.inter E'.open_source).mem_nhds ⟨hp, hp'⟩)
  have hmap : ∀ᶠ y in 𝓝 x, PE y ∈ T.source := by
    filter_upwards [hsource] with y hy
    exact hmem (A y) hy.1 hy.2
  have heq : PE' =ᶠ[𝓝 x] T ∘ PE := by
    filter_upwards [hsource] with y hy
    change E'.extend boundaryModel (A y) =
      E'.extend boundaryModel ((E.extend boundaryModel).symm
        (E.extend boundaryModel (A y)))
    rw [E.extend_left_inv hy.1]
  have hPE : ContDiffAt ℝ ∞ PE x :=
    ((E.contMDiffAt_extend (S.core.orientation.smooth hE) hp).comp x hA).contDiffAt
  have hT : HasFDerivWithinAt T (transitionDerivative E E' (PE x)) T.source (PE x) :=
    (((boundaryModel.contDiffOn_extendCoordChange
      (S.core.orientation.smooth hE) (S.core.orientation.smooth hE'))
      (PE x) htx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd : fderiv ℝ PE' x =
      (transitionDerivative E E' (PE x)).comp (fderiv ℝ PE x) :=
    ((hT.comp_hasFDerivAt x (hPE.differentiableAt (by simp)).hasFDerivAt hmap).congr_of_eventuallyEq heq).fderiv
  refine ⟨LinearMap.det (transitionDerivative E E' (PE x)).toLinearMap,
    S.core.orientation.positive E hE E' hE' (PE x) htx, ?_⟩
  change LinearMap.det (fderiv ℝ PE' x).toLinearMap =
    LinearMap.det (transitionDerivative E E' (PE x)).toLinearMap *
      LinearMap.det (fderiv ℝ PE x).toLinearMap
  rw [hd]
  exact LinearMap.det_comp _ _

/-- One phase, chosen at the original boundary, gives the sign at every positive
collar time in every chart of the original oriented atlas. -/
theorem original_collar_orientation_global
    (S : CompactOrientedSurface.{u})
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) :
    let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
    let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
    let eps := SurfaceOuterCollar.collarWidth f bc
    let q_e : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
      ⟨S.boundary.map (e w), by
        rw [← S.boundary.wholeBoundary]
        exact ⟨e w, rfl⟩⟩
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ (z : _root_.Circle) (t : ℝ)
        (E : OpenPartialHomeomorph S.core.carrier HalfPlane),
        E ∈ S.core.orientation.charts → 0 < t → t < eps →
        SurfaceOuterCollar.curve f bc (q_e z, t) ∈ E.source →
        let P : Plane → Plane := fun x => E.extend boundaryModel
          (SurfaceOuterCollar.curve f bc (q_e (z * _root_.Circle.exp (x 0)), x 1))
        0 < epsilon * LinearMap.det (fderiv ℝ P (t • tangentVector)).toLinearMap := by
  let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
  let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
  let eps := SurfaceOuterCollar.collarWidth f bc
  let q : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
    ⟨S.boundary.map (e w), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e w, rfl⟩⟩
  obtain ⟨epsilon, hepsilon, hnear⟩ :=
    Task0304OriginalCollarOrientationTransport.original_collar_orientation_near_boundary S e
  refine ⟨epsilon, hepsilon, ?_⟩
  intro z t E hE ht0 ht hp
  let A : Plane → S.core.carrier := fun x =>
    SurfaceOuterCollar.curve f bc (q (z * _root_.Circle.exp (x 0)), x 1)
  let line : ℝ → Plane := fun r => r • tangentVector
  let I : Set ℝ := Ioo 0 eps
  let PE (E : OpenPartialHomeomorph S.core.carrier HalfPlane) : Plane → Plane :=
    fun x => E.extend boundaryModel (A x)
  let J (E : OpenPartialHomeomorph S.core.carrier HalfPlane) (r : ℝ) : ℝ :=
    LinearMap.det (fderiv ℝ (PE E) (line r)).toLinearMap
  have hline : Continuous line :=
    (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • tangentVector))
  have hbase (r : ℝ) : A (line r) = SurfaceOuterCollar.curve f bc (q z, r) := by
    simp [A, line]
  have hnative (r : ℝ) (hr : r ∈ I) :
      ContMDiffAt 𝓘(ℝ, Plane) boundaryModel ∞ A (line r) := by
    have htau : 0 < SurfaceOuterCollar.uniformTime f bc :=
      SurfaceOuterCollar.uniformTime_pos f bc
    have hrange : r < 2 * SurfaceOuterCollar.uniformTime f bc := by
      have hr' : r < eps := hr.2
      have heps : eps < SurfaceOuterCollar.uniformTime f bc :=
        (SurfaceOuterCollar.collarWidth_spec f bc).2.1
      linarith
    have hwithin := Task0304OriginalCollarOrientationTransport.actual_collar_contMDiffWithinAt
      S e z r hr.1.le hrange
    exact hwithin.contMDiffAt (time_halfspace_mem_nhds hr.1)
  have hsmooth (r : ℝ) (hr : r ∈ I)
      (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
      (hE : E ∈ S.core.orientation.charts) (hp : A (line r) ∈ E.source) :
      ContDiffAt ℝ ∞ (PE E) (line r) :=
    ((E.contMDiffAt_extend (S.core.orientation.smooth hE) hp).comp
      (line r) (hnative r hr)).contDiffAt
  have htransfer (sigma r : ℝ) (hr : r ∈ I)
      (E E' : OpenPartialHomeomorph S.core.carrier HalfPlane)
      (hE : E ∈ S.core.orientation.charts) (hE' : E' ∈ S.core.orientation.charts)
      (hp : A (line r) ∈ E.source) (hp' : A (line r) ∈ E'.source)
      (hpos : 0 < sigma * J E r) : 0 < sigma * J E' r := by
    obtain ⟨a, ha, hfactor⟩ := oriented_chart_jacobian_factor S A (line r)
      (hnative r hr) E E' hE hE' hp hp'
    change J E' r = a * J E r at hfactor
    calc
      0 < a * (sigma * J E r) := mul_pos ha hpos
      _ = sigma * J E' r := by rw [hfactor]; ring
  let signedTimes (sigma : ℝ) : Set ℝ := {r | r ∈ I ∧
    ∃ E : OpenPartialHomeomorph S.core.carrier HalfPlane,
      E ∈ S.core.orientation.charts ∧ A (line r) ∈ E.source ∧ 0 < sigma * J E r}
  have hopen (sigma : ℝ) : IsOpen (signedTimes sigma) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro r ⟨hr, E, hE, hp, hpos⟩
    have hcurve : ContinuousAt (fun s => A (line s)) r :=
      (hnative r hr).continuousAt.comp hline.continuousAt
    have hsource : ∀ᶠ s in 𝓝 r, A (line s) ∈ E.source :=
      hcurve (E.open_source.mem_nhds hp)
    have hJac : ContinuousAt (fun s => sigma * J E s) r :=
      continuousAt_const.mul
        (ContinuousLinearMap.continuous_det.continuousAt.comp
          (((hsmooth r hr E hE hp).continuousAt_fderiv (by simp)).comp
            hline.continuousAt))
    have hsign : ∀ᶠ s in 𝓝 r, 0 < sigma * J E s :=
      hJac (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [isOpen_Ioo.mem_nhds hr, hsource, hsign] with s hs hps hjs
    exact ⟨hs, E, hE, hps, hjs⟩
  have hdisjoint : Disjoint (signedTimes epsilon) (signedTimes (-epsilon)) := by
    apply Set.disjoint_left.mpr
    rintro r ⟨hr, E1, hE1, hp1, hpos⟩ ⟨_, E2, hE2, hp2, hneg⟩
    have hpos2 := htransfer epsilon r hr E1 E2 hE1 hE2 hp1 hp2 hpos
    nlinarith
  have hepsilon_ne : epsilon ≠ 0 := by
    rcases hepsilon with hepsilon | hepsilon <;> rw [hepsilon] <;> norm_num
  have hcover : I ⊆ signedTimes epsilon ∪ signedTimes (-epsilon) := by
    intro r hr
    obtain ⟨Er, hEr, hpr⟩ := S.core.orientation.covers (A (line r))
    have hpr' : SurfaceOuterCollar.curve f bc (q z, r) ∈ Er.source := by
      rw [← hbase r]
      exact hpr
    have hn : J Er r ≠ 0 :=
      Task0304OriginalCollarJacobianNonzero.original_collar_ordinary_jacobian_ne_zero
        S e z r Er hEr hr.1 hr.2 hpr'
    have hn' : epsilon * J Er r ≠ 0 := mul_ne_zero hepsilon_ne hn
    rcases lt_or_gt_of_ne hn' with hneg | hpos
    · right
      refine ⟨hr, Er, hEr, hpr, ?_⟩
      nlinarith
    · left
      exact ⟨hr, Er, hEr, hpr, hpos⟩
  have hnonempty : (I ∩ signedTimes epsilon).Nonempty := by
    obtain ⟨E0, hE0, hp0⟩ := S.core.orientation.covers (S.boundary.map (e z))
    obtain ⟨delta, hdelta, hdelta_eps, hlocal⟩ := hnear z E0 hE0 hp0
    have hsmall := hlocal (delta / 2) (by linarith) (by linarith)
    have hsmallI : delta / 2 ∈ I := ⟨by linarith, by linarith⟩
    refine ⟨delta / 2, hsmallI, hsmallI, E0, hE0, ?_, hsmall.2⟩
    rw [hbase]
    exact hsmall.1
  have hall : I ⊆ signedTimes epsilon :=
    IsPreconnected.subset_left_of_subset_union (hopen epsilon) (hopen (-epsilon))
      hdisjoint hcover hnonempty isPreconnected_Ioo
  obtain ⟨_, Epos, hEpos, hppos, hpos⟩ := hall ⟨ht0, ht⟩
  have hp' : A (line t) ∈ E.source := by rw [hbase]; exact hp
  exact htransfer epsilon t ⟨ht0, ht⟩ Epos E hEpos hE hppos hp' hpos

end KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarOrientationGlobal
