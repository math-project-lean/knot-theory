import KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryCollarFrameSign
import KnotHolonomy.Geometry.SurfaceOuterCollar
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Defs

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceBoundaryAtlas
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarOrientationTransport

theorem actual_collar_contMDiffWithinAt
    (S : CompactOrientedSurface.{u})
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (z : _root_.Circle) (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht : t < 2 * SurfaceOuterCollar.uniformTime
      (SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier))
      (SurfaceNativeDiskRecognition.core_boundary_conditions S.core)) :
    let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
    let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
    let q : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
      ⟨S.boundary.map (e w), by
        rw [← S.boundary.wholeBoundary]
        exact ⟨e w, rfl⟩⟩
    ContMDiffWithinAt 𝓘(ℝ, Plane) boundaryModel ∞
      (fun x : Plane => SurfaceOuterCollar.curve f bc
        (q (z * _root_.Circle.exp (x 0)), x 1)) {x : Plane | 0 ≤ x 1} (t • tangentVector) := by
  let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
  let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
  let q : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
    ⟨S.boundary.map (e w), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e w, rfl⟩⟩
  letI := nativeBoundaryChartedSpace (S := S.core.carrier)
  letI : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S.core.carrier)) := native_boundary_isManifold (S := S.core.carrier)
  have hqcont : Continuous q :=
    (S.boundary.map.contMDiff.continuous.comp e.continuous).subtype_mk
      (fun w => by
        rw [← S.boundary.wholeBoundary]
        exact ⟨e w, rfl⟩)
  have hqcomp : ContMDiff (𝓡 1) boundaryModel ∞
      ((Subtype.val : Boundary (S := S.core.carrier) → S.core.carrier) ∘ q) :=
    S.boundary.map.contMDiff.comp e.contMDiff
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ q :=
    (ContMDiff.iff_comp_isImmersionOfComplement
      (native_boundary_inclusion_isImmersion (S := S.core.carrier))).2 ⟨hqcont, hqcomp⟩
  obtain ⟨center, hcenter, hqV⟩ := SurfaceOuterCollar.finiteBoundaryCenters_cover f bc (q z)
  let V := SurfaceOuterCollar.localBoundarySet f bc center
  let T := V ×ˢ Icc (0 : ℝ) (2 * SurfaceOuterCollar.localTime f bc center)
  let H : Set Plane := {x | 0 ≤ x 1}
  let K : Plane → Boundary (S := S.core.carrier) × ℝ :=
    fun x => (q (z * _root_.Circle.exp (x 0)), x 1)
  let A : Plane → S.core.carrier := fun x => SurfaceOuterCollar.curve f bc (K x)
  let B : Plane → S.core.carrier := fun x => SurfaceOuterCollar.localCurve f bc center (K x)
  let R : Set Plane := K ⁻¹' T
  have hprojection0 : ContDiff ℝ ∞ (fun x : Plane => x 0) :=
    ContinuousLinearMap.contDiff (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ)
  have htheta : ContMDiff 𝓘(ℝ, Plane) (𝓡 1) ∞
      (fun x : Plane => z * _root_.Circle.exp (x 0)) :=
    contMDiff_const.mul ((contMDiff_circleExp (m := ∞)).comp hprojection0.contMDiff)
  have hprojection1 : ContDiff ℝ ∞ (fun x : Plane => x 1) :=
    ContinuousLinearMap.contDiff (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ)
  have hK : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ K :=
    (hq.comp htheta).prodMk hprojection1.contMDiff
  have hKbase : K (t • tangentVector) = (q z, t) := by
    change (q (z * _root_.Circle.exp (t * tangentVector 0)), t * tangentVector 1) = (q z, t)
    simp only [tangentVector_apply_zero, tangentVector_apply_one, mul_zero, mul_one,
      _root_.Circle.exp_zero]
  have htau := SurfaceOuterCollar.uniformTime_pos f bc
  have htwo : 0 < 2 * SurfaceOuterCollar.uniformTime f bc := mul_pos (by norm_num) htau
  have hlocal := SurfaceOuterCollar.uniformTime_lt_localTime f bc hcenter
  have hbound : 2 * SurfaceOuterCollar.uniformTime f bc ≤
      2 * SurfaceOuterCollar.localTime f bc center := by linarith
  have hTbase : K (t • tangentVector) ∈ T := by
    rw [hKbase]
    exact ⟨hqV, ht0, le_trans ht.le hbound⟩
  have hclock : ∀ᶠ x in 𝓝 (t • tangentVector), (K x).1 ∈ V :=
    hK.continuous.fst.continuousAt.eventually
      ((SurfaceOuterCollar.localBoundarySet_isOpen f bc center).mem_nhds
        (by simpa only [hKbase] using hqV))
  have htime : ∀ᶠ x in 𝓝 (t • tangentVector), x 1 < 2 * SurfaceOuterCollar.uniformTime f bc :=
    hprojection1.continuous.continuousAt.eventually
      (Iio_mem_nhds (by
        change t * tangentVector 1 < 2 * SurfaceOuterCollar.uniformTime f bc
        simpa only [tangentVector_apply_one, mul_one] using ht))
  have hnear : ∀ᶠ x in 𝓝[H] (t • tangentVector),
      (K x).1 ∈ V ∧ 0 ≤ x 1 ∧ x 1 < 2 * SurfaceOuterCollar.uniformTime f bc :=
    Filter.Eventually.and (hclock.filter_mono nhdsWithin_le_nhds)
      (Filter.Eventually.and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[H] (t • tangentVector), x ∈ H)
        (htime.filter_mono nhdsWithin_le_nhds))
  have hR : R ∈ 𝓝[H] (t • tangentVector) :=
    hnear.mono fun x hx => ⟨hx.1, hx.2.1, le_trans hx.2.2.le hbound⟩
  have hlocalSmooth : ContMDiffWithinAt (𝓘(ℝ).prod 𝓘(ℝ)) boundaryModel ∞
      (SurfaceOuterCollar.localCurve f bc center) T (K (t • tangentVector)) :=
    SurfaceOuterCollar.localCurve_contMDiffOn f bc center (K (t • tangentVector)) hTbase
  have hB : ContMDiffWithinAt 𝓘(ℝ, Plane) boundaryModel ∞ B R (t • tangentVector) :=
    hlocalSmooth.comp (t • tangentVector) hK.contMDiffAt.contMDiffWithinAt (fun _ hx => hx)
  have hBH : ContMDiffWithinAt 𝓘(ℝ, Plane) boundaryModel ∞ B H (t • tangentVector) :=
    hB.mono_of_mem_nhdsWithin hR
  have hAB : A =ᶠ[𝓝[H] (t • tangentVector)] B :=
    hnear.mono fun x hx => SurfaceOuterCollar.curve_eq_localCurve f bc hcenter
      (K x).1 hx.1 ⟨hx.2.1, hx.2.2.le⟩
  have hABbase : A (t • tangentVector) = B (t • tangentVector) := by
    change SurfaceOuterCollar.curve f bc ((K (t • tangentVector)).1, (K (t • tangentVector)).2) =
      SurfaceOuterCollar.localCurve f bc center (K (t • tangentVector))
    rw [hKbase]
    exact SurfaceOuterCollar.curve_eq_localCurve f bc hcenter (q z) hqV ⟨ht0, ht.le⟩
  exact hBH.congr_of_eventuallyEq hAB hABbase

/-- The literal original collar Jacobian has its single global boundary phase
on a genuine positive-time neighbourhood. Time zero is handled within a half-space. -/
theorem original_collar_orientation_near_boundary
    (S : CompactOrientedSurface.{u})
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) :
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ (z : _root_.Circle) (E : OpenPartialHomeomorph S.core.carrier HalfPlane),
        E ∈ S.core.orientation.charts → S.boundary.map (e z) ∈ E.source →
        let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
        let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
        let q : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
          ⟨S.boundary.map (e w), by
            rw [← S.boundary.wholeBoundary]
            exact ⟨e w, rfl⟩⟩
        let P : Plane → Plane := fun x => E.extend boundaryModel
          (SurfaceOuterCollar.curve f bc (q (z * _root_.Circle.exp (x 0)), x 1))
        ∃ delta : ℝ, 0 < delta ∧ delta < SurfaceOuterCollar.collarWidth f bc ∧
          ∀ t : ℝ, 0 < t → t < delta →
            SurfaceOuterCollar.curve f bc (q z, t) ∈ E.source ∧
            0 < epsilon * LinearMap.det (fderiv ℝ P (t • tangentVector)).toLinearMap := by
  obtain ⟨epsilon, hepsilon, hFrame⟩ :=
    Task0304OriginalBoundaryCollarFrameSign.original_boundary_collar_frame_sign S e
  refine ⟨epsilon, hepsilon, ?_⟩
  intro z E hE hp
  let f := SurfaceRelativeMorse.initialRelativeFunction (S := S.core.carrier)
  let bc := SurfaceNativeDiskRecognition.core_boundary_conditions S.core
  let q : _root_.Circle → Boundary (S := S.core.carrier) := fun w =>
    ⟨S.boundary.map (e w), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e w, rfl⟩⟩
  let H : Set Plane := {x | 0 ≤ x 1}
  let A : Plane → S.core.carrier := fun x =>
    SurfaceOuterCollar.curve f bc (q (z * _root_.Circle.exp (x 0)), x 1)
  let P : Plane → Plane := fun x => E.extend boundaryModel (A x)
  let p := S.boundary.map (e z)
  let nu : Plane := mvfderiv boundaryModel (E.extend boundaryModel) p
    (SurfaceOuterCollarField.normalizedInwardField f bc p)
  let bt := boundaryWrittenTangent E (fun w => S.boundary.map (e w)) z
  let L : Plane →L[ℝ] Plane :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight bt +
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight nu
  let line : ℝ → Plane := fun t => t • tangentVector
  have htwo : 0 < 2 * SurfaceOuterCollar.uniformTime f bc :=
    mul_pos (by norm_num) (SurfaceOuterCollar.uniformTime_pos f bc)
  have hA : ContMDiffWithinAt 𝓘(ℝ, Plane) boundaryModel ∞ A H 0 := by
    simpa only [zero_smul] using actual_collar_contMDiffWithinAt S e z 0 le_rfl htwo
  have hA0 : A 0 = p := by
    change SurfaceOuterCollar.curve f bc (q (z * _root_.Circle.exp 0), 0) = p
    rw [_root_.Circle.exp_zero, mul_one, SurfaceOuterCollar.curve_zero]
  have hEA : ContMDiffAt boundaryModel ordinaryModel ∞ (E.extend boundaryModel) (A 0) := by
    rw [hA0]
    exact E.contMDiffAt_extend (S.core.orientation.smooth hE) hp
  have hEU : ContMDiffWithinAt boundaryModel ordinaryModel ∞ (E.extend boundaryModel) univ (A 0) :=
    hEA.contMDiffWithinAt
  have hPnative : ContMDiffWithinAt 𝓘(ℝ, Plane) ordinaryModel ∞ P H 0 :=
    hEU.comp (0 : Plane) hA (fun _ _ => mem_univ _)
  have hC : ContDiffWithinAt ℝ ∞ P H 0 := hPnative.contDiffWithinAt
  have hAin : ∀ᶠ x in 𝓝[H] (0 : Plane), A x ∈ E.source :=
    hA.continuousWithinAt.eventually
      (E.open_source.mem_nhds (by rw [hA0]; exact hp))
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb _
    change 0 ≤ a * x 1 + b * y 1
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  let J : Set Plane := {x | 0 < x 1}
  have hprojection1 : Continuous (fun x : Plane => x 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous
  have hJopen : IsOpen J := isOpen_lt continuous_const hprojection1
  have hJH : J ⊆ H := by
    intro x hx
    change 0 ≤ x 1
    change 0 < x 1 at hx
    exact le_of_lt hx
  have hJinterior : J ⊆ interior H := interior_maximal hJH hJopen
  have hnonempty : (interior H).Nonempty :=
    ⟨tangentVector, hJinterior (by change 0 < tangentVector 1; rw [tangentVector_apply_one]; norm_num)⟩
  have hUD : UniqueDiffOn ℝ H := uniqueDiffOn_convex hconv hnonempty
  have h0H : (0 : Plane) ∈ H := by change 0 ≤ (0 : Plane) 1; simp
  let D := fderivWithin ℝ P H (0 : Plane)
  have hD0 : HasFDerivWithinAt P D H 0 :=
    (hC.differentiableWithinAt (by simp)).hasFDerivWithinAt
  let horiz : ℝ → Plane := fun r => r • normalVector
  have hhn : HasDerivAt horiz normalVector 0 := by
    simpa only [horiz, id_eq, one_smul] using
      (hasDerivAt_id (0 : ℝ)).smul_const normalVector
  have hhmaps : MapsTo horiz univ H := by
    intro r _
    change 0 ≤ r * normalVector 1
    rw [normalVector_apply_one, mul_zero]
  have hhorizontal : P ∘ horiz =
      (fun r : ℝ => E.extend boundaryModel (S.boundary.map (e (z * _root_.Circle.exp r)))) := by
    funext r
    change E.extend boundaryModel (SurfaceOuterCollar.curve f bc
      (q (z * _root_.Circle.exp (r * normalVector 0)), r * normalVector 1)) = _
    simp only [normalVector_apply_zero, normalVector_apply_one, mul_one, mul_zero,
      SurfaceOuterCollar.curve_zero, q]
  have hcol0 : D normalVector = bt := by
    have hh := hD0.comp_hasDerivWithinAt_of_eq (0 : ℝ) hhn.hasDerivWithinAt hhmaps
      (by simp only [horiz, zero_smul])
    have hhAt : HasDerivAt
        (fun r : ℝ => E.extend boundaryModel (S.boundary.map (e (z * _root_.Circle.exp r))))
        (D normalVector) 0 := by
      simpa only [hhorizontal, hasDerivWithinAt_univ] using hh
    simpa only [bt, boundaryWrittenTangent, fderiv_apply_one_eq_deriv] using hhAt.deriv.symm
  have htn : HasDerivAt line tangentVector 0 := by
    simpa only [line, id_eq, one_smul] using
      (hasDerivAt_id (0 : ℝ)).smul_const tangentVector
  let I := Icc (0 : ℝ) (2 * SurfaceOuterCollar.uniformTime f bc)
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, htwo.le⟩
  have htmaps : MapsTo line I H := by
    intro r hr
    change 0 ≤ r * tangentVector 1
    simpa only [tangentVector_apply_one, mul_one] using hr.1
  have hvertical : P ∘ line =
      (fun t : ℝ => E.extend boundaryModel (SurfaceOuterCollar.curve f bc (q z, t))) := by
    funext t
    change E.extend boundaryModel (SurfaceOuterCollar.curve f bc
      (q (z * _root_.Circle.exp (t * tangentVector 0)), t * tangentVector 1)) = _
    simp only [tangentVector_apply_zero, tangentVector_apply_one, mul_zero, mul_one,
      _root_.Circle.exp_zero]
  have htime : HasDerivWithinAt
      (fun t : ℝ => E.extend boundaryModel (SurfaceOuterCollar.curve f bc (q z, t)))
      (D tangentVector) I 0 := by
    have hh := hD0.comp_hasDerivWithinAt_of_eq (0 : ℝ) htn.hasDerivWithinAt htmaps
      (by simp only [line, zero_smul])
    simpa only [hvertical] using hh
  have hODE : HasDerivWithinAt
      (fun t : ℝ => E.extend boundaryModel (SurfaceOuterCollar.curve f bc (q z, t))) nu I 0 := by
    have hsrc : SurfaceOuterCollar.curve f bc (q z, 0) ∈ E.source := by
      rw [SurfaceOuterCollar.curve_zero]
      exact hp
    let vAt : S.core.carrier → Plane := fun y => mvfderiv boundaryModel
      (E.extend boundaryModel) y (SurfaceOuterCollarField.normalizedInwardField f bc y)
    have hh := SurfaceOuterCollar.chartCurve_hasDerivWithinAt E (S.core.orientation.smooth hE)
      (SurfaceOuterCollarField.normalizedInwardField f bc)
      (fun t : ℝ => SurfaceOuterCollar.curve f bc (q z, t)) I
      (SurfaceOuterCollar.curve_isMIntegralCurveOn f bc (q z)) h0I hsrc
    change HasDerivWithinAt
      (fun t : ℝ => E.extend boundaryModel (SurfaceOuterCollar.curve f bc (q z, t)))
      (vAt (SurfaceOuterCollar.curve f bc (q z, 0))) I 0 at hh
    rw [SurfaceOuterCollar.curve_zero] at hh
    exact hh
  have hUI : UniqueDiffWithinAt ℝ I 0 := uniqueDiffOn_Icc htwo 0 h0I
  have hcol1 : D tangentVector = nu :=
    (htime.derivWithin hUI).symm.trans (hODE.derivWithin hUI)
  have hDL : D = L := by
    apply ContinuousLinearMap.ext
    intro x
    change D x = x 0 • bt + x 1 • nu
    calc
      D x = D (x 0 • normalVector + x 1 • tangentVector) :=
        congrArg D (vector_eq_coordinates x)
      _ = x 0 • D normalVector + x 1 • D tangentVector := by simp only [map_add, map_smul]
      _ = x 0 • bt + x 1 • nu := by rw [hcol0, hcol1]
  have hD : HasFDerivWithinAt P L H 0 := by
    rw [hDL] at hD0
    exact hD0
  have hPos : 0 < epsilon * L.det := hFrame z E hE hp
  have hDF : ContinuousWithinAt (fun x : Plane => fderivWithin ℝ P H x) H 0 :=
    hC.continuousWithinAt_fderivWithin hUD (by simp) h0H
  have hDet : ContinuousWithinAt (fun x : Plane => (fderivWithin ℝ P H x).det) H 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt hDF
  have hPhi : ContinuousWithinAt (fun x : Plane => epsilon * (fderivWithin ℝ P H x).det) H 0 :=
    continuousWithinAt_const.mul hDet
  have hPos0 : 0 < epsilon * (fderivWithin ℝ P H (0 : Plane)).det := by
    rw [hD.fderivWithin (hUD 0 h0H)]
    exact hPos
  have hPositive : ∀ᶠ x in 𝓝[H] (0 : Plane), 0 < epsilon * (fderivWithin ℝ P H x).det :=
    hPhi.eventually (Ioi_mem_nhds hPos0)
  have hLineMaps : MapsTo line (Ioi (0 : ℝ)) H := by
    intro t ht
    change 0 ≤ t * tangentVector 1
    simpa only [tangentVector_apply_one, mul_one] using ht.le
  have hLine : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[H] (0 : Plane)) := by
    have hLC : ContinuousWithinAt line (Ioi (0 : ℝ)) (0 : ℝ) :=
      (continuous_id.smul continuous_const : Continuous line).continuousWithinAt
    have hh := hLC.tendsto_nhdsWithin hLineMaps
    simpa only [line, zero_smul] using hh
  have hHnhds (t : ℝ) (ht : 0 < t) : H ∈ 𝓝 (line t) := by
    have hJt : line t ∈ J := by
      change 0 < t * tangentVector 1
      simpa only [tangentVector_apply_one, mul_one] using ht
    exact mem_of_superset (hJopen.mem_nhds hJt) hJH
  have hAtTime (t : ℝ) : A (line t) = SurfaceOuterCollar.curve f bc (q z, t) := by
    change SurfaceOuterCollar.curve f bc
      (q (z * _root_.Circle.exp (t * tangentVector 0)), t * tangentVector 1) = _
    simp only [tangentVector_apply_zero, tangentVector_apply_one, mul_zero, mul_one,
      _root_.Circle.exp_zero]
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SurfaceOuterCollar.curve f bc (q z, t) ∈ E.source ∧
      0 < epsilon * (fderiv ℝ P (line t)).det := by
    have hpull := hLine.eventually (hAin.and hPositive)
    have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    exact (htpos.and hpull).mono fun t ht => by
      refine ⟨?_, ?_⟩
      · simpa only [hAtTime] using ht.2.1
      · have hh := ht.2.2
        rw [fderivWithin_of_mem_nhds (hHnhds t ht.1)] at hh
        exact hh
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhdsWithin_iff.mp hgood
  have heps := (SurfaceOuterCollar.collarWidth_spec f bc).1
  refine ⟨min radius (SurfaceOuterCollar.collarWidth f bc / 2),
    lt_min hradius (half_pos heps),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self heps), ?_⟩
  intro t ht htdelta
  have htradius : t < radius := lt_of_lt_of_le htdelta (min_le_left _ _)
  have htball : t ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htradius
  exact hball ⟨htball, ht⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarOrientationTransport
