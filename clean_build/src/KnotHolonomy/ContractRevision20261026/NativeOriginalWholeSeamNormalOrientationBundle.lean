import KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreOrientationBundle
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMapBundle

/- Separate proof/API repair of the frozen same-branch44+20 assembly. One candidate owner; all64 declaration headers preserved. Original standalone bodies and source001 remain immutable. -/

/- BEGIN REPAIRED POSTIMPORT BODY KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity -/
section

/-!
Actual whole-seam continuation of the original paired orientation density.
The maps below retain the original knot tube, the original positive angular
parameter, the original normal coordinates, the original G and every original
seam time.  A total real-time extension is used only on its proved open domain.
The inverse angular chart is used to prove nonvanishing of actual derivatives;
it is not a replacement for the original parametrization.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor
open KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity
open KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs


namespace KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity

variable {K : Representative} {d : ImmersedDisk K}

/-- A total extension of the SAME real seam parameter, equal to it on the
entire original seam interval. -/
def originalRealSeamTime (d : ImmersedDisk K) (t : ℝ) : SeamTime d :=
  if h : -globalCollarWidth d < t then ⟨t, h⟩
  else ⟨0, by change -globalCollarWidth d < 0; linarith [(globalCollarWidth_properties d).1]⟩

theorem originalRealSeamTime_value (t : ℝ) (ht : -globalCollarWidth d < t) :
    (originalRealSeamTime d t : ℝ) = t := by
  simp only [originalRealSeamTime, dif_pos ht]

theorem originalRealSeamTime_eq (t : SeamTime d) :
    originalRealSeamTime d (t : ℝ) = t := by
  apply Subtype.ext
  exact originalRealSeamTime_value _ t.property

theorem originalRealSeamTime_contMDiffAt (t : ℝ) (ht : -globalCollarWidth d < t) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (originalRealSeamTime d) t := by
  have he : (Subtype.val ∘ originalRealSeamTime d) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact originalRealSeamTime_value s hs
  exact (ContMDiffAt.subtypeVal_comp_iff (seamTimeOpen d)
    (originalRealSeamTime d) t).mp (contMDiffAt_id.congr_of_eventuallyEq he)

/-- Fixed Euclidean maps, with time first and the literal positive angle
second.  No dependent choice of coordinate map occurs along the time curve. -/
def originalWholeSeamParameter4 (d : ImmersedDisk K) (c : Circle) (u : E4) :
    Source × SeamTime d :=
  ((c * Circle.exp (u 1), (radialCoordinates u).2.2), originalRealSeamTime d (u 0))

def originalWholeSeamParameter2 (d : ImmersedDisk K) (c : Circle) (u : E2) :
    Circle × SeamTime d :=
  (c * Circle.exp (u 1), originalRealSeamTime d (u 0))

def originalWholeSeamAmbient (d : ImmersedDisk K) (side : Bool) (c : Circle) : E4 → Ambient d :=
  wholeSeamTubeMap d side ∘ originalWholeSeamParameter4 d c

def originalWholeSeamSurface (d : ImmersedDisk K) (side : Bool) (c : Circle) : E2 → Surface d :=
  originalSurfaceSeam (d := d) side ∘ originalWholeSeamParameter2 d c

def originalTimePoint2 (t : ℝ) : E2 := WithLp.toLp 2 ![t, 0]

def originalTimePoint4 (t : ℝ) : E4 := sourcePlane (originalTimePoint2 t)

@[simp] theorem originalTimePoint2_zero (t : ℝ) : originalTimePoint2 t 0 = t := rfl
@[simp] theorem originalTimePoint2_one (t : ℝ) : originalTimePoint2 t 1 = 0 := rfl
@[simp] theorem originalTimePoint4_coordinates (t : ℝ) :
    radialCoordinates (originalTimePoint4 t) = (t, (0, 0)) := by
  exact radialCoordinates_sourcePlane (originalTimePoint2 t)
@[simp] theorem originalTimePoint4_zero (t : ℝ) : originalTimePoint4 t 0 = t :=
  congrArg Prod.fst (originalTimePoint4_coordinates t)
@[simp] theorem originalTimePoint4_one (t : ℝ) : originalTimePoint4 t 1 = 0 :=
  congrArg (fun p : ℝ × (ℝ × E2) => p.2.1) (originalTimePoint4_coordinates t)

theorem originalTimePoint2_continuous : Continuous originalTimePoint2 := by
  have he : originalTimePoint2 = fun t : ℝ => t • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    funext t
    ext i
    fin_cases i <;> simp [originalTimePoint2, EuclideanSpace.basisFun_apply]
  rw [he]
  exact continuous_id.smul continuous_const

theorem originalTimePoint4_continuous : Continuous originalTimePoint4 :=
  sourcePlane.continuous.comp originalTimePoint2_continuous

@[simp] theorem originalWholeSeamParameter4_timePoint (c : Circle) (t : ℝ) :
    originalWholeSeamParameter4 d c (originalTimePoint4 t) =
      ((c, (0 : E2)), originalRealSeamTime d t) := by
  simp only [originalWholeSeamParameter4, originalTimePoint4_one,
    originalTimePoint4_zero, Circle.exp_zero, mul_one, originalTimePoint4_coordinates]

@[simp] theorem originalWholeSeamParameter2_timePoint (c : Circle) (t : ℝ) :
    originalWholeSeamParameter2 d c (originalTimePoint2 t) =
      (c, originalRealSeamTime d t) := by
  simp only [originalWholeSeamParameter2, originalTimePoint2_one,
    originalTimePoint2_zero, Circle.exp_zero, mul_one]

@[simp] theorem originalWholeSeamAmbient_timePoint (side : Bool) (c : Circle) (t : ℝ) :
    originalWholeSeamAmbient d side c (originalTimePoint4 t) =
      surfaceMap d (originalSurfaceSeam (d := d) side (c, originalRealSeamTime d t)) := by
  unfold originalWholeSeamAmbient
  rw [Function.comp_apply, originalWholeSeamParameter4_timePoint,
    originalSurfaceSeam_surfaceMap]
  exact congrArg (fun p => originalSeamMap d side (p, originalRealSeamTime d t))
    (tubeMap_zero (endKnot (K := K) side) c)

@[simp] theorem originalWholeSeamSurface_timePoint (side : Bool) (c : Circle) (t : ℝ) :
    originalWholeSeamSurface d side c (originalTimePoint2 t) =
      originalSurfaceSeam (d := d) side (c, originalRealSeamTime d t) := by
  rw [originalWholeSeamSurface, Function.comp_apply, originalWholeSeamParameter2_timePoint]

theorem originalWholeSeamParameter4_contMDiffAt (c : Circle) (u : E4)
    (hu : -globalCollarWidth d < u 0) :
    ContMDiffAt 𝓘(ℝ, E4) wholeSeamTubeModel ∞ (originalWholeSeamParameter4 d c) u := by
  have ha : ContMDiff 𝓘(ℝ, E4) (𝓡 1) ∞ (fun x : E4 => c * Circle.exp (x 1)) :=
    contMDiff_const.mul (contMDiff_circleExp.comp
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : E4 →L[ℝ] ℝ).contMDiff)
  have hn : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E2) ∞ (fun x : E4 => (radialCoordinates x).2.2) :=
    radialCoordinates.contDiff.snd.snd.contMDiff
  have ht := (originalRealSeamTime_contMDiffAt (u 0) hu).comp u
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).contMDiff.contMDiffAt
  exact (ha.contMDiffAt.prodMk hn.contMDiffAt).prodMk ht

theorem originalWholeSeamParameter2_contMDiffAt (c : Circle) (u : E2)
    (hu : -globalCollarWidth d < u 0) :
    ContMDiffAt 𝓘(ℝ, E2) surfaceEndModel ∞ (originalWholeSeamParameter2 d c) u := by
  have ha : ContMDiff 𝓘(ℝ, E2) (𝓡 1) ∞ (fun x : E2 => c * Circle.exp (x 1)) :=
    contMDiff_const.mul (contMDiff_circleExp.comp
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ).contMDiff)
  have ht := (originalRealSeamTime_contMDiffAt (u 0) hu).comp u
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ).contMDiff.contMDiffAt
  exact ha.contMDiffAt.prodMk ht

theorem originalWholeSeamAmbient_contMDiffAt (G : Geometry d) (side : Bool)
    (c : Circle) (u : E4) (hu : -globalCollarWidth d < u 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ (originalWholeSeamAmbient d side c) u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamTubeMap_contMDiff G side).contMDiffAt.comp u
    (originalWholeSeamParameter4_contMDiffAt c u hu)

theorem originalWholeSeamSurface_contMDiffAt (G : Geometry d) (side : Bool)
    (c : Circle) (u : E2) (hu : -globalCollarWidth d < u 0) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (originalWholeSeamSurface d side c) u := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (originalSurfaceSeam_smooth G side).contMDiffAt.comp u
    (originalWholeSeamParameter2_contMDiffAt c u hu)

/-- The genuine angular chart supplies a local inverse to the literal
four-parameter map.  The map being differentiated remains c * exp(angle). -/
theorem originalWholeSeamParameter4_derivative_injective (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t) :
    Injective (mfderiv 𝓘(ℝ, E4) wholeSeamTubeModel
      (originalWholeSeamParameter4 d c) (originalTimePoint4 t)) := by
  obtain ⟨e, he0, hec, he, hes, hei⟩ := exists_angular_chart c
  let x := originalTimePoint4 t
  let Q := originalWholeSeamParameter4 d c
  let R : Source × SeamTime d → E4 := fun p =>
    radialCoordinates.symm ((p.2 : ℝ), (e.symm p.1.1, p.1.2))
  have hQ := (originalWholeSeamParameter4_contMDiffAt c x (by simpa [x] using ht))
  have hc : (Q x).1.1 ∈ e.target := by
    change c * Circle.exp (x 1) ∈ e.target
    simpa only [x, originalTimePoint4_one, Circle.exp_zero, mul_one, hec] using e.map_source he0
  have hR : ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, E4) ∞ R (Q x) := by
    have htime : ContMDiff wholeSeamTubeModel 𝓘(ℝ, ℝ) ∞
        (fun p : Source × SeamTime d => (p.2 : ℝ)) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞)
        (U := seamTimeOpen d)).comp contMDiff_snd
    have hangle : ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, ℝ) ∞
        (fun p : Source × SeamTime d => e.symm p.1.1) (Q x) :=
      (hei.contMDiffAt (e.open_target.mem_nhds hc)).comp (Q x)
        (contMDiffAt_fst.comp (Q x) contMDiffAt_fst)
    have hnormal : ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, E2) ∞
        (fun p : Source × SeamTime d => p.1.2) (Q x) :=
      contMDiffAt_snd.comp (Q x) contMDiffAt_fst
    exact (radialCoordinates.symm.contDiff : ContDiff ℝ ∞ radialCoordinates.symm).contMDiff.contMDiffAt.comp (Q x)
      (htime.contMDiffAt.prodMk_space (hangle.prodMk_space hnormal))
  have hangle : ∀ᶠ u : E4 in 𝓝 x, u 1 ∈ e.source := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).continuousAt.eventually
      (e.open_source.mem_nhds (by simpa only [x, originalTimePoint4_one] using he0))
  have htime : ∀ᶠ u : E4 in 𝓝 x, -globalCollarWidth d < u 0 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)).mem_nhds (by simpa [x] using ht)
  have hRQ : R ∘ Q =ᶠ[𝓝 x] id := by
    filter_upwards [hangle, htime] with u hua hut
    change radialCoordinates.symm
      ((originalRealSeamTime d (u 0) : ℝ), (e.symm (c * Circle.exp (u 1)), (radialCoordinates u).2.2)) = u
    rw [originalRealSeamTime_value _ hut, ← he (u 1), e.left_inv hua]
    exact radialCoordinates.symm_apply_apply u
  have hleft : LeftInverse (mfderiv wholeSeamTubeModel 𝓘(ℝ, E4) R (Q x))
      (mfderiv 𝓘(ℝ, E4) wholeSeamTubeModel Q x) := by
    intro v
    have h := mfderiv_comp_apply x (hR.mdifferentiableAt (by simp))
      (hQ.mdifferentiableAt (by simp)) v
    rw [hRQ.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  exact hleft.injective

/-- The same argument on the actual surface parameters has no normal slots. -/
theorem originalWholeSeamParameter2_derivative_injective (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t) :
    Injective (mfderiv 𝓘(ℝ, E2) surfaceEndModel
      (originalWholeSeamParameter2 d c) (originalTimePoint2 t)) := by
  obtain ⟨e, he0, hec, he, hes, hei⟩ := exists_angular_chart c
  let x := originalTimePoint2 t
  let Q := originalWholeSeamParameter2 d c
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let R : Circle × SeamTime d → E2 := fun p =>
    (p.2 : ℝ) • b 0 + e.symm p.1 • b 1
  have hQ := (originalWholeSeamParameter2_contMDiffAt c x (by simpa [x] using ht))
  have hc : (Q x).1 ∈ e.target := by
    change c * Circle.exp (x 1) ∈ e.target
    simpa only [x, originalTimePoint2_one, Circle.exp_zero, mul_one, hec] using e.map_source he0
  have hR : ContMDiffAt surfaceEndModel 𝓘(ℝ, E2) ∞ R (Q x) := by
    have htime : ContMDiff surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p : Circle × SeamTime d => (p.2 : ℝ)) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞)
        (U := seamTimeOpen d)).comp contMDiff_snd
    have hangle : ContMDiffAt surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p : Circle × SeamTime d => e.symm p.1) (Q x) :=
      (hei.contMDiffAt (e.open_target.mem_nhds hc)).comp (Q x) contMDiffAt_fst
    exact (htime.contMDiffAt.smul contMDiffAt_const).add
      (hangle.smul contMDiffAt_const)
  have hangle : ∀ᶠ u : E2 in 𝓝 x, u 1 ∈ e.source :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt.eventually
      (e.open_source.mem_nhds (by simpa only [x, originalTimePoint2_one] using he0))
  have htime : ∀ᶠ u : E2 in 𝓝 x, -globalCollarWidth d < u 0 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).mem_nhds (by simpa [x] using ht)
  have hRQ : R ∘ Q =ᶠ[𝓝 x] id := by
    filter_upwards [hangle, htime] with u hua hut
    change (originalRealSeamTime d (u 0) : ℝ) • b 0 +
      e.symm (c * Circle.exp (u 1)) • b 1 = u
    rw [originalRealSeamTime_value _ hut, ← he (u 1), e.left_inv hua]
    ext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hleft : LeftInverse (mfderiv surfaceEndModel 𝓘(ℝ, E2) R (Q x))
      (mfderiv 𝓘(ℝ, E2) surfaceEndModel Q x) := by
    intro v
    have h := mfderiv_comp_apply x (hR.mdifferentiableAt (by simp))
      (hQ.mdifferentiableAt (by simp)) v
    rw [hRQ.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  exact hleft.injective

theorem originalWholeSeamAmbient_derivative_injective (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Injective (mfderiv 𝓘(ℝ, E4) (𝓡 4)
      (originalWholeSeamAmbient d side c) (originalTimePoint4 t)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hp : (originalWholeSeamParameter4 d c (originalTimePoint4 t)).1 ∈
      extendedDomainOpen (endKnot (K := K) side) := by
    rw [originalWholeSeamParameter4_timePoint]
    change ‖(0 : E2)‖ < extendedRadius (endKnot (K := K) side)
    simpa only [norm_zero] using extendedRadius_pos (endKnot (K := K) side)
  rw [originalWholeSeamAmbient, mfderiv_comp _
    ((wholeSeamTubeMap_contMDiff G side).mdifferentiableAt (by simp))
    ((originalWholeSeamParameter4_contMDiffAt c _ (by simpa using ht)).mdifferentiableAt (by simp))]
  exact (wholeSeamTube_mfderiv_bijective G side _ hp).1.comp
    (originalWholeSeamParameter4_derivative_injective c t ht)

theorem originalWholeSeamSurface_derivative_injective (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Injective (mfderiv 𝓘(ℝ, E2) (𝓡 2)
      (originalWholeSeamSurface d side c) (originalTimePoint2 t)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hS : Injective (mfderiv surfaceEndModel (𝓡 2)
      (originalSurfaceSeam (d := d) side)
      (originalWholeSeamParameter2 d c (originalTimePoint2 t))) := by
    cases side
    · exact G.innerSurfaceSeam_immersion.mfderiv_injective (by simp) _
    · exact G.outerSurfaceSeam_immersion.mfderiv_injective (by simp) _
  rw [originalWholeSeamSurface, mfderiv_comp _
    ((originalSurfaceSeam_smooth G side).mdifferentiableAt (by simp))
    ((originalWholeSeamParameter2_contMDiffAt c _ (by simpa using ht)).mdifferentiableAt (by simp))]
  exact hS.comp (originalWholeSeamParameter2_derivative_injective c t ht)

/-- The actual four- and two-densities use fixed maps and the actual G forms. -/
def originalWholeSeamAmbientDensity (G : Geometry d) (side : Bool) (c : Circle) (t : ℝ) : ℝ :=
  letI := G.ambientCharts
  orientationPullbackDensity G.ambientOrientation (originalWholeSeamAmbient d side c)
    (originalTimePoint4 t)

def originalWholeSeamSurfaceDensity (G : Geometry d) (side : Bool) (c : Circle) (t : ℝ) : ℝ :=
  letI := G.surfaceCharts
  orientationPullbackDensity G.surfaceOrientation (originalWholeSeamSurface d side c)
    (originalTimePoint2 t)

theorem originalWholeSeamAmbientDensity_continuousOn (G : Geometry d)
    (side : Bool) (c : Circle) :
    ContinuousOn (originalWholeSeamAmbientDensity G side c) (Ioi (-globalCollarWidth d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := orientationPullbackDensity_continuousOn G.ambientOrientation
    (originalWholeSeamAmbient d side c) {u : E4 | -globalCollarWidth d < u 0}
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0))
    (fun u hu => originalWholeSeamAmbient_contMDiffAt G side c u hu)
  exact h.comp originalTimePoint4_continuous.continuousOn (fun t ht => by simpa using ht)

theorem originalWholeSeamSurfaceDensity_continuousOn (G : Geometry d)
    (side : Bool) (c : Circle) :
    ContinuousOn (originalWholeSeamSurfaceDensity G side c) (Ioi (-globalCollarWidth d)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := orientationPullbackDensity_continuousOn G.surfaceOrientation
    (originalWholeSeamSurface d side c) {u : E2 | -globalCollarWidth d < u 0}
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    (fun u hu => originalWholeSeamSurface_contMDiffAt G side c u hu)
  exact h.comp originalTimePoint2_continuous.continuousOn (fun t ht => by simpa using ht)

theorem originalWholeSeamAmbientDensity_ne_zero (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    originalWholeSeamAmbientDensity G side c t ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact orientationPullbackDensity_ne_zero G.ambientOrientation _ _
    (originalWholeSeamAmbient_derivative_injective G side c t ht)

theorem originalWholeSeamSurfaceDensity_ne_zero (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    originalWholeSeamSurfaceDensity G side c t ≠ 0 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact orientationPullbackDensity_ne_zero G.surfaceOrientation _ _
    (originalWholeSeamSurface_derivative_injective G side c t ht)

section DensityHelpers
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem originalDensity_eq_of_germ (O : SmoothOrientation (n := n) M)
    (f g : Model n → M) (x : Model n) (he : f =ᶠ[𝓝 x] g) :
    orientationPullbackDensity O f x = orientationPullbackDensity O g x := by
  have htransport (a b : M) (hab : a = b)
      (v : Fin n → TangentSpace (𝓡 n) a) :
      O.topForm b (fun i => tangentSpaceCast (𝓡 n) a b (v i)) = O.topForm a v := by
    subst b
    rfl
  have hx : f x = g x := he.eq_of_nhds
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓡 n)
  unfold orientationPullbackDensity
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply]
  exact htransport (g x) (f x) hx.symm
    (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) g x
      (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- Translation is used only to compare the fixed whole-seam map with the
already constructed negative-core germ.  Its full derivative is identity. -/
theorem originalDensity_translate (O : SmoothOrientation (n := n) M)
    (f : Model n → M) (x : Model n)
    (hf : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) f x) :
    orientationPullbackDensity O (fun u => f (x + u)) 0 =
      orientationPullbackDensity O f x := by
  have htr : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n)
      (fun u : Model n => x + u) 0 :=
    ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun u : Model n => x + u)).contMDiff).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n)
      (fun u : Model n => x + u) 0 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + 0)).symm.toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model n)).toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
    rfl
  have hf' : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) f (x + 0) := by simpa using hf
  have hc := mfderiv_comp (0 : Model n) hf' htr
  unfold orientationPullbackDensity
  change O.topForm (f (x + 0))
    (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) (f ∘ (fun u => x + u)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model n)).symm
        (EuclideanSpace.basisFun (Fin n) ℝ i))) =
    O.topForm (f x)
      (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) f x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (EuclideanSpace.basisFun (Fin n) ℝ i)))
  have hcol (i : Fin n) :
      mfderiv 𝓘(ℝ, Model n) (𝓡 n) (f ∘ (fun u => x + u)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model n)).symm
          (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      mfderiv 𝓘(ℝ, Model n) (𝓡 n) f (x + 0)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + 0)).symm
          (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
    rw [hc, hd]
    change mfderiv 𝓘(ℝ, Model n) (𝓡 n) f (x + 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + 0)).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model n))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model n)).symm
            (EuclideanSpace.basisFun (Fin n) ℝ i)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  calc
    _ = O.topForm (f (x + 0))
        (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) f (x + 0)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + 0)).symm
            (EuclideanSpace.basisFun (Fin n) ℝ i))) :=
      congrArg (O.topForm (f (x + 0))) (funext hcol)
    _ = _ := congrArg
      (fun y : Model n => O.topForm (f y)
        (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) f y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
            (EuclideanSpace.basisFun (Fin n) ℝ i)))) (add_zero x)

end DensityHelpers

/-- Equality of actual maps in a genuine negative-time neighbourhood.  Both
normal coordinates and the literal angular direction are retained. -/
theorem originalWholeSeamAmbient_negative_germ (side : Bool) (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t ∧ t < 0) :
    (fun u : E4 => originalWholeSeamAmbient d side c (originalTimePoint4 t + u)) =ᶠ[𝓝 0]
      (ambientCore d ∘ originalNegativeCoreAmbient d side c t) := by
  have hnear : ∀ᶠ u : E4 in 𝓝 0,
      -globalCollarWidth d < t + u 0 ∧ t + u 0 < 0 := by
    have hc : Continuous (fun u : E4 => t + u 0) :=
      continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)
    exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using ht))
  filter_upwards [hnear] with u hu
  have hv : (originalRealSeamTime d (t + u 0) : ℝ) = t + u 0 :=
    originalRealSeamTime_value _ hu.1
  have hnonpos : (originalRealSeamTime d (t + u 0) : ℝ) ≤ 0 := by rw [hv]; exact hu.2.le
  have htime : compactSeamTime d (originalRealSeamTime d (t + u 0)) hnonpos =
      originalInteriorCollarTime d (-t - u 0) := by
    apply Subtype.ext
    change -(originalRealSeamTime d (t + u 0) : ℝ) = _
    rw [hv, originalInteriorCollarTime_value _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    ring
  have hn : (radialCoordinates (originalTimePoint4 t + u)).2.2 = (radialCoordinates u).2.2 := by
    rw [map_add, originalTimePoint4_coordinates]
    simp
  cases side with
  | false =>
      simp only [originalWholeSeamAmbient, Function.comp_apply, wholeSeamTubeMap,
        originalWholeSeamParameter4, PiLp.add_apply, originalTimePoint4_zero,
        originalTimePoint4_one, zero_add, hn, originalSeamMap, Bool.false_eq_true,
        ite_false, innerSeam, hnonpos, dif_pos, htime,
        originalNegativeCoreAmbient, originalNegativeCoreAmbientExterior,
        globalInnerCollar, endKnot]
  | true =>
      simp only [originalWholeSeamAmbient, Function.comp_apply, wholeSeamTubeMap,
        originalWholeSeamParameter4, PiLp.add_apply, originalTimePoint4_zero,
        originalTimePoint4_one, zero_add, hn, originalSeamMap, ite_true,
        outerSeam, hnonpos, dif_pos, htime,
        originalNegativeCoreAmbient, originalNegativeCoreAmbientExterior,
        globalOuterCollar, endKnot]

theorem originalWholeSeamSurface_negative_germ (side : Bool) (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t ∧ t < 0) :
    (fun u : E2 => originalWholeSeamSurface d side c (originalTimePoint2 t + u)) =ᶠ[𝓝 0]
      (surfaceCore d ∘ originalNegativeCoreSurface d side c t) := by
  have hnear : ∀ᶠ u : E2 in 𝓝 0,
      -globalCollarWidth d < t + u 0 ∧ t + u 0 < 0 := by
    have hc : Continuous (fun u : E2 => t + u 0) :=
      continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
    exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using ht))
  filter_upwards [hnear] with u hu
  have hv : (originalRealSeamTime d (t + u 0) : ℝ) = t + u 0 :=
    originalRealSeamTime_value _ hu.1
  have hnonpos : (originalRealSeamTime d (t + u 0) : ℝ) ≤ 0 := by rw [hv]; exact hu.2.le
  have htime : compactSeamTime d (originalRealSeamTime d (t + u 0)) hnonpos =
      originalInteriorCollarTime d (-t - u 0) := by
    apply Subtype.ext
    change -(originalRealSeamTime d (t + u 0) : ℝ) = _
    rw [hv, originalInteriorCollarTime_value _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    ring
  cases side with
  | false =>
      simp only [originalWholeSeamSurface, Function.comp_apply, originalWholeSeamParameter2,
        PiLp.add_apply, originalTimePoint2_zero, originalTimePoint2_one, zero_add,
        originalSurfaceSeam, Bool.false_eq_true, ite_false, innerSurfaceSeam,
        hnonpos, dif_pos, htime, originalNegativeCoreSurface]
  | true =>
      simp only [originalWholeSeamSurface, Function.comp_apply, originalWholeSeamParameter2,
        PiLp.add_apply, originalTimePoint2_zero, originalTimePoint2_one, zero_add,
        originalSurfaceSeam, ite_true, outerSurfaceSeam,
        hnonpos, dif_pos, htime, originalNegativeCoreSurface]

theorem originalWholeSeamAmbientDensity_negative_eq (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    originalWholeSeamAmbientDensity G side c t = originalNegativeCoreAmbientDensity G side c t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hf := (originalWholeSeamAmbient_contMDiffAt G side c (originalTimePoint4 t)
    (by simpa using ht.1)).mdifferentiableAt (by simp)
  exact (originalDensity_translate G.ambientOrientation _ _ hf).symm.trans
    (originalDensity_eq_of_germ G.ambientOrientation _ _ 0
      (originalWholeSeamAmbient_negative_germ side c t ht))

theorem originalWholeSeamSurfaceDensity_negative_eq (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    originalWholeSeamSurfaceDensity G side c t = originalNegativeCoreSurfaceDensity G side c t := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hf := (originalWholeSeamSurface_contMDiffAt G side c (originalTimePoint2 t)
    (by simpa using ht.1)).mdifferentiableAt (by simp)
  exact (originalDensity_translate G.surfaceOrientation _ _ hf).symm.trans
    (originalDensity_eq_of_germ G.surfaceOrientation _ _ 0
      (originalWholeSeamSurface_negative_germ side c t ht))

/-- A finite-dimensional real intermediate-value argument.  All hypotheses
are supplied below by the actual G maps on the entire original interval. -/
theorem positive_of_continuousOn_nonzero_anchor {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi a)) (hn : ∀ t ∈ Ioi a, f t ≠ 0)
    (t0 : ℝ) (ht0 : t0 ∈ Ioi a) (hp : 0 < f t0) :
    ∀ t ∈ Ioi a, 0 < f t := by
  intro t ht
  by_contra h
  have hle : f t ≤ 0 := le_of_not_gt h
  have hzero : (0 : ℝ) ∈ Icc (f t) (f t0) := ⟨hle, hp.le⟩
  obtain ⟨s, hs, he⟩ := isPreconnected_Ioi.intermediate_value ht ht0 hf hzero
  exact hn s hs he

/-- Actual G-only propagation: no end, radius, normal pair, sign or time
range has been changed.  In particular time zero is an interior seam time. -/
theorem originalWholeSeamDensity_product_pos (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    0 < originalWholeSeamAmbientDensity G side c t *
      originalWholeSeamSurfaceDensity G side c t := by
  have hc := (originalWholeSeamAmbientDensity_continuousOn G side c).mul
    (originalWholeSeamSurfaceDensity_continuousOn G side c)
  have hn : ∀ s ∈ Ioi (-globalCollarWidth d),
      originalWholeSeamAmbientDensity G side c s * originalWholeSeamSurfaceDensity G side c s ≠ 0 :=
    fun s hs => mul_ne_zero (originalWholeSeamAmbientDensity_ne_zero G side c s hs)
      (originalWholeSeamSurfaceDensity_ne_zero G side c s hs)
  have hanchor : 0 < originalWholeSeamAmbientDensity G side c (originalCoreAnchorTime d) *
      originalWholeSeamSurfaceDensity G side c (originalCoreAnchorTime d) := by
    rw [originalWholeSeamAmbientDensity_negative_eq G side c _ (originalCoreAnchorTime_mem d),
      originalWholeSeamSurfaceDensity_negative_eq G side c _ (originalCoreAnchorTime_mem d)]
    exact originalCoreAnchor_product_pos G side c
  exact positive_of_continuousOn_nonzero_anchor hc hn _ (originalCoreAnchorTime_mem d).1
    hanchor t ht

/-- The unchanged literal nonnegative end times, including zero, are all
covered by the actual whole-seam positivity statement. -/
theorem originalWholeSeamDensity_product_pos_endTime (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    0 < originalWholeSeamAmbientDensity G side c (t : ℝ) *
      originalWholeSeamSurfaceDensity G side c (t : ℝ) := by
  apply originalWholeSeamDensity_product_pos G side c
  have hw := (globalCollarWidth_properties d).1
  have ht := t.property
  change 0 ≤ (t : ℝ) at ht
  linarith

end KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity

end -- close the original open noncomputable section
end -- close assembly isolation section
/- END REPAIRED POSTIMPORT BODY KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity -/

/- BEGIN REPAIRED POSTIMPORT BODY KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientation -/
section

/-!
Literal normal columns and the original surface-first normal orientation.
The two normal vectors are exactly wholeSeamNormalVelocity applied to the
original ordered Euclidean normal pair.  The proof uses the actual full
whole-seam derivative, both original G orientations, and the whole-time
paired density.  No frame reflection or equality of old and new liftings is
assumed or introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations
open KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity
open KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift


namespace KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientation

variable {K : Representative} {d : ImmersedDisk K}

/-- The original last two Euclidean coordinates, without a sign change. -/
def originalNormalPlane : E2 →L[ℝ] E4 :=
  splitFour.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)

@[simp] theorem originalNormalPlane_radialCoordinates (v : E2) :
    radialCoordinates (originalNormalPlane v) = (0, (0, v)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl

theorem originalNormalPlane_coordinates (v : E2) :
    originalNormalPlane v = WithLp.toLp 2 ![0, 0, v 0, v 1] := by
  apply splitFour.injective
  change splitFour (splitFour.symm (0, v)) = _
  rw [splitFour.apply_symm_apply]
  ext i <;> fin_cases i <;> rfl

@[simp] theorem originalNormalPlane_basis_zero :
    originalNormalPlane (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      EuclideanSpace.basisFun (Fin 4) ℝ 2 := by
  rw [originalNormalPlane_coordinates]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp] theorem originalNormalPlane_basis_one :
    originalNormalPlane (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      EuclideanSpace.basisFun (Fin 4) ℝ 3 := by
  rw [originalNormalPlane_coordinates]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp] theorem originalSourcePlane_basis_zero :
    sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      EuclideanSpace.basisFun (Fin 4) ℝ 0 := by
  rw [sourcePlane_coordinates]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp] theorem originalSourcePlane_basis_one :
    sourcePlane (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      EuclideanSpace.basisFun (Fin 4) ℝ 1 := by
  rw [sourcePlane_coordinates]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Exact maps, on their full original normal coordinate, before differentiation. -/
theorem originalWholeSeamParameter_normalSlice (c : Circle) (t : ℝ) (v : E2) :
    originalWholeSeamParameter4 d c (originalTimePoint4 t + originalNormalPlane v) =
      ((c, v), originalRealSeamTime d t) := by
  have hr : radialCoordinates (originalTimePoint4 t + originalNormalPlane v) = (t, (0, v)) := by
    rw [map_add, originalTimePoint4_coordinates, originalNormalPlane_radialCoordinates]
    simp
  have h0 : (originalTimePoint4 t + originalNormalPlane v) 0 = t := congrArg Prod.fst hr
  have h1 : (originalTimePoint4 t + originalNormalPlane v) 1 = 0 :=
    congrArg (fun p : ℝ × (ℝ × E2) => p.2.1) hr
  simp only [originalWholeSeamParameter4, h0, h1, hr, Circle.exp_zero, mul_one]

theorem originalWholeSeamAmbient_sourcePlane (side : Bool) (c : Circle) (u : E2) :
    originalWholeSeamAmbient d side c (sourcePlane u) =
      surfaceMap d (originalWholeSeamSurface d side c u) := by
  have h0 : sourcePlane u 0 = u 0 := congrArg Prod.fst (radialCoordinates_sourcePlane u)
  have h1 : sourcePlane u 1 = u 1 :=
    congrArg (fun p : ℝ × (ℝ × E2) => p.2.1) (radialCoordinates_sourcePlane u)
  unfold originalWholeSeamAmbient originalWholeSeamSurface
  rw [Function.comp_apply, Function.comp_apply]
  rw [originalSurfaceSeam_surfaceMap]
  simp only [originalWholeSeamParameter4, originalWholeSeamParameter2, h0, h1,
    radialCoordinates_sourcePlane, wholeSeamTubeMap, tubeMap_zero]

/-- Evaluate the actual derivative of the SAME parameter map on every
original normal vector.  Its circle and time components are exactly zero. -/
theorem originalWholeSeamParameter_normal_derivative (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t) (v : E2) :
    mfderiv 𝓘(ℝ, E4) wholeSeamTubeModel (originalWholeSeamParameter4 d c)
      (originalTimePoint4 t) (originalNormalPlane v) =
      wholeSeamNormalInclusion ((c, (0 : E2)), originalRealSeamTime d t) v := by
  let Q := originalWholeSeamParameter4 d c
  let x := originalTimePoint4 t
  let A : E2 → E4 := fun w => x + originalNormalPlane w
  let B : E2 → Source × SeamTime d := fun w => ((c, w), originalRealSeamTime d t)
  have he : Q ∘ A = B := funext (originalWholeSeamParameter_normalSlice c t)
  have hQ := (originalWholeSeamParameter4_contMDiffAt c x (by simpa [x] using ht)).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4) A 0 :=
    ((contDiff_const.add originalNormalPlane.contDiff : ContDiff ℝ ∞ A).contMDiff).mdifferentiableAt (by simp)
  have hA0 : A 0 = x := by simp [A]
  let v0 : TangentSpace 𝓘(ℝ, E2) (0 : E2) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm v
  have hAc : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) A 0 v0 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A 0)).symm (originalNormalPlane v) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      v0, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [A]
    rw [fderiv_const_add, originalNormalPlane.fderiv]
  have hB : mfderiv 𝓘(ℝ, E2) wholeSeamTubeModel B 0 v0 =
      wholeSeamNormalInclusion ((c, (0 : E2)), originalRealSeamTime d t) v := by
    have hb : HasMFDerivAt 𝓘(ℝ, E2) wholeSeamTubeModel B (0 : E2)
        (((0 : TangentSpace 𝓘(ℝ, E2) (0 : E2) →L[ℝ] TangentSpace (𝓡 1) c).prod
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) (0 : E2)))).prod
          (0 : TangentSpace 𝓘(ℝ, E2) (0 : E2) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ) (originalRealSeamTime d t))) :=
      ((hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓡 1) c (0 : E2)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, E2)) (0 : E2))).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ))
          (originalRealSeamTime d t) (0 : E2))
    have h := congrArg
      (fun L : TangentSpace 𝓘(ℝ, E2) (0 : E2) →L[ℝ]
        TangentSpace wholeSeamTubeModel (B 0) => L v0) hb.mfderiv
    exact h
  have hc := mfderiv_comp_apply (0 : E2)
    (show MDifferentiableAt 𝓘(ℝ, E4) wholeSeamTubeModel Q (A 0) by simpa only [hA0] using hQ)
    hA v0
  rw [he, hB, hAc, hA0] at hc
  change mfderiv 𝓘(ℝ, E4) wholeSeamTubeModel Q x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (originalNormalPlane v)) =
    wholeSeamNormalInclusion ((c, (0 : E2)), originalRealSeamTime d t) v
  exact hc.symm

/-- These are the literal wholeSeamNormalVelocity vectors, as opposed to
an arbitrary quotient representative or a chosen metric lift. -/
theorem originalWholeSeamAmbient_normal_derivative (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : E2,
      mfderiv 𝓘(ℝ, E4) (𝓡 4) (originalWholeSeamAmbient d side c)
        (originalTimePoint4 t) (originalNormalPlane v) =
      wholeSeamNormalVelocity G side
        (surfaceMap d (originalWholeSeamSurface d side c (originalTimePoint2 t))) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let x := originalTimePoint4 t
  let Q := originalWholeSeamParameter4 d c
  let T := wholeSeamTubeMap d side
  let z : Source × SeamTime d := ((c, (0 : E2)), originalRealSeamTime d t)
  have hz : z.1 ∈ extendedDomainOpen (endKnot (K := K) side) := by
    change ‖(0 : E2)‖ < extendedRadius (endKnot (K := K) side)
    simpa only [norm_zero] using extendedRadius_pos (endKnot (K := K) side)
  have hQz : Q x = z := originalWholeSeamParameter4_timePoint c t
  have hQ : MDifferentiableAt 𝓘(ℝ, E4) wholeSeamTubeModel Q x :=
    (originalWholeSeamParameter4_contMDiffAt c x (by simpa [x] using ht)).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt wholeSeamTubeModel (𝓡 4) T z :=
    (wholeSeamTubeMap_contMDiff G side).mdifferentiableAt (by simp)
  have hpoint : T z = surfaceMap d
      (originalWholeSeamSurface d side c (originalTimePoint2 t)) := by
    have h := originalWholeSeamAmbient_timePoint (d := d) side c t
    rw [originalWholeSeamAmbient, Function.comp_apply,
      originalWholeSeamParameter4_timePoint] at h
    exact h.trans
      (congrArg (surfaceMap d) (originalWholeSeamSurface_timePoint side c t).symm)
  intro v
  have hparam : mfderiv 𝓘(ℝ, E4) wholeSeamTubeModel Q x (originalNormalPlane v) =
      wholeSeamNormalInclusion z v :=
    originalWholeSeamParameter_normal_derivative c t ht v
  have hchain : mfderiv 𝓘(ℝ, E4) (𝓡 4) (T ∘ Q) x (originalNormalPlane v) =
      mfderiv wholeSeamTubeModel (𝓡 4) T z (wholeSeamNormalInclusion z v) := by
    have h := mfderiv_comp_apply_of_eq x hT hQ hQz (originalNormalPlane v)
    rw [hparam] at h
    exact h
  have hvelocity := wholeSeamNormalVelocity_original_derivative G side z hz v
  change wholeSeamNormalVelocity G side (T z) v =
    mfderiv wholeSeamTubeModel (𝓡 4) T z (wholeSeamNormalInclusion z v) at hvelocity
  rw [hpoint] at hvelocity
  exact hchain.trans hvelocity.symm

/-- The first two derivative columns are the derivative of the actual
surface map applied to the same two original surface columns. -/
theorem originalWholeSeamAmbient_surface_derivative (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : E2,
      mfderiv 𝓘(ℝ, E4) (𝓡 4) (originalWholeSeamAmbient d side c)
        (originalTimePoint4 t) (sourcePlane v) =
      mfderiv (𝓡 2) (𝓡 4) (surfaceMap d)
        (originalWholeSeamSurface d side c (originalTimePoint2 t))
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) (originalWholeSeamSurface d side c)
          (originalTimePoint2 t) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let H := originalWholeSeamAmbient d side c
  let S := originalWholeSeamSurface d side c
  let x := originalTimePoint2 t
  have hH := (originalWholeSeamAmbient_contMDiffAt G side c (originalTimePoint4 t)
    (by simpa using ht)).mdifferentiableAt (by simp)
  have hS := (originalWholeSeamSurface_contMDiffAt G side c x
    (by simpa [x] using ht)).mdifferentiableAt (by simp)
  have he : H ∘ sourcePlane = surfaceMap d ∘ S :=
    funext (originalWholeSeamAmbient_sourcePlane side c)
  intro v
  have hp : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) sourcePlane x v = sourcePlane v := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ sourcePlane x v = sourcePlane v
    rw [sourcePlane.fderiv]
  have hc := mfderiv_comp_apply x hH
    ((sourcePlane.contDiff : ContDiff ℝ ∞ sourcePlane).contMDiff.mdifferentiableAt (by simp)) v
  have hs := mfderiv_comp_apply x (G.surfaceEmbedding.isImmersion.contMDiff.mdifferentiableAt (by simp)) hS v
  rw [he] at hc
  rw [hp] at hc
  exact hc.symm.trans hs

/-- Actual normal-induced two-form on the original surface tangent space. -/
def originalWholeSeamNormalForm (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.surfaceCharts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  let A := G.ambientOrientation.topForm (surfaceMap d p)
  let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
  let N := wholeSeamNormalVelocity G side (surfaceMap d p)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let F : (TangentSpace (𝓡 2) p) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    ((A.toAlternatingMap.curryLeft (N (b 0))).curryLeft (N (b 1))).compLinearMap D.toLinearMap
  refine { F with cont := ?_ }
  change Continuous (fun v : Fin 2 → TangentSpace (𝓡 2) p =>
    A (Matrix.vecCons (N (b 0)) (Matrix.vecCons (N (b 1)) (fun i => D (v i)))))
  apply A.cont.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact D.continuous.comp (continuous_apply 0)
  · exact D.continuous.comp (continuous_apply 1)

theorem originalWholeSeamNormalForm_apply (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      originalWholeSeamNormalForm G side p v =
        G.ambientOrientation.topForm (surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
            wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro v
  let N := wholeSeamNormalVelocity G side (surfaceMap d p)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
  change G.ambientOrientation.topForm (surfaceMap d p)
    (Matrix.vecCons (N (b 0)) (Matrix.vecCons (N (b 1)) (fun i => D (v i)))) = _
  have he : Matrix.vecCons (N (b 0)) (Matrix.vecCons (N (b 1))
      (fun i : Fin 2 => D (v i))) = ![N (b 0), N (b 1), D (v 0), D (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact alternating_four_block_swap _ _ _ _ _

/-- A basis obtained from the SAME actual full surface derivative. -/
def originalWholeSeamSurfaceBasis (G : Geometry d) (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Module.Basis (Fin 2) ℝ
      (TangentSpace (𝓡 2) (originalWholeSeamSurface d side c (originalTimePoint2 t))) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let D : E2 →L[ℝ] TangentSpace (𝓡 2)
      (originalWholeSeamSurface d side c (originalTimePoint2 t)) :=
    mfderiv 𝓘(ℝ, E2) (𝓡 2) (originalWholeSeamSurface d side c) (originalTimePoint2 t)
  have hi : Injective D := originalWholeSeamSurface_derivative_injective G side c t ht
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ E2 = Module.finrank ℝ
        (TangentSpace (𝓡 2) (originalWholeSeamSurface d side c (originalTimePoint2 t))) from rfl)
      (f := D.toLinearMap)).mp hi
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (LinearEquiv.ofBijective D.toLinearMap ⟨hi, hs⟩)

@[simp] theorem originalWholeSeamSurfaceBasis_apply (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ i : Fin 2, originalWholeSeamSurfaceBasis G side c t ht i =
      mfderiv 𝓘(ℝ, E2) (𝓡 2) (originalWholeSeamSurface d side c) (originalTimePoint2 t)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro i
  rfl

/-- Evaluation on the actual basis gives the actual full ambient density. -/
theorem originalWholeSeamNormalForm_basis (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    originalWholeSeamNormalForm G side
      (originalWholeSeamSurface d side c (originalTimePoint2 t))
      (originalWholeSeamSurfaceBasis G side c t ht) =
      originalWholeSeamAmbientDensity G side c t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := originalWholeSeamSurface d side c (originalTimePoint2 t)
  let D4 := mfderiv 𝓘(ℝ, E4) (𝓡 4) (originalWholeSeamAmbient d side c) (originalTimePoint4 t)
  have hp : originalWholeSeamAmbient d side c (originalTimePoint4 t) = surfaceMap d p :=
    originalWholeSeamAmbient_sourcePlane side c (originalTimePoint2 t)
  have hS0 := originalWholeSeamAmbient_surface_derivative G side c t ht
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hS1 := originalWholeSeamAmbient_surface_derivative G side c t ht
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hN0 := originalWholeSeamAmbient_normal_derivative G side c t ht
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hN1 := originalWholeSeamAmbient_normal_derivative G side c t ht
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  rw [originalSourcePlane_basis_zero] at hS0
  rw [originalSourcePlane_basis_one] at hS1
  rw [originalNormalPlane_basis_zero] at hN0
  rw [originalNormalPlane_basis_one] at hN1
  rw [originalWholeSeamNormalForm_apply]
  simp only [originalWholeSeamSurfaceBasis_apply]
  rw [← hS0, ← hS1, ← hN0, ← hN1]
  unfold originalWholeSeamAmbientDensity orientationPullbackDensity
  rw [hp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- This final positivity statement has only G and the original parameter
as inputs.  The ratio and nonvanishing facts are actually proved above. -/
theorem originalWholeSeamNormalForm_positive (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 2)
        (originalWholeSeamSurface d side c (originalTimePoint2 t)),
      0 < G.surfaceOrientation.topForm
        (originalWholeSeamSurface d side c (originalTimePoint2 t)) v →
      0 < originalWholeSeamNormalForm G side
        (originalWholeSeamSurface d side c (originalTimePoint2 t)) v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := originalWholeSeamSurface d side c (originalTimePoint2 t)
  let A := originalWholeSeamNormalForm G side p
  let B := G.surfaceOrientation.topForm p
  let b := originalWholeSeamSurfaceBasis G side c t ht
  have hA : A b = originalWholeSeamAmbientDensity G side c t :=
    originalWholeSeamNormalForm_basis G side c t ht
  have hB : B b = originalWholeSeamSurfaceDensity G side c t := rfl
  have hn : B b ≠ 0 := by rw [hB]; exact originalWholeSeamSurfaceDensity_ne_zero G side c t ht
  have hp : 0 < A b / B b := by
    rw [hA, hB]
    exact div_pos_iff.mpr (mul_pos_iff.mp (originalWholeSeamDensity_product_pos G side c t ht))
  exact twoForm_positive_of_ratio A B b hn hp

/-- Surface-first positivity of the unchanged literal native normal pair
at EVERY original seam time. -/
theorem originalWholeSeamNativeNormal_positive (G : Geometry d) (side : Bool)
    (c : Circle) (t : SeamTime d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let p := originalSurfaceSeam (d := d) side (c, t)
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  have h := originalWholeSeamNormalForm_positive G side c (t : ℝ) t.property
  rw [originalWholeSeamSurface_timePoint, originalRealSeamTime_eq] at h
  intro v hv
  rw [← originalWholeSeamNormalForm_apply]
  exact h v hv

/-- The same literal original end point and both normal vectors, including
time zero and without any end or radius shrink. -/
theorem originalEndNativeNormal_positive (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let p := originalEndSurfacePoint d side c t
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let P : Surface d → Prop := fun p =>
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          wholeSeamNormalVelocity G side (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℝ 1)]
  have h : P (originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t)) :=
    originalWholeSeamNativeNormal_positive G side c (seamTimeOfEndTime d t)
  change P (originalEndSurfacePoint d side c t)
  exact (congrArg P (originalSurfaceSeam_nonnegative_time G side c t)).mp h

end KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientation

end -- close the original open noncomputable section
end -- close assembly isolation section
/- END REPAIRED POSTIMPORT BODY KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientation -/
