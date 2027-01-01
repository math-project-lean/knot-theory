import KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamNormalOrientationBundle
import KnotHolonomy.ContractRevision20261026.NativeActualSourceTopologyBundle
import KnotHolonomy.ProofPlan.W03_06.Contract

/- Exact end signs, exceptional homology class, and the ORIGINAL compact-source Euler term. Global normal Euler, ambient Euler/signature, cap/Q and Raw remain open. -/

/- Exact SOURCE-passed23 non-import body. -/

/- Exact original end signs and exceptional homotopy/class suppliers. No global Euler/cap/Q/Raw completion is asserted. -/

/- Frozen original non-import body 1. -/
section

/-!
The exact signs of the ORIGINAL angle/time parametrizations of both ends.
The original G, side, positive angle, surface, seam interval and end times are
unchanged.  The genuine negative-core Jacobian and whole-seam nonvanishing
results supply the signs.  The coordinate exchange below only compares two
orders of the SAME derivative columns; it is not a replacement normal frame.

This candidate does not supply the global normal Euler/cap/intersection
comparison.  The preferred boundary trace remains the derivative of the
actual generated phase, with its original integral-chain witness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation
open KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor
open KnotHolonomy.ContractRevision20261026.NativeOriginalWholeSeamOrientationDensity

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalNegativeSurfaceJacobian_sign,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalNegativeCoreSurfaceDensity_sign,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalWholeSeamSurfaceDensity_sign,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalAngleTimeSwap,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalAngleTimeSwap_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalAngleTimeSwap_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalAngleTimeSwap_basis_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalAngleTimeSwap_basis_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalDensity_swap_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalEndSurface_angle_time_germ,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalEndOrientationDensity_eq_negative_whole,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.originalEndOrientationDensity_sign,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.original_endOrientationSign_exact,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.original_normalBoundaryTrace_signed,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.original_preferredRotationRate_inner_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns.original_normalFramingCorrectionTrace_exact_outer
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Actual radial-source Jacobian signs in the ORIGINAL time/angle order. -/
theorem originalNegativeSurfaceJacobian_sign (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    if side then 0 < originalNegativeSurfaceJacobian d side c t
    else originalNegativeSurfaceJacobian d side c t < 0 := by
  cases side with
  | false =>
      change LinearMap.det (fderiv ℝ
        (radialSource (punctureGeometry d).center c ((punctureGeometry d).radius - t) (-1))
        0).toLinearMap < 0
      apply radialSource_jacobian_neg
      linarith [(punctureGeometry d).radius_pos, ht.2]
  | true =>
      change 0 < LinearMap.det (fderiv ℝ (radialSource 0 c (1 + t) 1) 0).toLinearMap
      apply radialSource_jacobian_pos
      have hw : globalCollarWidth d < 1 :=
        (globalCollarWidth_properties d).2.1.trans (uniformCollarWidth_properties d).2.1
      linarith [ht.1]

/-- The actual G core orientation has the sign of that actual radial Jacobian. -/
theorem originalNegativeCoreSurfaceDensity_sign (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    if side then 0 < originalNegativeCoreSurfaceDensity G side c t
    else originalNegativeCoreSurfaceDensity G side c t < 0 := by
  have h := originalNegativeCoreSurfaceDensity_sameSign G side c t ht
  have hJ := originalNegativeSurfaceJacobian_sign side c t ht
  cases side with
  | false =>
      change originalNegativeSurfaceJacobian d false c t < 0 at hJ
      change originalNegativeCoreSurfaceDensity G false c t < 0
      rcases mul_pos_iff.mp h with h | h
      · exact False.elim ((not_lt_of_ge h.2.le) hJ)
      · exact h.1
  | true =>
      change 0 < originalNegativeSurfaceJacobian d true c t at hJ
      change 0 < originalNegativeCoreSurfaceDensity G true c t
      rcases mul_pos_iff.mp h with h | h
      · exact h.1
      · exact False.elim ((not_lt_of_ge hJ.le) h.2)

/-- Both signs are propagated on the ENTIRE original smooth seam interval.
Time zero is included in this result; no clamped end map is differentiated there. -/
theorem originalWholeSeamSurfaceDensity_sign (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) (ht : -globalCollarWidth d < t) :
    if side then 0 < originalWholeSeamSurfaceDensity G side c t
    else originalWholeSeamSurfaceDensity G side c t < 0 := by
  have ha := originalCoreAnchorTime_mem d
  have hcore := originalNegativeCoreSurfaceDensity_sign G side c (originalCoreAnchorTime d) ha
  have hanchor :
      (if side then 0 < originalWholeSeamSurfaceDensity G side c (originalCoreAnchorTime d)
       else originalWholeSeamSurfaceDensity G side c (originalCoreAnchorTime d) < 0) := by
    rw [originalWholeSeamSurfaceDensity_negative_eq G side c _ ha]
    exact hcore
  cases side with
  | false =>
      change originalWholeSeamSurfaceDensity G false c t < 0
      change originalWholeSeamSurfaceDensity G false c (originalCoreAnchorTime d) < 0 at hanchor
      have hp := positive_of_continuousOn_nonzero_anchor
        (originalWholeSeamSurfaceDensity_continuousOn G false c).neg
        (fun s hs => neg_ne_zero.mpr (originalWholeSeamSurfaceDensity_ne_zero G false c s hs))
        (originalCoreAnchorTime d) ha.1 (neg_pos.mpr hanchor) t ht
      exact neg_pos.mp hp
  | true =>
      change 0 < originalWholeSeamSurfaceDensity G true c t
      change 0 < originalWholeSeamSurfaceDensity G true c (originalCoreAnchorTime d) at hanchor
      exact positive_of_continuousOn_nonzero_anchor
        (originalWholeSeamSurfaceDensity_continuousOn G true c)
        (fun s hs => originalWholeSeamSurfaceDensity_ne_zero G true c s hs)
        (originalCoreAnchorTime d) ha.1 hanchor t ht

/-- Literal exchange of the two SOURCE derivative columns, with no target or
normal-frame change. -/
def originalAngleTimeSwap : E2 →L[ℝ] E2 :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

@[simp] theorem originalAngleTimeSwap_zero (v : E2) : originalAngleTimeSwap v 0 = v 1 := by
  simp [originalAngleTimeSwap, EuclideanSpace.basisFun_apply]

@[simp] theorem originalAngleTimeSwap_one (v : E2) : originalAngleTimeSwap v 1 = v 0 := by
  simp [originalAngleTimeSwap, EuclideanSpace.basisFun_apply]

theorem originalAngleTimeSwap_basis_zero :
    originalAngleTimeSwap (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem originalAngleTimeSwap_basis_one :
    originalAngleTimeSwap (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

section SameTopForm
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 2) M]
  [IsManifold (𝓡 2) ∞ M]

/-- The full chain rule exchanges the actual two tangent columns once. -/
theorem originalDensity_swap_zero (O : SmoothOrientation (n := 2) M)
    (f : E2 → M) (hf : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) f 0) :
    orientationPullbackDensity O (f ∘ originalAngleTimeSwap) 0 =
      -orientationPullbackDensity O f 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hf' : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) f (originalAngleTimeSwap 0) := by
    simpa only [map_zero] using hf
  have hswap : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) originalAngleTimeSwap 0 :=
    (originalAngleTimeSwap.contDiff : ContDiff ℝ ∞ originalAngleTimeSwap).contMDiff.mdifferentiableAt (by simp)
  have hcol (i : Fin 2) :
      mfderiv 𝓘(ℝ, E2) (𝓡 2) (f ∘ originalAngleTimeSwap) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e i)) =
      mfderiv 𝓘(ℝ, E2) (𝓡 2) f (originalAngleTimeSwap 0)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (originalAngleTimeSwap 0)).symm
          (originalAngleTimeSwap (e i))) := by
    rw [mfderiv_comp (0 : E2) hf' hswap,
      mfderiv_eq_fderiv, originalAngleTimeSwap.fderiv]
    change mfderiv 𝓘(ℝ, E2) (𝓡 2) f (originalAngleTimeSwap 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (originalAngleTimeSwap 0)).symm
        (originalAngleTimeSwap
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e i))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let v := fun i : Fin 2 => mfderiv 𝓘(ℝ, E2) (𝓡 2) f (originalAngleTimeSwap 0)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (originalAngleTimeSwap 0)).symm (e i))
  have hcols :
      (fun i : Fin 2 => mfderiv 𝓘(ℝ, E2) (𝓡 2) (f ∘ originalAngleTimeSwap) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e i))) = ![v 1, v 0] := by
    funext i
    fin_cases i
    · change mfderiv 𝓘(ℝ, E2) (𝓡 2) (f ∘ originalAngleTimeSwap) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e 0)) = v 1
      simpa only [e, originalAngleTimeSwap_basis_zero, v] using hcol 0
    · change mfderiv 𝓘(ℝ, E2) (𝓡 2) (f ∘ originalAngleTimeSwap) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e 1)) = v 0
      simpa only [e, originalAngleTimeSwap_basis_one, v] using hcol 1
  change O.topForm (f (originalAngleTimeSwap 0))
    (fun i => mfderiv 𝓘(ℝ, E2) (𝓡 2) (f ∘ originalAngleTimeSwap) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (e i))) = _
  rw [hcols, alternating_two_angle_time_swap]
  exact congrArg
    (fun y : E2 => -O.topForm (f y)
      (fun i => mfderiv 𝓘(ℝ, E2) (𝓡 2) f y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (e i))))
    (map_zero originalAngleTimeSwap)

end SameTopForm

/-- On a genuine neighbourhood of a positive-time point, both sides are the
same original end map, with only the order of the source columns exchanged. -/
theorem originalEndSurface_angle_time_germ (side : Bool) (z : E2) (hz : 0 < z 1) :
    (fun u : E2 => originalWholeSeamSurface d side (Circle.exp (z 0))
      (originalTimePoint2 (z 1) + u)) =ᶠ[𝓝 0]
    (fun u : E2 => surfaceEndPoint (d := d) side (z + originalAngleTimeSwap u)) := by
  have hw := (globalCollarWidth_properties d).1
  have hc : Continuous (fun u : E2 => z 1 + u 0) :=
    continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have hn : ∀ᶠ u : E2 in 𝓝 0, 0 < z 1 + u 0 := by
    apply hc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds _)
    simpa only [Set.mem_Ioi, PiLp.zero_apply, add_zero] using hz
  filter_upwards [hn] with u hu
  have hp : 0 < (z + originalAngleTimeSwap u) 1 := by
    simpa only [PiLp.add_apply, originalAngleTimeSwap_one] using hu
  have ht : originalRealSeamTime d (z 1 + u 0) =
      extendedSeamTime (d := d) (z + originalAngleTimeSwap u) := by
    apply Subtype.ext
    rw [originalRealSeamTime_value _ (by linarith)]
    change z 1 + u 0 = max ((z + originalAngleTimeSwap u) 1) (-globalCollarWidth d / 2)
    rw [PiLp.add_apply, originalAngleTimeSwap_one, max_eq_left (by linarith)]
  have he : originalWholeSeamSurface d side (Circle.exp (z 0))
      (originalTimePoint2 (z 1) + u) =
      extendedSurfaceEndPoint (d := d) side (z + originalAngleTimeSwap u) := by
    change originalSurfaceSeam (d := d) side
      (Circle.exp (z 0) * Circle.exp ((originalTimePoint2 (z 1) + u) 1),
        originalRealSeamTime d ((originalTimePoint2 (z 1) + u) 0)) =
      originalSurfaceSeam (d := d) side
        (Circle.exp ((z + originalAngleTimeSwap u) 0),
          extendedSeamTime (d := d) (z + originalAngleTimeSwap u))
    apply congrArg (originalSurfaceSeam (d := d) side)
    apply Prod.ext
    · simp only [PiLp.add_apply, originalTimePoint2_one, zero_add,
        originalAngleTimeSwap_zero, Circle.exp_add]
    · simpa only [PiLp.add_apply, originalTimePoint2_zero] using ht
  exact he.trans (extendedSurfaceEndPoint_eq_original side _ hp)

/-- The actual density used by the original contract equals the negative of
the fixed time/angle density.  Actual tangent casts are only at equal points. -/
theorem originalEndOrientationDensity_eq_negative_whole (G : Geometry d)
    (side : Bool) (z : E2) (hz : 0 < z 1) :
    KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.actualEndOrientationDensity
      G side z =
      -originalWholeSeamSurfaceDensity G side (Circle.exp (z 0)) (z 1) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let f : E2 → Surface d := fun u => surfaceEndPoint (d := d) side (z + u)
  have hS :=
    (KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.original_surfaceEndPoint_regular
      G side z hz).1.mdifferentiableAt (by simp)
  have hS' : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2)
      (surfaceEndPoint (d := d) side) (z + 0) := by simpa only [add_zero] using hS
  have hf : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) f 0 :=
    hS'.comp 0
      ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun u : E2 => z + u)).contMDiff.mdifferentiableAt (by simp))
  have ht : -globalCollarWidth d < z 1 := by
    linarith [(globalCollarWidth_properties d).1]
  have hW := (originalWholeSeamSurface_contMDiffAt G side (Circle.exp (z 0))
    (originalTimePoint2 (z 1)) (by simpa only [originalTimePoint2_zero] using ht)).mdifferentiableAt (by simp)
  have hleft := originalDensity_translate G.surfaceOrientation
    (originalWholeSeamSurface d side (Circle.exp (z 0))) (originalTimePoint2 (z 1)) hW
  have hright := originalDensity_translate G.surfaceOrientation
    (surfaceEndPoint (d := d) side) z hS
  have hg := originalDensity_eq_of_germ G.surfaceOrientation _ _ (0 : E2)
    (originalEndSurface_angle_time_germ side z hz)
  have hswap := originalDensity_swap_zero G.surfaceOrientation f hf
  have hneg : originalWholeSeamSurfaceDensity G side (Circle.exp (z 0)) (z 1) =
      -KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.actualEndOrientationDensity
        G side z := by
    exact hleft.symm.trans (hg.trans (hswap.trans (congrArg Neg.neg hright)))
  linarith

theorem originalEndOrientationDensity_sign (G : Geometry d) (side : Bool)
    (z : E2) (hz : 0 < z 1) :
    if side then
      KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.actualEndOrientationDensity
        G side z < 0
    else 0 <
      KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.actualEndOrientationDensity
        G side z := by
  have ht : -globalCollarWidth d < z 1 := by
    linarith [(globalCollarWidth_properties d).1]
  have h := originalWholeSeamSurfaceDensity_sign G side (Circle.exp (z 0)) (z 1) ht
  rw [originalEndOrientationDensity_eq_negative_whole G side z hz]
  cases side with
  | false => exact neg_pos.mpr h
  | true => exact neg_neg_of_pos h

/-- Original outer=-1 and inner=+1 in the original angle/time order, at EVERY
positive original time and every real longitude.  No framing is changed. -/
theorem original_endOrientationSign_exact (G : Geometry d) (side : Bool)
    (z : E2) (hz : 0 < z 1) :
    endOrientationSign G side z = if side then -1 else 1 := by
  rw [KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity.original_endOrientationSign_eq_density_if]
  have h := originalEndOrientationDensity_sign G side z hz
  cases side with
  | false => exact if_pos h
  | true => exact if_neg (not_lt_of_ge h.le)

/-- Exact outward-boundary sign in the SAME original trace.  No integrability,
integer winding, Euler value, tail restriction or new rate is assumed. -/
theorem original_normalBoundaryTrace_signed (S : ASDSetup.Raw.{u} d nu omega)
    (rate : Bool → Model 2 → ℝ) (r : ℝ) (hr : 0 < r) :
    normalBoundaryTraceInFrame S rate r =
      (∫ theta in Icc (0 : ℝ) (2 * Real.pi), rate true
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + r • EuclideanSpace.basisFun (Fin 2) ℝ 1)) -
      (∫ theta in Icc (0 : ℝ) (2 * Real.pi), rate false
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + r • EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  let Z : ℝ → Model 2 := fun theta =>
    theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + r • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have htime (theta : ℝ) : (Z theta) 1 = r := by simp [Z, EuclideanSpace.basisFun_apply]
  have hs (side : Bool) (theta : ℝ) :
      endOrientationSign S.completion side (Z theta) = if side then -1 else 1 :=
    original_endOrientationSign_exact S.completion side (Z theta) (by rw [htime]; exact hr)
  unfold normalBoundaryTraceInFrame
  rw [Fintype.sum_bool]
  change (∫ theta in Icc (0 : ℝ) (2 * Real.pi),
      -(endOrientationSign S.completion true (Z theta)) * rate true (Z theta)) +
    (∫ theta in Icc (0 : ℝ) (2 * Real.pi),
      -(endOrientationSign S.completion false (Z theta)) * rate false (Z theta)) = _
  have hsTrue (theta : ℝ) :
      endOrientationSign S.completion true (Z theta) = (-1 : ℝ) :=
    (hs true theta).trans (if_pos rfl)
  have hsFalse (theta : ℝ) :
      endOrientationSign S.completion false (Z theta) = (1 : ℝ) :=
    (hs false theta).trans (if_neg Bool.false_ne_true)
  simpa only [hsTrue, hsFalse, neg_neg, one_mul, neg_one_mul,
    integral_neg, sub_eq_add_neg, Z]

theorem original_preferredRotationRate_inner_zero (frame : PreferredFraming.Output K)
    (z : Model 2) : preferredNormalRotationRate frame false z = 0 := by
  change inner ℝ (normalQuarterTurn (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (fderiv ℝ (fun _ : Model 2 => EuclideanSpace.basisFun (Fin 2) ℝ 0) z
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = 0
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, inner_zero_right]

/-- The correction is the integral of the SAME generated outgoing phase.
Its topological evaluation and the global Euler comparison remain separate. -/
theorem original_normalFramingCorrectionTrace_exact_outer
    (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K)
    (r : ℝ) (hr : 0 < r) :
    normalFramingCorrectionTrace S frame r =
      ∫ theta in Icc (0 : ℝ) (2 * Real.pi), preferredNormalRotationRate frame true
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + r • EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  rw [normalFramingCorrectionTrace, original_normalBoundaryTrace_signed S _ r hr]
  simp only [original_preferredRotationRate_inner_zero, integral_zero, sub_zero]

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalEndOrientationSigns

end
end

/- Frozen original non-import body 2. -/
section

/-!
The ORIGINAL small global exceptional perturbation represents the ORIGINAL
integral exceptional class.  The explicit homotopy scales its actual fiber
displacement by t in [0,1], remains in the same actual local gluing piece,
and uses the same sphere parameter and original positive integral generator.

The already proved unique negative transverse geometric intersection is
retained.  No homological self-intersection, cap pairing, Poincare duality,
Euler comparison or desired intersection matrix is an assumption or conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open DifferentialGeometry.Topology

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalScaledExceptionalDisplacement_bound,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalExceptionalPerturbation_jointContinuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalGlobalExceptionalPerturbation_pathContinuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalGlobalExceptionalPerturbationHomotopy,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalGlobalExceptionalPerturbation_homologyMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.originalGlobalExceptionalPerturbation_class,
    `KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology.exists_original_exceptional_same_class_negative_perturbation
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology

variable {K : Representative}

/-- Every interpolation stays inside the ORIGINAL permitted displacement. -/
theorem originalScaledExceptionalDisplacement_bound (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (ε : ℝ)
    (hε : |ε| < (disjointDoublePointSites d y).radius) (t : unitInterval) :
    |(t : ℝ) * ε| < (disjointDoublePointSites d y).radius := by
  calc
    |(t : ℝ) * ε| = (t : ℝ) * |ε| := by rw [abs_mul, abs_of_nonneg t.property.1]
    _ ≤ 1 * |ε| := mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg ε)
    _ = |ε| := one_mul _
    _ < _ := hε

/-- Joint continuity is proved in the original fixed-vector subtype topology. -/
theorem originalExceptionalPerturbation_jointContinuous :
    Continuous (fun p : ℝ × BlowupSphere => exceptionalPerturbation p.1 p.2) :=
  ((continuous_fst.smul (exceptionalProjectorSection_continuous.comp continuous_snd)).prodMk
    continuous_snd).subtype_mk _

/-- The actual interpolation enters the same original open local gluing piece
before its original continuous inclusion into the global blow-up. -/
theorem originalGlobalExceptionalPerturbation_pathContinuous (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (ε : ℝ)
    (hε : |ε| < (disjointDoublePointSites d y).radius) :
    Continuous (fun p : unitInterval × BlowupSphere =>
      globalExceptionalPerturbation d y ((p.1 : ℝ) * ε)
        (originalScaledExceptionalDisplacement_bound d y ε hε p.1) p.2) := by
  have hc : Continuous (fun p : unitInterval × BlowupSphere => ((p.1 : ℝ) * ε, p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).mul_const ε).prodMk continuous_snd
  have hl : Continuous (fun p : unitInterval × BlowupSphere =>
      globalExceptionalPerturbationLocal d y ((p.1 : ℝ) * ε)
        (originalScaledExceptionalDisplacement_bound d y ε hε p.1) p.2) :=
    (originalExceptionalPerturbation_jointContinuous.comp hc).subtype_mk _
  exact (globalLocalSiteInclusion_isOpenEmbedding d y).continuous.comp hl

/-- A literal homotopy from the original exceptional map to its original
small perturbation.  Neither the sphere generator nor the target is changed. -/
def originalGlobalExceptionalPerturbationHomotopy (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (ε : ℝ)
    (hε : |ε| < (disjointDoublePointSites d y).radius) :
    ContinuousMap.Homotopy
      (⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ : C(BlowupSphere, GlobalBlowup d))
      (⟨globalExceptionalPerturbation d y ε hε,
        (globalExceptionalPerturbation_smooth d y ε hε).continuous⟩ : C(BlowupSphere, GlobalBlowup d)) where
  toFun p := globalExceptionalPerturbation d y ((p.1 : ℝ) * ε)
    (originalScaledExceptionalDisplacement_bound d y ε hε p.1) p.2
  continuous_toFun := originalGlobalExceptionalPerturbation_pathContinuous d y ε hε
  map_zero_left s := by
    apply congrArg (globalLocalSiteInclusion d y)
    apply Subtype.ext
    apply Subtype.ext
    change (((0 : ℝ) * ε) • exceptionalProjectorSection s, s) = (0, s)
    simp only [zero_mul, zero_smul]
  map_one_left s := by
    apply congrArg (globalLocalSiteInclusion d y)
    apply Subtype.ext
    change exceptionalPerturbation ((1 : ℝ) * ε) s = exceptionalPerturbation ε s
    rw [one_mul]

/-- Actual integral homology maps agree, by the existing proved singular-chain
homotopy theorem applied to the displayed original-space homotopy. -/
theorem originalGlobalExceptionalPerturbation_homologyMap (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (ε : ℝ)
    (hε : |ε| < (disjointDoublePointSites d y).radius) (n : ℕ) :
    integralSingularHomologyMap n
      ⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ =
    integralSingularHomologyMap n
      ⟨globalExceptionalPerturbation d y ε hε,
        (globalExceptionalPerturbation_smooth d y ε hε).continuous⟩ :=
  integralSingularHomologyMap_homotopic n
    ⟨originalGlobalExceptionalPerturbationHomotopy d y ε hε⟩

/-- The SAME positively oriented integral sphere generator gives exactly the
original exceptional class, not a renamed or independently chosen class. -/
theorem originalGlobalExceptionalPerturbation_class (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (ε : ℝ)
    (hε : |ε| < (disjointDoublePointSites d y).radius) :
    integralSingularHomologyMap 2
      ⟨globalExceptionalPerturbation d y ε hε,
        (globalExceptionalPerturbation_smooth d y ε hε).continuous⟩
      KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ =
      ExceptionalPairing.exceptionalClass d y := by
  exact congrArg
    (fun L => L KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ)
    (originalGlobalExceptionalPerturbation_homologyMap d y ε hε 2).symm

/-- The previously constructed actual negative intersection now carries the
proved equality to the original integral exceptional class.  The passage from
this local geometric intersection to cap/cocycle evaluation is still separate. -/
theorem exists_original_exceptional_same_class_negative_perturbation
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ ε : ℝ, ∃ hε : |ε| < (disjointDoublePointSites d y).radius,
      0 < ε ∧
      IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) ∧
      integralSingularHomologyMap 2
        ⟨globalExceptionalPerturbation d y ε hε,
          (globalExceptionalPerturbation_smooth d y ε hε).continuous⟩
        KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ =
        ExceptionalPairing.exceptionalClass d y ∧
      range (globalExceptionalPerturbation d y ε hε) ∩ range (globalExceptionalMap d y) =
        {globalExceptionalMap d y (southSphere 0)} ∧
      Bijective (globalExceptionalTangentSum d y ε hε) ∧
      (∃ a : GlobalBlowupPieces d, globalPieceChart d a = globalExceptionalSouthChart d y ∧
        ∀ v : E4, globalOrientationCoefficient d a v = 1) ∧
      globalExceptionalIntersectionFrame d y ε hε < 0 ∧
      ∀ z : ActualDoublePoint d, y ≠ z →
        Disjoint (range (globalExceptionalPerturbation d y ε hε)) (range (globalExceptionalMap d z)) := by
  obtain ⟨ε, hε, hp, _, hEmb, hMeet, hTrans, hNeg⟩ :=
    exists_global_negative_exceptional_perturbation d y
  exact ⟨ε, hε, hp, hEmb, originalGlobalExceptionalPerturbation_class d y ε hε,
    hMeet, hTrans, globalExceptionalSouthChart_positive_orientation d y, hNeg,
    fun z hyz => globalExceptionalPerturbation_disjoint_other d y z hyz ε hε⟩

end KnotHolonomy.ContractRevision20261026.NativeActualExceptionalPerturbationHomology

end
end

/- Exact unexecuted original-source Euler9 non-import body. -/
section

/-!
The original source Euler term in the original03.06 endpoint contract.

The actual annulus homeomorphism for this same PuncturedSource d is already
proved by the genuine SourceTopology55 owner.  The original interval is
contracted by its proved convex contraction; the original integral singular
homology functor transports that actual homotopy equivalence.  The existing
integer circle H1 and sphere-vanishing computations give ranks1,1,0.

No cylinder, Euler number, intersection form, fundamental cycle, normal Euler
comparison, or Raw construction is assumed or manufactured by these results.
In particular this is the compact SOURCE term, not ambient Euler/signature.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set ContinuousMap Module
open scoped Topology BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open DifferentialGeometry.Topology

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceHomotopyCircle,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceHomologyCircle,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceH0Coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceH1Coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceHigherHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceH0_rank,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceH1_rank,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.originalSourceH2_rank,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler.original_contract_surfaceEuler_zero
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler

variable {K : Representative}

/-- Actual homotopy equivalence obtained from the already proved homeomorphism
of this SAME punctured source and the original closed radial interval. -/
def originalSourceHomotopyCircle (d : ImmersedDisk K) :
    PuncturedSource d ≃ₕ Circle := by
  letI : ContractibleSpace ClosedAnnulusTime :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (actualSourceAnnulusHomeomorph d).toHomotopyEquiv.trans
    (productContractibleHomotopyEquivZ Circle ClosedAnnulusTime)

/-- The actual singular chain homotopy theorem supplies the integral Hn
equivalence; no rank assignment or alternate homology carrier is used. -/
def originalSourceHomologyCircle (d : ImmersedDisk K) (n : ℕ) :
    integralSingularHomology n (PuncturedSource d) ≃ₗ[ℤ]
      integralSingularHomology n Circle :=
  integralSingularHomologyHomotopyEquiv n (originalSourceHomotopyCircle d)

/-- Actual integral augmentation in degree0 after the original equivalence. -/
def originalSourceH0Coordinates (d : ImmersedDisk K) :
    integralSingularHomology 0 (PuncturedSource d) ≃ₗ[ℤ] ℤ :=
  (originalSourceHomologyCircle d 0).trans
    (integralSingularHomologyZeroEquiv (X := Circle))

/-- Actual integer circle generator coordinates after the same equivalence. -/
def originalSourceH1Coordinates (d : ImmersedDisk K) :
    integralSingularHomology 1 (PuncturedSource d) ≃ₗ[ℤ] ℤ :=
  (originalSourceHomologyCircle d 1).trans circleH1CoordinatesZ

/-- The previously proved original singular sphere calculation annihilates
all original source homology above degree1. -/
theorem originalSourceHigherHomology_subsingleton (d : ImmersedDisk K)
    (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (integralSingularHomology n (PuncturedSource d)) := by
  letI : Subsingleton (integralSingularHomology n Circle) :=
    integralSphereHomology_subsingleton 1 n ℂ (by simp) (by omega) (by omega)
  exact ⟨fun a b => (originalSourceHomologyCircle d n).injective
    (Subsingleton.elim _ _)⟩

theorem originalSourceH0_rank (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 0 (PuncturedSource d)) = 1 := by
  simpa only [Module.finrank_self] using (originalSourceH0Coordinates d).finrank_eq

theorem originalSourceH1_rank (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 1 (PuncturedSource d)) = 1 := by
  simpa only [Module.finrank_self] using (originalSourceH1Coordinates d).finrank_eq

theorem originalSourceH2_rank (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 2 (PuncturedSource d)) = 0 := by
  letI := originalSourceHigherHomology_subsingleton d 2 (by omega)
  exact Module.finrank_zero_of_subsingleton

/-- The exact compact-source Euler term of the ORIGINAL endpoint contract,
computed from its original integral H0/H1/H2 as1-1+0.  No ambient/normal Euler
or cap-intersection conclusion is included in this statement. -/
theorem original_contract_surfaceEuler_zero (d : ImmersedDisk K) :
    EndpointIndexContracts.TopologyData.surfaceEuler (d := d) = 0 := by
  norm_num [EndpointIndexContracts.TopologyData.surfaceEuler, Finset.sum_range_succ,
    originalSourceH0_rank, originalSourceH1_rank, originalSourceH2_rank]

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler

end
end
