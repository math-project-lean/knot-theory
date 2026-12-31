import KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import Mathlib.Algebra.Ring.Periodic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 750000
set_option maxRecDepth 12000

open Set Function Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration
open ReferenceConnection FlatCorrespondence SingularAnalysis.FixedCone
open KnotHolonomy.ProofExecution20261113
open OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholePreferredTubeHasOneRegularPeriodicCover

local notation "DI" => 𝓘(ℝ, ℝ × ℂ)
local notation "LI" => 𝓘(ℝ, CollarLogCoordinates)

/-- The period increment in the last coordinate is signed. Both coordinates
of the complex disk are kept as independent real directions. -/
private def diskLift (k : ℤ) (a : ℝ) (p : ℝ × ℂ) : CollarLogCoordinates :=
  (2 * Real.pi * p.1, (a + p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im))

private def liftLinear (k : ℤ) : (ℝ × ℂ) →L[ℝ] CollarLogCoordinates :=
  let t := ContinuousLinearMap.fst ℝ ℝ ℂ
  let z := ContinuousLinearMap.snd ℝ ℝ ℂ
  ((2 * Real.pi) • t).prod
    ((Complex.reCLM.comp z).prod
      ((((k : ℝ) * (2 * Real.pi)) • t) + Complex.imCLM.comp z))

private theorem liftLinear_apply (k : ℤ) (p : ℝ × ℂ) :
    liftLinear k p =
      (2 * Real.pi * p.1, (p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im)) :=
  rfl

/-- Recover time from the first coordinate. Subtracting k times this
coordinate removes the entire angular drift from the last coordinate. -/
private def unliftLinear (k : ℤ) : CollarLogCoordinates →L[ℝ] (ℝ × ℂ) :=
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let vw := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let v := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp vw
  let w := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp vw
  ((2 * Real.pi)⁻¹ • u).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (v.prod (w - (k : ℝ) • u)))

private theorem unliftLinear_apply (k : ℤ) (w : CollarLogCoordinates) :
    unliftLinear k w =
      ((2 * Real.pi)⁻¹ * w.1,
        Complex.equivRealProdCLM.symm (w.2.1, w.2.2 - (k : ℝ) * w.1)) :=
  rfl

private theorem unliftLinear_leftInverse (k : ℤ) :
    Function.LeftInverse (unliftLinear k) (liftLinear k) := by
  intro p
  rw [liftLinear_apply, unliftLinear_apply]
  apply Prod.ext
  · change (2 * Real.pi)⁻¹ * (2 * Real.pi * p.1) = p.1
    exact inv_mul_cancel_left₀ (by positivity) _
  · change Complex.equivRealProdCLM.symm
      (p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im -
        (k : ℝ) * (2 * Real.pi * p.1)) = p.2
    have h : ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im -
        (k : ℝ) * (2 * Real.pi * p.1) = p.2.im := by ring
    rw [h]
    exact Complex.equivRealProdCLM.symm_apply_apply p.2

private theorem affine_lift (k : ℤ) (a : ℝ) :
    diskLift k a = fun p => ((0, (a, 0)) : CollarLogCoordinates) + liftLinear k p := by
  funext p
  rw [liftLinear_apply]
  simp only [diskLift, Prod.mk_add_mk, zero_add]

private theorem diskLift_smooth (k : ℤ) (a : ℝ) :
    ContMDiff DI LI ∞ (diskLift k a) := by
  rw [affine_lift]
  exact (contDiff_const.add (liftLinear k).contDiff).contMDiff

private theorem diskLift_derivative (k : ℤ) (a : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (diskLift k a) (liftLinear k) p := by
  rw [affine_lift]
  exact (liftLinear k).hasFDerivAt.const_add _

private theorem diskLift_regular (k : ℤ) (a : ℝ) (p : ℝ × ℂ) :
    Injective (mfderiv DI LI (diskLift k a) p) := by
  rw [mfderiv_eq_fderiv, (diskLift_derivative k a p).fderiv]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (diskLift k a p)).symm.injective.comp
    ((unliftLinear_leftInverse k).injective.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective)

/-- Both genuine tangent spaces have real dimension three. The global
cover only needs to be regular, not globally one-to-one. -/
private theorem open_cover_regular (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) :
    Injective (mfderiv LI sourceModel (collarOpenCover R hR) w) := by
  have hdim : Module.finrank ℝ (TangentSpace LI w) =
      Module.finrank ℝ (TangentSpace sourceModel (collarOpenCover R hR w)) := by
    change Module.finrank ℝ (ℝ × (ℝ × ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    norm_num [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv LI sourceModel (collarOpenCover R hR) w).toLinearMap) hdim).mpr
      (collarOpenCover_mfderiv_surjective R hR w)

private theorem tube_left_inverse (K : Representative) :
    tubeInverse K ∘ collarTubeMap K =
      fun y : collarSourceOpen (innerRadius K) => (y : Source) := by
  funext y
  exact tubeInverse_nativeTubeParam K (collarTubeInclusion K y)

/-- Restrict the inverse to points in its actual smooth locus before
differentiating the inverse equation. -/
private theorem tube_regular (K : Representative)
    (x : collarSourceOpen (innerRadius K)) :
    Injective (mfderiv sourceModel (𝓡 3) (collarTubeMap K) x) := by
  have hx : collarTubeMap K x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K x)
  have hInv := (tubeInverse_contMDiffAt K hx).mdifferentiableAt (by simp)
  have hTube := (collarTubeMap_contMDiff K x).mdifferentiableAt (by simp)
  have hi : Injective (mfderiv sourceModel sourceModel
      (tubeInverse K ∘ collarTubeMap K) x) := by
    rw [tube_left_inverse K]
    exact (TauCeti.SmoothEmbedding.ofOpens (I := sourceModel) (n := ∞)
      (collarSourceOpen (innerRadius K))).isImmersion.mfderiv_injective (by simp) x
  rw [mfderiv_comp x hInv hTube] at hi
  intro u v huv
  apply hi
  exact congrArg (mfderiv (𝓡 3) sourceModel (tubeInverse K) (collarTubeMap K x)) huv

private theorem complement_cover_regular (K : Representative) (w : CollarLogCoordinates) :
    Injective (mfderiv LI (𝓡 3) (collarComplementCover K) w) := by
  let P := collarOpenCover (innerRadius K) (innerRadius_pos K)
  have hP := (collarOpenCover_contMDiff (innerRadius K) (innerRadius_pos K) w).mdifferentiableAt
    (by simp)
  have hT := (collarTubeMap_contMDiff K (P w)).mdifferentiableAt (by simp)
  change Injective (mfderiv LI (𝓡 3) (collarTubeMap K ∘ P) w)
  rw [mfderiv_comp w hT hP]
  exact (tube_regular K (P w)).comp
    (open_cover_regular (innerRadius K) (innerRadius_pos K) w)

private theorem whole_disk_regular (K : Representative) (k : ℤ) (a : ℝ) (p : ℝ × ℂ) :
    Injective (mfderiv DI (𝓡 3) (collarComplementCover K ∘ diskLift k a) p) := by
  have hP := (collarComplementCover_contMDiff K (diskLift k a p)).mdifferentiableAt (by simp)
  have hL := (diskLift_smooth k a p).mdifferentiableAt (by simp)
  rw [mfderiv_comp p hP hL]
  exact (complement_cover_regular K (diskLift k a p)).comp (diskLift_regular k a p)

private theorem diskLift_period (k : ℤ) (a s : ℝ) (z : ℂ) :
    diskLift k a (s + 1, z) =
      diskLift k a (s, z) + (2 * Real.pi, (0, 0)) +
        k • ((0, (0, 2 * Real.pi)) : CollarLogCoordinates) := by
  ext <;> simp [diskLift, Prod.smul_mk, zsmul_eq_mul] <;> ring

private theorem disk_period (K : Representative) (k : ℤ) (a s : ℝ) (z : ℂ) :
    collarComplementCover K (diskLift k a (s + 1, z)) =
      collarComplementCover K (diskLift k a (s, z)) := by
  have hm : Function.Periodic (collarComplementCover K) (0, (0, 2 * Real.pi)) :=
    collarComplementCover_meridian_period K
  rw [diskLift_period, hm.zsmul k _, collarComplementCover_longitude_period]

/-- The largest allowed log parameter can be selected by inverting the
radial coordinate at a strictly positive radius in the true image. -/
private theorem select_radius (K : Representative) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, outwardClockRadius K (a + 1) < ε := by
  let r := min ε (innerRadius K) / 2
  have hmin : 0 < min ε (innerRadius K) := lt_min hε (innerRadius_pos K)
  have hr : 0 < r := half_pos hmin
  have hre : r < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hri : r < innerRadius K := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hlog := Real.log_lt_log hr hri
  refine ⟨collarRadialInverse (innerRadius K) (Real.log r) - 1, ?_⟩
  rw [sub_add_cancel, outwardClockRadius, collarRadialCoordinate_inverse hlog,
    Real.exp_log hr]
  exact hre

private theorem disk_radius (K : Representative) (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) ≤ outwardClockRadius K (a + 1) := by
  have hx : a + z.re ≤ a + 1 :=
    by linarith [Complex.re_le_norm z]
  have he : Real.exp (-(a + 1)) ≤ Real.exp (-(a + z.re)) :=
    Real.exp_le_exp.mpr (neg_le_neg hx)
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (sub_le_sub_left he _)⟩

private theorem disk_radius_is_native (K : Representative) (k : ℤ) (a s : ℝ) (z : ℂ) :
    ‖(tubeInverse K (collarComplementCover K (diskLift k a (s, z)))).2‖ =
      outwardClockRadius K (a + z.re) := by
  change ‖(tubeInverse K (nativeTubeParam K
    (collarInnerSource K (diskLift k a (s, z))))).2‖ = _
  rw [tubeInverse_nativeTubeParam]
  exact collarLogPolar_normal_norm
    (collarRadialReparam (innerRadius K) (diskLift k a (s, z)))

/-- One explicit log-polar chart and a single strict radial bound work
simultaneously at all times and all points of the closed unit disk. -/
theorem the_whole_preferred_tube_has_one_regular_periodic_cover :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ a : ℝ,
    let L : ℝ × ℂ → CollarLogCoordinates := fun p =>
      (2 * Real.pi * p.1, (a + p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im))
    let q := collarComplementCover K ∘ L
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, CollarLogCoordinates) ∞ L ∧
    (∃ (D : (ℝ × ℂ) →L[ℝ] CollarLogCoordinates)
        (J : CollarLogCoordinates →L[ℝ] (ℝ × ℂ)),
      (∀ p : ℝ × ℂ, HasFDerivAt L D p) ∧
      Function.LeftInverse J D ∧
      (∀ p, D p = (2 * Real.pi * p.1,
        (p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im))) ∧
      ∀ w, J w = ((2 * Real.pi)⁻¹ * w.1,
        Complex.equivRealProdCLM.symm (w.2.1, w.2.2 - (k : ℝ) * w.1))) ∧
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q ∧
    (∀ s : ℝ, ∀ z : ℂ, q (s + 1, z) = q (s, z)) ∧
    (∀ p : ℝ × ℂ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) q p)) ∧
    (∀ p : ℝ × ℂ, q p ∈ puncturedTube K ∧
      ‖(tubeInverse K (q p)).2‖ = outwardClockRadius K (a + p.2.re)) ∧
    outwardClockRadius K (a + 1) < ε ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) ≤ outwardClockRadius K (a + 1) := by
  intro K k ε hε
  obtain ⟨a, ha⟩ := select_radius K ε hε
  refine ⟨a, ?_⟩
  intro L q
  refine ⟨diskLift_smooth k a,
    ⟨liftLinear k, unliftLinear k, diskLift_derivative k a,
      unliftLinear_leftInverse k, liftLinear_apply k, unliftLinear_apply k⟩,
    (collarComplementCover_contMDiff K).comp (diskLift_smooth k a),
    disk_period K k a, whole_disk_regular K k a, ?_, ha, disk_radius K a⟩
  intro p
  exact ⟨nativeTubeParam_mem_puncturedTube K (collarInnerSource K (L p)),
    disk_radius_is_native K k a p.1 p.2⟩

private theorem checkedExpected :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ a : ℝ,
    let L : ℝ × ℂ → CollarLogCoordinates := fun p =>
      (2 * Real.pi * p.1, (a + p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im))
    let q := collarComplementCover K ∘ L
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, CollarLogCoordinates) ∞ L ∧
    (∃ (D : (ℝ × ℂ) →L[ℝ] CollarLogCoordinates)
        (J : CollarLogCoordinates →L[ℝ] (ℝ × ℂ)),
      (∀ p : ℝ × ℂ, HasFDerivAt L D p) ∧
      Function.LeftInverse J D ∧
      (∀ p, D p = (2 * Real.pi * p.1,
        (p.2.re, ((k : ℝ) * (2 * Real.pi)) * p.1 + p.2.im))) ∧
      ∀ w, J w = ((2 * Real.pi)⁻¹ * w.1,
        Complex.equivRealProdCLM.symm (w.2.1, w.2.2 - (k : ℝ) * w.1))) ∧
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q ∧
    (∀ s : ℝ, ∀ z : ℂ, q (s + 1, z) = q (s, z)) ∧
    (∀ p : ℝ × ℂ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) q p)) ∧
    (∀ p : ℝ × ℂ, q p ∈ puncturedTube K ∧
      ‖(tubeInverse K (q p)).2‖ = outwardClockRadius K (a + p.2.re)) ∧
    outwardClockRadius K (a + 1) < ε ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) ≤ outwardClockRadius K (a + 1) := the_whole_preferred_tube_has_one_regular_periodic_cover

end KnotHolonomy.ProofExecution20261113.OriginalTheWholePreferredTubeHasOneRegularPeriodicCover
