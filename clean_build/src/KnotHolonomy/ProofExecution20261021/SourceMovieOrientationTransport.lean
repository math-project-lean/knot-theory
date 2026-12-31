import KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
import KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport
import KnotHolonomy.Handoff20261011.TargetActualMeridian
import KnotHolonomy.Handoff20261011.TargetPeripheralTransport
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeForm
import Mathlib.Tactic

/-! The exact actual movie and literal reflection reverse the original SOURCE
outward-first orientation. This is a new mutable draft, not a kernel result.
The omitted north pole is included. No intermediate fixed-complement invariance,
frame nondegeneracy, or orientation-reversal hypothesis is assumed.
Root model gate/registration is required before any native execution.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold
open scoped Manifold ContDiff Matrix Topology

namespace KnotHolonomy.ProofExecution20261021.SourceMovieOrientationTransport
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Geometry KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Handoff20261011 KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
open KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport

local instance sourceSphereDimension : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_START_O1_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_START_O1_NOT_PASS"

private theorem embedding_ne_northPole (x : SphereChart.R3) :
    OrientedSphereChart.embedding x ≠ SphereChart.northPole := by
  change OrientedSphereChart.chartMap x ≠ SphereChart.northPole
  rw [OrientedSphereChart.chartMap_stereographic]
  have h := (stereographic' 3 SphereChart.northPole).map_target
    (by simp : OrientedSphereChart.targetCoordinates x ∈
      (stereographic' 3 SphereChart.northPole).target)
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using h

private theorem embedding_surjective_off_northPole (q : S3)
    (hq : q ≠ SphereChart.northPole) :
    ∃ x : SphereChart.R3, OrientedSphereChart.embedding x = q := by
  refine ⟨OrientedSphereChart.targetCoordinates.symm
    ((stereographic' 3 SphereChart.northPole) q), ?_⟩
  change OrientedSphereChart.chartMap _ = q
  rw [OrientedSphereChart.chartMap_stereographic,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (stereographic' 3 SphereChart.northPole).left_inv (by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hq)

/-- O1: the actual movie endpoint is literally identity on a neighborhood
of its omitted pole, not merely pointwise fixed at that pole. -/
theorem actual_endpoint_pole_germ (m : ℕ) (hm : 2 ≤ m) :
    (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm : S3 → S3)
      =ᶠ[𝓝 SphereChart.northPole] id := by
  let C₀ := TargetActualMeridian.Movie.actualSpaceMovieSupport m hm
  let C : Set S3 := OrientedSphereChart.embedding '' C₀
  have hc : IsCompact C :=
    (TargetActualMeridian.Movie.actualSpaceMovieSupport_compact m hm).image
      OrientedSphereChart.embedding.contMDiff.continuous
  have hn : SphereChart.northPole ∉ C := by
    rintro ⟨x, _hx, hx⟩
    exact embedding_ne_northPole x hx
  have hu : Cᶜ ∈ 𝓝 SphereChart.northPole := hc.isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [hu] with q hq
  have hpre : OrientedSphereTransport.sphereTransport.symm q ∉
      SphereChart.embedding '' C₀ := by
    rintro ⟨x, hx, he⟩
    apply hq
    refine ⟨x, hx, ?_⟩
    rw [← OrientedSphereTransport.sphereTransport_frozenEmbedding, he,
      OrientedSphereTransport.sphereTransport.apply_symm_apply]
  have hoff := chartDiffeotopyMap_eq_self_off SphereChart.northPole
    (TargetActualMeridian.Movie.actualSpaceMovie m hm)
    (TargetActualMeridian.Movie.actualSpaceMovie_fixed_off_support m hm)
    (1 : unitInterval) hpre
  change OrientedSphereTransport.sphereTransport
    (chartDiffeotopyMap SphereChart.northPole
      (TargetActualMeridian.Movie.actualSpaceMovie m hm)
      (1, OrientedSphereTransport.sphereTransport.symm q)) = q
  rw [hoff, OrientedSphereTransport.sphereTransport.apply_symm_apply]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O1_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O1_SOURCE_BOUNDARY_NOT_PASS"

private theorem pole_derivative_apply (m : ℕ) (hm : 2 ≤ m)
    (v : TangentSpace (𝓡 3) SphereChart.northPole) :
    mfderiv (𝓡 3) (𝓡 3)
      (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm)
      SphereChart.northPole v = v := by
  have hd := (actual_endpoint_pole_germ m hm).mfderiv_eq
    (I := 𝓡 3) (I' := 𝓡 3)
  have hv := congrArg (fun L : TangentSpace (𝓡 3) SphereChart.northPole →L[ℝ]
      TangentSpace (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm SphereChart.northPole) => L v) hd
  exact hv.trans (by rw [mfderiv_id]; rfl)

/-- O2: the same actual endpoint preserves outward-first positivity at EVERY
sphere point, including the genuine source-complement north pole. -/
theorem actual_endpoint_outward_pos (m : ℕ) (hm : 2 ≤ m) (q : S3)
    (v : Fin 3 → TangentSpace (𝓡 3) q)
    (hpos : 0 < (KnotNormalOrientation.rowFrame (q : SphereChart.E4)
      (sphereAmbientTangent q (v 0)) (sphereAmbientTangent q (v 1))
      (sphereAmbientTangent q (v 2))).det) :
    0 < (KnotNormalOrientation.rowFrame
      (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm q : SphereChart.E4)
      (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm q)
        (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) q (v 0)))
      (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm q)
        (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) q (v 1)))
      (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm q)
        (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) q (v 2)))).det := by
  by_cases hq : q = SphereChart.northPole
  · subst q
    have hp : TargetActualMeridian.actualEndpointSphereDiffeomorph m hm
        SphereChart.northPole = SphereChart.northPole :=
      (actual_endpoint_pole_germ m hm).eq_of_nhds
    simp only [pole_derivative_apply]
    rw [hp]
    exact hpos
  · obtain ⟨x, rfl⟩ := embedding_surjective_off_northPole q hq
    have h := TargetActualMeridian.NativeOrientation.native_frame_det_pos_transport
      (TargetActualMeridian.Movie.actualSpaceMovie m hm)
      (TargetActualMeridian.Movie.actualSpaceMovieSupport m hm)
      (TargetActualMeridian.Movie.actualSpaceMovieSupport_compact m hm)
      (TargetActualMeridian.Movie.actualSpaceMovie_fixed_off_support m hm)
      x (v 0) (v 1) (v 2) hpos
    simpa only [sphereAmbientTangent,
      TargetActualMeridian.NativeOrientation.pushedNativeVector,
      TargetActualMeridian.actualEndpointSphereDiffeomorph,
      TargetActualMeridian.Movie.actualChartSphereMovie] using h

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O2_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O2_SOURCE_BOUNDARY_NOT_PASS"

/-- O3: differentiate the whole-function equation of the SAME actual F.
Every tangent inclusion is genuine; no intermediate complement invariance. -/
theorem sameF_ambient_tangent_chain (m : ℕ) (hm : 2 ≤ m)
    (p : Complement (sourceRepresentative m)) (v : TangentSpace (𝓡 3) p) :
    complementAmbientTangent (targetRepresentative m) (fixedComplementDiffeomorph m hm p)
      (mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p v) =
    TwoTermRationalNumerator.ambientPlaneMirror
      (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3))
        (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) (p : S3)
          (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p v))) := by
  let E := TargetActualMeridian.actualEndpointSphereDiffeomorph m hm
  let F := fixedComplementDiffeomorph m hm
  let M : SphereChart.E4 →L[ℝ] SphereChart.E4 :=
    TwoTermRationalNumerator.ambientPlaneMirror.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : complementAmbientMap (targetRepresentative m) ∘ F =
      M ∘ ((Subtype.val : S3 → SphereChart.E4) ∘ (E ∘ inclusion (sourceRepresentative m))) := by
    funext q
    exact congrArg (Subtype.val : S3 → SphereChart.E4)
      (fixedComplementDiffeomorph_apply_coe m hm q)
  have hi := (inclusion (sourceRepresentative m)).contMDiff.mdifferentiable (by simp) p
  have he := E.mdifferentiable (by simp) (p : S3)
  have hc := ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp)
    (E (p : S3)))
  have hM : MDifferentiableAt 𝓘(ℝ, SphereChart.E4) 𝓘(ℝ, SphereChart.E4)
      (M : SphereChart.E4 → SphereChart.E4) (E (p : S3) : SphereChart.E4) :=
    (M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have ht := (complementAmbientMap_contMDiff (targetRepresentative m)).mdifferentiable
    (by simp) (F p)
  have hf := F.mdifferentiable (by simp) p
  let H : Complement (sourceRepresentative m) → SphereChart.E4 :=
    (Subtype.val : S3 → SphereChart.E4) ∘ (E ∘ inclusion (sourceRepresentative m))
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, SphereChart.E4) H p :=
    hc.comp p (he.comp p hi)
  have hlin : mvfderiv (𝓡 3) (M ∘ H) p = M.comp (mvfderiv (𝓡 3) H p) := by
    rw [mvfderiv_comp p hM hh, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hHder : mvfderiv (𝓡 3) H p =
      (sphereAmbientTangent (E (p : S3))).comp
        ((mfderiv (𝓡 3) (𝓡 3) E (p : S3)).comp
          (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p)) := by
    dsimp only [H]
    rw [mvfderiv_comp
      (f := (E : S3 → S3) ∘ (inclusion (sourceRepresentative m) : Complement (sourceRepresentative m) → S3))
      (g := (Subtype.val : S3 → SphereChart.E4)) p hc (he.comp p hi),
      mfderiv_comp
        (f := (inclusion (sourceRepresentative m) : Complement (sourceRepresentative m) → S3))
        (g := (E : S3 → S3)) p he hi]
    rfl
  have h := congrArg (fun f : Complement (sourceRepresentative m) → SphereChart.E4 =>
    mvfderiv (𝓡 3) f p) hfun
  rw [mvfderiv_comp p ht hf, hlin, hHder] at h
  have hv := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] SphereChart.E4 => L v) h
  exact hv

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O3_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O3_SOURCE_BOUNDARY_NOT_PASS"

private theorem nativeRows_eq_rowFrame (K : Representative) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeOutwardFirstRows K p v = KnotNormalOrientation.rowFrame
      (complementAmbientMap K p) (complementAmbientTangent K p (v 0))
      (complementAmbientTangent K p (v 1)) (complementAmbientTangent K p (v 2)) := by
  ext i j
  fin_cases i <;> rfl

/-- O4: the actual movie followed by the literal reflection sends every
positive SOURCE frame to a negative target frame. -/
theorem sameF_push_outward_negative (m : ℕ) (hm : 2 ≤ m)
    (p : Complement (sourceRepresentative m)) (v : Fin 3 → TangentSpace (𝓡 3) p)
    (hpos : 0 < (nativeOutwardFirstRows (sourceRepresentative m) p v).det) :
    (nativeOutwardFirstRows (targetRepresentative m) (fixedComplementDiffeomorph m hm p)
      (fun i => mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p (v i))).det < 0 := by
  have hs : 0 < (KnotNormalOrientation.rowFrame ((p : S3) : SphereChart.E4)
      (sphereAmbientTangent (p : S3)
        (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 0)))
      (sphereAmbientTangent (p : S3)
        (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 1)))
      (sphereAmbientTangent (p : S3)
        (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 2)))).det := by
    rw [nativeRows_eq_rowFrame] at hpos
    simp only [complementAmbientTangent_eq, ContinuousLinearMap.comp_apply] at hpos
    convert! hpos using 1
  have hmoving := actual_endpoint_outward_pos m hm (p : S3)
    (fun i => mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v i)) hs
  have hrows :
      nativeOutwardFirstRows (targetRepresentative m) (fixedComplementDiffeomorph m hm p)
        (fun i => mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p (v i)) =
      KnotNormalOrientation.rowFrame
        (TwoTermRationalNumerator.ambientPlaneMirror
          (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3) : SphereChart.E4))
        (TwoTermRationalNumerator.ambientPlaneMirror
          (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3))
            (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) (p : S3)
              (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 0)))))
        (TwoTermRationalNumerator.ambientPlaneMirror
          (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3))
            (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) (p : S3)
              (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 1)))))
        (TwoTermRationalNumerator.ambientPlaneMirror
          (sphereAmbientTangent (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3))
            (mfderiv (𝓡 3) (𝓡 3) (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm) (p : S3)
              (mfderiv (𝓡 3) (𝓡 3) (inclusion (sourceRepresentative m)) p (v 2))))) := by
    rw [nativeRows_eq_rowFrame]
    simp only [sameF_ambient_tangent_chain, complementAmbientMap,
      fixedComplementDiffeomorph_apply_coe]
    rfl
  rw [hrows, TargetPeripheralTransport.mirror_rowFrame_det]
  exact neg_neg_of_pos hmoving

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O4_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O4_SOURCE_BOUNDARY_NOT_PASS"
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O5_COORDINATE_FACTOR_START_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O5_COORDINATE_FACTOR_START_NOT_PASS"

/-- O5: the literal inverse derivative of the positive target cone frame is
negative in the original SOURCE outward-first orientation. No nondegeneracy
or orientation-reversal certificate is supplied as an input. -/
theorem actual_pulled_frame_outward_negative (m : ℕ) (hm : 2 ≤ m)
    (nu : ℝ) (hnu : nu ≠ 0) (zt : Circle) (p : Complement (sourceRepresentative m)) :
    (nativeOutwardFirstRows (sourceRepresentative m) p
      (pulledConeFrame (fixedComplementDiffeomorph m hm) nu zt p)).det < 0 := by
  let F := fixedComplementDiffeomorph m hm
  let u := pulledConeFrame F nu zt p
  let B := complementCoordinateFrame (sourceRepresentative m) (1 : Circle) p
  let Q := complementCoordinateDerivativeEquiv (sourceRepresentative m) (1 : Circle) p
  let c : Fin 3 → SphereChart.R3 := fun i => Q (u i)
  have hu (i : Fin 3) : B (c i) = u i := by
    change (complementCoordinateDerivativeEquiv (sourceRepresentative m) (1 : Circle) p).symm
      ((complementCoordinateDerivativeEquiv (sourceRepresentative m) (1 : Circle) p) (u i)) = u i
    exact (complementCoordinateDerivativeEquiv (sourceRepresentative m) (1 : Circle) p).symm_apply_apply _
  have hb : 0 < (nativeOutwardFirstRows (sourceRepresentative m) p
      (fun i => B (Pi.single i 1))).det := by
    change 0 < (nativeOutwardFirstRows (sourceRepresentative m) p
      (fun i => complementCoordinateFrame (sourceRepresentative m) (1 : Circle) p (Pi.single i 1))).det
    rw [nativeCoordinateFrame_outward_det]
    exact chartDensity_pos _
  have hbeta := sameF_push_outward_negative m hm p
    (fun i => B (Pi.single i 1)) hb
  let A : SphereChart.R3 →L[ℝ] SphereChart.E4 :=
    (complementAmbientTangent (targetRepresentative m) (F p)).comp
      ((mfderiv (𝓡 3) (𝓡 3) F p).comp B)
  have htarget : KnotNormalOrientation.rowFrame
      (complementAmbientMap (targetRepresentative m) (F p))
      (A (c 0)) (A (c 1)) (A (c 2)) =
      nativeOutwardFirstRows (targetRepresentative m) (F p)
        (patchedConeFrame (targetRepresentative m) nu zt (F p)) := by
    rw [nativeRows_eq_rowFrame]
    congr 1 <;> simp only [A, ContinuousLinearMap.comp_apply, hu, u,
      pulledConeFrame, inverseDerivative_right]
  have hbrows : KnotNormalOrientation.rowFrame
      (complementAmbientMap (targetRepresentative m) (F p))
      (A (Pi.single 0 1)) (A (Pi.single 1 1)) (A (Pi.single 2 1)) =
      nativeOutwardFirstRows (targetRepresentative m) (F p)
        (fun i => mfderiv (𝓡 3) (𝓡 3) F p (B (Pi.single i 1))) := by
    rw [nativeRows_eq_rowFrame]
    rfl
  have hfactor := TargetPositivePushOffOrientation.rowFrame_linearMap_det A
    (complementAmbientMap (targetRepresentative m) (F p)) (c 0) (c 1) (c 2)
  rw [htarget, hbrows] at hfactor
  have hw := patchedConeFrame_outward_det_pos (targetRepresentative m) hnu zt (F p)
  have hcprod : 0 < (nativeOutwardFirstRows (targetRepresentative m) (F p)
      (fun i => mfderiv (𝓡 3) (𝓡 3) F p (B (Pi.single i 1)))).det *
        Matrix.det ![c 0, c 1, c 2] := by
    rw [← hfactor]
    exact hw
  have hcneg : Matrix.det ![c 0, c 1, c 2] < 0 := by
    rcases mul_pos_iff.mp hcprod with ⟨hbad, _⟩ | ⟨_hbeta, hgood⟩
    · exact (not_lt_of_ge hbeta.le hbad).elim
    · exact hgood
  have hcoord : nativeFrameCoordinateRows (sourceRepresentative m) (1 : Circle) p u =
      ![c 0, c 1, c 2] := by
    ext i j
    fin_cases i <;> rfl
  change (nativeOutwardFirstRows (sourceRepresentative m) p u).det < 0
  rw [nativeOutwardFirstRows_det (sourceRepresentative m) (1 : Circle), hcoord]
  exact mul_neg_of_neg_of_pos hcneg (chartDensity_pos _)

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O5_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O5_SOURCE_BOUNDARY_NOT_PASS"

/-- O6: exactly one comparison tangent vector is negated. The physical SOURCE
orientation stays the original outward-first orientation. -/
theorem actual_pulled_frame_one_flip_positive (m : ℕ) (hm : 2 ≤ m)
    (nu : ℝ) (hnu : nu ≠ 0) (zt : Circle) (p : Complement (sourceRepresentative m)) :
    0 < (nativeOutwardFirstRows (sourceRepresentative m) p
      (fun i : Fin 3 => if i = 0 then
        -(pulledConeFrame (fixedComplementDiffeomorph m hm) nu zt p i)
        else pulledConeFrame (fixedComplementDiffeomorph m hm) nu zt p i)).det := by
  have hn := actual_pulled_frame_outward_negative m hm nu hnu zt p
  rw [nativeRows_eq_rowFrame] at hn
  have hp := neg_pos.mpr hn
  rw [← TargetPositivePushOffOrientation.rowFrame_det_neg_normal] at hp
  simpa only [nativeRows_eq_rowFrame, ite_eq_left rfl,
    ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_true, map_neg] using hp

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_ORIENTATION_O6_SOURCE_BOUNDARY_NOT_PASS")
  Lean.logInfo "SOURCE_ORIENTATION_O6_SOURCE_BOUNDARY_NOT_PASS"
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceMovieOrientationTransport.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261021.SourceMovieOrientationTransport
