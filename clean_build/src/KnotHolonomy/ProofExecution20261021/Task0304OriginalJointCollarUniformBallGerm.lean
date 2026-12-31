import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
import KnotHolonomy.ProofExecution20261021.Task0304ProperSliceStrictRadialCollar
import KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarEndpointVelocity
import KnotHolonomy.ProofExecution20261021.Task0304UniformClosedBoxInOpenSeam
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Geometry SurfaceGenus SurfaceLocalGeometry
open SurfaceRelativeMorse SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting KnotType SphereChart
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalJointCollarUniformBallGerm
open Task0304PhysicalCompactSeifertBundle
open Task0304ProperSliceStrictRadialCollar Task0304OriginalCollarEndpointVelocity
open Task0304UniformClosedBoxInOpenSeam

private theorem original_collar_flow_on_width
    (S : CompactOrientedSurface.{u}) (q : KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary
      (S := S.core.carrier)) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    IsMIntegralCurveOn (fun t => curve f bc (q, t)) (normalizedInwardField f bc)
      (Icc 0 (collarWidth f bc)) := by
  dsimp only
  apply (curve_isMIntegralCurveOn _ _ q).mono
  intro t ht
  exact ⟨ht.1, ht.2.trans (by
    have hpos := (collarWidth_spec (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core)).1
    have hlt := (collarWidth_spec (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core)).2.1
    linarith)⟩

private theorem original_velocity_continuous
    (S : CompactOrientedSurface.{u}) (K : Representative) (v : ProperSliceSurface S K) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    Continuous (fun p : S.core.carrier =>
      mvfderiv boundaryModel v.embedding p (normalizedInwardField f bc p)) := by
  dsimp only
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  have ht := v.embedding.contMDiff.continuous_tangentMap (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hV := (normalizedInwardField_contMDiff f bc).continuous
  change Continuous (fun p : S.core.carrier =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4)
      (tangentMap boundaryModel 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) v.embedding
        (⟨p, normalizedInwardField f bc p⟩ : TangentBundle boundaryModel S.core.carrier))).2)
  exact continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4)).continuous.comp (ht.comp hV))

set_option backward.isDefEq.respectTransparency false in
private theorem original_collar_vector_deriv
    (S : CompactOrientedSurface.{u}) (K : Representative) (v : ProperSliceSurface S K)
    (q : KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := S.core.carrier)) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    ∀ t ∈ Icc 0 (collarWidth f bc),
      HasDerivWithinAt (fun r : ℝ => v.embedding (curve f bc (q, r)))
        (mvfderiv boundaryModel v.embedding (curve f bc (q, t))
          (normalizedInwardField f bc (curve f bc (q, t))))
        (Icc 0 (collarWidth f bc)) t := by
  dsimp only
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  intro t ht
  have hflow := original_collar_flow_on_width S q
  have hvD := (v.embedding.contMDiff (curve f bc (q, t))).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hc := hvD.hasMFDerivAt.comp_hasMFDerivWithinAt (x := t) (hflow t ht)
  convert hc.hasFDerivWithinAt.hasDerivWithinAt using 1 <;> try rfl
  change (mfderiv boundaryModel 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4)
      v.embedding (curve f bc (q, t))) (normalizedInwardField f bc (curve f bc (q, t))) =
    (mfderiv boundaryModel 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4)
      v.embedding (curve f bc (q, t))) ((1 : ℝ) • normalizedInwardField f bc (curve f bc (q, t)))
  simp only [one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem given_original_joint_collar_uniform_ball_germ
    (m : ℕ) (hm : 0 < m)
    (S : CompactOrientedSurface.{u}) (Kprime : Representative)
    (v : ProperSliceSurface S Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hBoundary : ∀ z : Circle,
      v.embedding (S.boundary.map (e z)) =
        (OrientedSphereChart.embedding (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z) : KnotHolonomy.Unknotting.SphereChart.E4)) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := S.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let bcS := core_boundary_conditions S.core
  let epsF := collarWidth fF bcF
  let epsS := collarWidth fS bcS
  letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let qF : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by
      rw [← SF.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  let qS : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map (e z), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩
  let CF : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
    (FF.embedding (curve fF bcF (qF z, t)) : KnotHolonomy.Unknotting.SphereChart.E4)
  let CS : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
    v.embedding (curve fS bcS (qS z, t))
  let q : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
    OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
  let G : Circle × (IF × IS) → KnotHolonomy.Unknotting.SphereChart.E4 := fun a =>
    CF a.1 a.2.1.val + CS a.1 a.2.2.val - q a.1
  ContMDiff ((𝓡 1).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
    𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ G →
  ∃ kappa : ℝ, 0 < kappa ∧ kappa ≤ epsF ∧ kappa ≤ epsS ∧
    ∀ (z : Circle) (tF : IF) (tS : IS),
      tF.val < kappa → tS.val < kappa →
      (tS.val = 0 → ‖G (z, (tF, tS))‖ = 1) ∧
      (0 < tS.val → ‖G (z, (tF, tS))‖ < 1) := by
  dsimp only
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := S.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let bcS := core_boundary_conditions S.core
  let epsF := collarWidth fF bcF
  let epsS := collarWidth fS bcS
  have hepsF : 0 < epsF := (collarWidth_spec fF bcF).1
  have hepsS : 0 < epsS := (collarWidth_spec fS bcS).1
  letI : Fact (0 < epsF) := ⟨hepsF⟩
  letI : Fact (0 < epsS) := ⟨hepsS⟩
  let IF := ↥(Icc (0 : ℝ) epsF)
  let IS := ↥(Icc (0 : ℝ) epsS)
  let zeroF : IF := ⟨0, le_rfl, hepsF.le⟩
  let zeroS : IS := ⟨0, le_rfl, hepsS.le⟩
  let qF : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary
      (S := SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by rw [← SF.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
  let qS : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary
      (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map (e z), by rw [← S.boundary.wholeBoundary]; exact ⟨e z, rfl⟩⟩
  let CF : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t => (FF.embedding (curve fF bcF (qF z, t)) : KnotHolonomy.Unknotting.SphereChart.E4)
  let CS : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t => v.embedding (curve fS bcS (qS z, t))
  let q : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z => OrientedSphereChart.ambientMap
    (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
  let G : Circle × (IF × IS) → KnotHolonomy.Unknotting.SphereChart.E4 := fun a =>
    CF a.1 a.2.1.val + CS a.1 a.2.2.val - q a.1
  change ContMDiff ((𝓡 1).prod ((𝓡∂ 1).prod (𝓡∂ 1))) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ G → _
  intro hG
  have hCFzero (z : Circle) : CF z 0 = q z := by
    have hb := congrArg (fun x : KnotType.S3 => (x : KnotHolonomy.Unknotting.SphereChart.E4)) (FF.boundary_eq z)
    have hq : (barePhysicalBoundaryRepresentative m hm z : KnotHolonomy.Unknotting.SphereChart.E4) = q z := by
      change ((originalSphereMotion m hm).final
        (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m z) : KnotHolonomy.Unknotting.SphereChart.E4) = _
      exact congrArg (fun x : KnotType.S3 => (x : KnotHolonomy.Unknotting.SphereChart.E4))
        (originalSphereMotion_final_boundary m hm z)
    simpa only [CF, curve_zero, qF] using hb.trans hq
  have hCSzero (z : Circle) : CS z 0 = q z := by
    simpa only [CS, curve_zero, qS, q, OrientedSphereChart.ambientMap] using hBoundary z
  have hCFnorm (z : Circle) (t : ℝ) : ‖CF z t‖ = 1 := by
    have h := (FF.embedding (curve fF bcF (qF z, t))).property
    simpa only [CF, Metric.mem_sphere, dist_zero_right] using h
  let p : Circle × IS → S.core.carrier := fun a => curve fS bcS (qS a.1, a.2.val)
  have hCScont : Continuous (fun a : Circle × IS => CS a.1 a.2.val) := by
    have h := hG.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
        Continuous (fun a : Circle × IS => (a.1, (zeroF, a.2))))
    convert h using 1
    funext a
    change CS a.1 a.2.val = CF a.1 0 + CS a.1 a.2.val - q a.1
    rw [hCFzero]
    abel
  have hpcont : Continuous p := by
    apply v.embedding.isEmbedding.continuous_iff.mpr
    exact hCScont
  let B : S.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun x =>
    mvfderiv boundaryModel v.embedding x (normalizedInwardField fS bcS x)
  have hB : Continuous B := original_velocity_continuous S Kprime v
  let D : Circle × (IF × IS) → ℝ := fun a =>
    2 * inner ℝ (G a) (B (p (a.1, a.2.2)))
  have hD : Continuous D := continuous_const.mul
    (hG.continuous.inner (hB.comp (hpcont.comp (continuous_fst.prodMk continuous_snd.snd))))
  have hdG (z : Circle) (tF : IF) (s : ℝ) (hs : s ∈ Icc 0 epsS) :
      HasDerivWithinAt (fun r : ℝ => CF z tF.val + CS z r - q z)
        (B (p (z, (⟨s, hs⟩ : IS)))) (Icc 0 epsS) s := by
    have hCS : HasDerivWithinAt (CS z) (B (p (z, (⟨s, hs⟩ : IS))))
        (Icc 0 epsS) s := original_collar_vector_deriv S Kprime v (qS z) s hs
    have hF : HasDerivWithinAt (fun _ : ℝ => CF z tF.val) 0 (Icc 0 epsS) s :=
      (hasDerivAt_const s _).hasDerivWithinAt
    have hq : HasDerivWithinAt (fun _ : ℝ => q z) 0 (Icc 0 epsS) s :=
      (hasDerivAt_const s _).hasDerivWithinAt
    have h := (hF.add hCS).sub hq
    simp only [zero_add, sub_zero] at h
    convert h using 1 <;> rfl
  have hDseam (z : Circle) : D (z, (zeroF, zeroS)) < 0 := by
    have hnorm : ContMDiff 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) 𝓘(ℝ, ℝ) ∞
        (fun x : KnotHolonomy.Unknotting.SphereChart.E4 => ‖x‖ ^ 2) :=
      (contDiff_norm_sq ℝ : ContDiff ℝ ∞
        (fun x : KnotHolonomy.Unknotting.SphereChart.E4 => ‖x‖ ^ 2)).contMDiff
    let H : C^∞⟮boundaryModel, S.core.carrier; 𝓘(ℝ), ℝ⟯ :=
      ⟨fun x => ‖v.embedding x‖ ^ 2, hnorm.comp v.embedding.contMDiff⟩
    have hflow := original_collar_flow_on_width S (qS z)
    have ht0 : (0 : ℝ) ∈ Icc 0 epsS := ⟨le_rfl, hepsS.le⟩
    have hscalar := integralCurve_value_hasDerivWithinAt H
      (normalizedInwardField fS bcS) (fun r => curve fS bcS (qS z, r))
      (Icc 0 epsS) hflow ht0
    have hend := (proper_slice_original_collar_endpoint_velocity S Kprime v (e z)).norm_sq
    have hs1 : HasDerivWithinAt (fun r : ℝ => ‖CS z r‖ ^ 2)
        (2 * inner ℝ (CS z 0) (B (p (z, zeroS)))) (Icc 0 epsS) 0 := by
      simpa only [CS, B, p, zeroS, curve_zero, qS] using hend
    have hs2 : HasDerivWithinAt (fun r : ℝ => ‖CS z r‖ ^ 2)
        (mvfderiv boundaryModel (fun x : S.core.carrier => ‖v.embedding x‖ ^ 2)
          (S.boundary.map (e z))
          (normalizedInwardField fS bcS (S.boundary.map (e z)))) (Icc 0 epsS) 0 := by
      change HasDerivWithinAt (fun r : ℝ => ‖CS z r‖ ^ 2)
        (mvfderiv boundaryModel (fun x : S.core.carrier => ‖v.embedding x‖ ^ 2)
          (curve fS bcS (qS z, 0))
          (normalizedInwardField fS bcS (curve fS bcS (qS z, 0)))) (Icc 0 epsS) 0 at hscalar
      have hc0 : curve fS bcS (qS z, 0) = S.boundary.map (e z) := curve_zero fS bcS (qS z)
      rw [hc0] at hscalar
      exact hscalar
    have hu : UniqueDiffWithinAt ℝ (Icc 0 epsS) 0 := (uniqueDiffOn_Icc hepsS) 0 ht0
    have heq := hu.eq_deriv _ hs1 hs2
    have hneg := proper_slice_normalized_collar_radial_neg S Kprime v (e z)
    have hneg' : 2 * inner ℝ (CS z 0) (B (p (z, zeroS))) < 0 := by
      rw [heq]
      exact hneg
    simpa only [D, G, zeroF, zeroS, hCFzero, hCSzero,
      add_sub_cancel_right] using hneg'
  let V : Set (Circle × (ℝ × (IF × IS))) :=
    {a | D (a.1, a.2.2) < 0}
  have hV : IsOpen V :=
    isOpen_lt (hD.comp (continuous_fst.prodMk continuous_snd.snd)) continuous_const
  have hseam : ∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V := hDseam
  obtain ⟨kappa, hkappa, _, hkF, hkS, hbox⟩ :=
    uniform_closed_box_in_open_seam epsF epsS 1 hepsF hepsS (by norm_num) V hV hseam
  have hDneg (z : Circle) (tF : IF) (tS : IS)
      (htF : tF.val ≤ kappa) (htS : tS.val ≤ kappa) : D (z, (tF, tS)) < 0 := by
    change (z, (0, (tF, tS))) ∈ V
    exact hbox ⟨by simpa only [abs_zero] using hkappa.le, htF, htS⟩
  refine ⟨kappa, hkappa, hkF.le, hkS.le, ?_⟩
  intro z tF tS htF htS
  constructor
  · intro hs0
    have hsz : tS = zeroS := Subtype.ext hs0
    rw [hsz]
    change ‖CF z tF.val + CS z 0 - q z‖ = 1
    rw [hCSzero]
    simpa only [add_sub_cancel_right] using hCFnorm z tF.val
  · intro hspos
    let A : ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun r => CF z tF.val + CS z r - q z
    let R : ℝ → ℝ := fun r => ‖A r‖ ^ 2
    let R' : ℝ → ℝ := fun r =>
      2 * inner ℝ (A r) (B (curve fS bcS (qS z, r)))
    have hAcont : ContinuousOn A (Icc 0 epsS) :=
      fun s hs => (hdG z tF s hs).continuousWithinAt
    have hRcont : ContinuousOn R (Icc 0 tS.val) :=
      (hAcont.norm.pow 2).mono (Icc_subset_Icc le_rfl tS.property.2)
    have hderiv : ∀ s ∈ interior (Icc 0 tS.val),
        HasDerivWithinAt R (R' s) (interior (Icc 0 tS.val)) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 tS.val := by simpa only [interior_Icc] using hs
      have hsI : s ∈ Icc 0 epsS := ⟨hs'.1.le, hs'.2.le.trans tS.property.2⟩
      exact (hdG z tF s hsI).norm_sq.mono (by
        intro r hr
        have hr' : r ∈ Ioo 0 tS.val := by simpa only [interior_Icc] using hr
        exact ⟨hr'.1.le, hr'.2.le.trans tS.property.2⟩)
    have hderivneg : ∀ s ∈ interior (Icc 0 tS.val), R' s < 0 := by
      intro s hs
      have hs' : s ∈ Ioo 0 tS.val := by simpa only [interior_Icc] using hs
      have hsI : s ∈ Icc 0 epsS := ⟨hs'.1.le, hs'.2.le.trans tS.property.2⟩
      exact hDneg z tF (⟨s, hsI⟩ : IS) htF.le (hs'.2.le.trans htS.le)
    have hanti : StrictAntiOn R (Icc 0 tS.val) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 tS.val) hRcont hderiv hderivneg
    have hlt := hanti ⟨le_rfl, hspos.le⟩ ⟨hspos.le, le_rfl⟩ hspos
    have hRzero : R 0 = 1 := by simp only [R, A, hCSzero, add_sub_cancel_right, hCFnorm, one_pow]
    rw [hRzero] at hlt
    change ‖G (z, (tF, tS))‖ ^ 2 < 1 at hlt
    nlinarith [norm_nonneg (G (z, (tF, tS)))]

end KnotHolonomy.ProofExecution20261021.Task0304OriginalJointCollarUniformBallGerm
