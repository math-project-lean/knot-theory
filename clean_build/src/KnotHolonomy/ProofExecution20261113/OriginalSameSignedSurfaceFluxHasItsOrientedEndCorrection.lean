import KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
import KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux
open OriginalSameBaselinePullsBackOnItsActualSeamTubes

open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
open KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection
local notation "G₀" => CompletionGeometryAssembly.geometryData

local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection

universe u

open private outer_boundary_open inner_boundary_open outer_seam_end inner_seam_end from
  KnotHolonomy.ProofExecution20261113.CompletionSeamTopology

private def cartan : Matrix2 →L[ℝ] ℝ :=
  Complex.imCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0))

private def fixedEndAngular (K : Representative) (χ : ℝ → ℝ) :
    (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] ℝ := by
  classical
  exact fun p => if p ∈ puncturedTube K then
    χ ‖(tubeInverse K p).2‖ •
      (sourceAngularForm (tubeInverse K p)).comp (mfderiv (𝓡 3) sourceModel (tubeInverse K) p)
    else 0

private theorem angular_smooth (K : Representative) (χ : ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun v : Model 2 => χ ‖v‖))
    (hz : ∀ t, outerRadius K ≤ t → χ t = 0) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => fixedEndAngular K χ u.proj u.2) := by
  have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => u.proj) := contMDiff_proj _
  intro u
  by_cases hp : u.proj ∈ puncturedTube K
  · let V := puncturedTube K
    have ho := puncturedTube_isOpen K
    have hf := tubeInverse_contMDiffOn K
    have hT : ContMDiffOn (𝓡 3).tangent sourceModel.tangent ∞
        (tangentMap (𝓡 3) sourceModel (tubeInverse K)) (Bundle.TotalSpace.proj ⁻¹' V) := by
      apply (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
      intro w hw
      have hx : w.proj ∈ V := hw
      exact (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hx)
        ((tubeInverse_contMDiffAt K hx).mdifferentiableAt (by simp))).symm
    have hn : Bundle.TotalSpace.proj ⁻¹' V ∈ 𝓝 u := (ho.preimage hproj.continuous).mem_nhds hp
    have h1 := (sourceAngularForm_contMDiffOn.comp hT
      (fun _ hw => tubeInverse_normal_ne_zero K hw)).contMDiffAt hn
    have h2 := (hs.contMDiff.contMDiffAt.comp u
      (contMDiffAt_snd.comp u ((tubeInverse_contMDiffAt K hp).comp u (hproj u))))
    apply (h2.mul h1).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    change w.proj ∈ puncturedTube K at hw
    simp only [fixedEndAngular, hw, ↓reduceIte]
    rfl
  · have hc : u.proj ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    have ho : IsOpen {v : TangentBundle (𝓡 3) (Complement K) | v.proj ∉ cutoffRegion K} :=
      (cutoffRegion_isClosed K).isOpen_compl.preimage hproj.continuous
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hc] with v hv
    by_cases h : v.proj ∈ puncturedTube K
    · have hr : outerRadius K ≤ ‖(tubeInverse K v.proj).2‖ := by
        by_contra hh
        exact hv ⟨tubeInverse K v.proj, (lt_of_not_ge hh).le, tubeInverse_right_inv K h⟩
      simp [fixedEndAngular, h, hz _ hr]
    · simp [fixedEndAngular, h]

private theorem angular_pullback (K : Representative) (χ : ℝ → ℝ)
    (p : nativeTubeSourceOpen K) (v : TangentSpace sourceModel p) :
    nativeTubeOneFormPullback K (fixedEndAngular K χ) p v =
      χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv K p v) := by
  simp only [nativeTubeOneFormPullback, fixedEndAngular, nativeTubeParam_mem_puncturedTube,
    ↓reduceIte, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  rw [FixedConeBridge.nativeTubeInverse_param_differential, tubeInverse_nativeTubeParam]

/-- The same two actual end connections share a single smooth radial cutoff.
The corrected forms are defined everywhere on the two spatial complements,
and reduce to the original longitude on the same smaller open disks. -/
theorem both_actual_spatial_ends_have_one_common_cutoff
    {K : Representative} (bd : ASDReference.BoundaryConnections (K := K)) (freq : ℝ)
    (β : Bool → LongitudeForm) (r : Bool → ℝ)
    (hr : ∀ e, 0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq (β e) (r e)) :
    ∃ (δ : ℝ) (χ : ℝ → ℝ), 0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
      ∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∃ η b : (p : Complement k) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
          (fun u : TangentBundle (𝓡 3) (Complement k) => η u.proj u.2) ∧
        ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
          (fun u : TangentBundle (𝓡 3) (Complement k) => b u.proj u.2) ∧
        (∀ p, p ∉ puncturedTube k → η p = 0) ∧
        (∀ p v, b p v - freq * η p v = ((bd e).val p v 0 0).im) ∧
        ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          let w := nativeTubeSourceDerivativeEquiv k p v
          nativeTubeOneFormPullback k η p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
          (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k b p v = β e p.1.1 w.1) := by
  let δ := min (r true) (r false) / 4
  have hδ : 0 < δ := div_pos (lt_min (hr true).1 (hr false).1) (by norm_num)
  have hlt (e : Bool) : 2 * δ < r e := by
    have h : 4 * δ ≤ r e := by
      have heq : 4 * δ = min (r true) (r false) := by dsimp [δ]; ring
      rw [heq]
      cases e
      · exact min_le_right _ _
      · exact min_le_left _ _
    linarith
  let f : ContDiffBump (0 : ℝ) :=
    ⟨δ^2, (2*δ)^2, sq_pos_of_pos hδ, by nlinarith [sq_pos_of_pos hδ]⟩
  let χ := fun t : ℝ => f (t^2)
  have hone (t : ℝ) (ht : 0 ≤ t) (hd : t ≤ δ) : χ t = 1 := by
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]
    change t^2 ≤ δ^2
    nlinarith
  have hzero (t : ℝ) (ht : 2*δ ≤ t) : χ t = 0 := by
    apply f.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]
    change (2*δ)^2 ≤ t^2
    nlinarith
  refine ⟨δ, χ, hδ, hlt, f.contDiff.comp (contDiff_id.pow 2), hone, hzero, ?_⟩
  intro e k
  let η := fixedEndAngular k χ
  let b := fun p => (cartan.comp ((bd e).val p)) + freq • η p
  have hη := angular_smooth k χ (f.contDiff.comp (contDiff_norm_sq ℝ)) (fun t ht =>
    hzero t ((((hlt e).le.trans (hr e).2.1).trans (innerRadius_lt_outerRadius k).le).trans ht))
  refine ⟨η, b, hη, ?_, ?_, ?_, ?_⟩
  · exact (cartan.contMDiff.comp (bd e).property.2).add
      ((contMDiff_const (c := freq)).mul hη)
  · intro p hp
    simp [η, fixedEndAngular, hp]
  · intro p v
    exact add_sub_cancel_right _ _
  · intro p v w
    have h := angular_pullback k χ p v
    refine ⟨h, ?_⟩
    intro hp
    have hrp : ‖p.1.2‖ < r e := by linarith [hlt e]
    rw [hone _ (norm_nonneg _) hp, one_mul] at h
    change (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
      freq * nativeTubeOneFormPullback k (fixedEndAngular k χ) p v = _
    rw [h]
    exact the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
      (bd e).val freq (β e) (r e) (hr e).2.2 p hrp v

private def endDisk {K : Representative} (d : ImmersedDisk K) (e : Bool) (r : ℝ) :
    Set (Completion.Ambient d) :=
  (fun z : Source × Completion.EndTime => actualSeamTubeMap d e (z.1, seamClock d z.2)) ''
    (closedRadialDomain r ×ˢ univ)

private theorem endDisk_closed {K : Representative} (d : ImmersedDisk K) (e : Bool) (r : ℝ) :
    IsClosed (endDisk d e r) := by
  let k := ASDGeometry.endKnot (K := K) e
  let ι : UnitS3 → Completion.AmbientBoundary d :=
    if e then Completion.outerBoundary d else Completion.innerBoundary d
  have hi : Continuous ι := by
    cases e
    · exact (inner_boundary_open d).continuous
    · exact (outer_boundary_open d).continuous
  let L := (ι ∘ tubeMap k) '' closedRadialDomain r
  have hL : IsClosed L := ((KnotExterior.closedRadialDomain_isCompact r).image
    (hi.comp (tubeMap_contMDiff k).continuous)).isClosed
  have he (p : Source) (t : Completion.EndTime) :
      actualSeamTubeMap d e (p, seamClock d t) =
        Completion.ambientEnd d (ι (tubeMap k p), t) := by
    cases e
    · exact inner_seam_end d _ t
    · exact outer_seam_end d _ t
  have hset : endDisk d e r = Completion.ambientEnd d '' (L ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨⟨p,t⟩, ⟨hp,_⟩, rfl⟩
      exact ⟨(ι (tubeMap k p), t), ⟨⟨p, hp, rfl⟩, mem_univ _⟩, (he p t).symm⟩
    · rintro ⟨⟨b,t⟩, ⟨⟨p,hp,hb⟩,_⟩, rfl⟩
      change ι (tubeMap k p) = b at hb
      subst b
      exact ⟨(p,t), ⟨hp, mem_univ _⟩, he p t⟩
  rw [hset]
  have hc := CompletionAttachTopology.attach_quotient_closed (GlobalBlowup d)
    (Completion.AmbientBoundary d) ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))
    _ (isClosedMap_inr _ (hL.prod (isClosed_univ : IsClosed (univ : Set Completion.EndTime))))
  rw [Set.image_image] at hc
  exact hc

/-- The full smooth ambient extension agrees on open neighborhoods of the closed
end disks, including the zero section and the seam at time zero. The projection
is only asserted there. -/
theorem the_actual_horizontal_form_extends_around_both_closed_end_disks :
    ∀ {K : Representative} (d : ImmersedDisk K),
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ∀ r : Bool → ℝ, (∀ e, r e < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
      ∃ (V : Bool → Set (Completion.Ambient d))
        (projection : Bool → Completion.Ambient d → Completion.Surface d)
        (A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
        (∀ e, IsOpen (V e)) ∧ Disjoint (V true) (V false) ∧
        ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
        ∀ e, ContMDiffOn IA IS ∞ (projection e) (V e) ∧
          (∀ p ∈ V e, A p = (b (projection e p)).comp (mfderiv IA IS (projection e) p)) ∧
          ∀ (p : Source) (t : Completion.EndTime), ‖p.2‖ ≤ r e →
            let z := (p, seamClock d t)
            let q := actualSeamTubeMap d e z
            q ∈ V e ∧ projection e q = seam d e (z.1.1, z.2) ∧
            ∀ (v : TangentSpace IT z),
              A q (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                b (seam d e (z.1.1, z.2))
                  (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2)) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.ambientT2
  let := G.ambientSecondCountable
  let : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  let : SigmaCompactSpace (Completion.Ambient d) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : ParacompactSpace (Completion.Ambient d) := paracompact_of_locallyCompact_sigmaCompact
  let : NormalSpace (Completion.Ambient d) := NormalSpace.of_paracompactSpace_r1Space
  intro b hb r hr
  obtain ⟨U, projection, A, hU, hdis, hA, hπ⟩ :=
    the_actual_completed_seam_tube_pulls_back_the_same_surface_covector d b hb
  let C := fun e => endDisk d e (r e)
  have hsub (e : Bool) : C e ⊆ U e := by
    rintro _ ⟨⟨p,t⟩, ⟨hp,_⟩, rfl⟩
    change ‖p.2‖ ≤ r e at hp
    exact ((hπ e).2.2 (p, seamClock d t) (hp.trans_lt (hr e))).1
  have hO := (hU true).union (hU false)
  have hC : IsClosed (C true ∪ C false) :=
    (endDisk_closed d true _).union (endDisk_closed d false _)
  have hsub' := Set.union_subset_union (hsub true) (hsub false)
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IA (n := ⊤)
    hO.isClosed_compl hC (Set.disjoint_left.mpr (fun _ hx hy => hx (hsub' hy)))
  let V := fun e => U e ∩ interior {x | χ x = 1}
  let A' := fun x => χ x • A x
  have hEq (e : Bool) (x : Completion.Ambient d) (hx : x ∈ V e) : A' x = A x := by
    have h : χ x = 1 := interior_subset (s := {z : Completion.Ambient d | χ z = 1}) hx.2
    exact (congrArg (fun c : ℝ => c • A x) h).trans (one_smul ℝ (A x))
  refine ⟨V, projection, A', fun e => (hU e).inter isOpen_interior,
    hdis.mono inter_subset_left inter_subset_left, ?_, ?_⟩
  · intro z
    let pr : TangentBundle IA (Completion.Ambient d) → Completion.Ambient d := Bundle.TotalSpace.proj
    have hp : Continuous pr := FiberBundle.continuous_proj _ _
    have hpc : ContMDiff (𝓡 4).tangent IA ∞ pr := contMDiff_proj (TangentSpace IA)
    by_cases h : z.proj ∈ U true ∪ U false
    · have hn : pr ⁻¹' (U true ∪ U false) ∈ 𝓝 z := (hO.preimage hp).mem_nhds h
      exact (χ.contMDiff.comp hpc).contMDiffAt.mul (hA.contMDiffAt hn)
    · have hz : ∀ᶠ x in 𝓝 z.proj, χ x = 0 := hzero.filter_mono (nhds_le_nhdsSet h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(hp.tendsto z).eventually hz] with w hw
      change χ w.proj = 0 at hw
      simp [A', hw]
  · intro e
    refine ⟨(hπ e).1.mono inter_subset_left, fun x hx =>
      (hEq e x hx).trans ((hπ e).2.1 x hx.1), ?_⟩
    intro p t hp z q
    obtain ⟨hq, hqπ, hv⟩ := (hπ e).2.2 z (hp.trans_lt (hr e))
    have hqC : q ∈ C e := ⟨(p,t), ⟨hp, mem_univ _⟩, rfl⟩
    have hu : ∀ i : Bool, C i ⊆ C true ∪ C false := by
      intro i
      cases i
      · exact subset_union_right
      · exact subset_union_left
    have hmem : q ∈ C true ∪ C false := hu e hqC
    have hqV : q ∈ V e := ⟨hq, mem_interior_iff_mem_nhds.mpr
      (hone.filter_mono (nhds_le_nhdsSet hmem))⟩
    refine ⟨hqV, hqπ, ?_⟩
    rw [hEq e q hqV]
    exact hv


theorem the_same_signed_flux_and_baseline_have_their_actual_oriented_native_end_correction :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∃ (δ : ℝ) (χ : ℝ → ℝ), 0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          ∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
          ∃ η b : (p : Complement k) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle (𝓡 3) (Complement k) => η u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle (𝓡 3) (Complement k) => b u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η p = 0) ∧
            (∀ p v, b p v - x.val * η p v = ((bd e).val p v 0 0).im) ∧
            ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k η p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k b p v = β e p.1.1 w.1)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            (∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N) ∧
            (∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ (e : Bool) (p : Source) (t : Completion.EndTime), ‖p.2‖ ≤ r e →
                let z := (p, seamClock d t)
                let q := actualSeamTubeMap d e z
                q ∈ U e ∧ projTube e q = seam d e (z.1.1, z.2) ∧
                ∀ (v : TangentSpace IT z),
                  A q (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (z.1.1, z.2))
                      (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2))) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w) ∧
            ∀ S : ASDSetup.Raw.{u} d ν x.val, S.boundary = bd → S.GeometryConditions →
              ∀ s : Completion.Surface d,
                let C := S.metricData.normalCharts s
                ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
                  ContDiff ℝ ∞ α ∧
                  (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
                    (ASDGeometry.baseCoordinates v)) ∧
                  ∀ (z : Model 4) (hz : z ∈ C.chart.source)
                    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
                    let q := ASDGeometry.normalChartPoint S.completion C z hz hn
                    (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                      S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
                    (S.cutoff (ASDGeometry.normalRadius z) = 1 →
                      ∀ (b₀ : ℝ) (v : Model 4),
                        (b₀ + x.val * α z v) -
                          x.val * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := by
  intro m hm x hx ν ell hν hc K
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hD⟩ :=
    the_same_signed_flux_baseline_has_its_actual_seam_tube_pullback_and_metric_chart_correction.{u} m hm x hx ν ell hν hc
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, ?_, ?_⟩
  · exact both_actual_spatial_ends_have_one_common_cutoff (K := K)
      (fun e => (B e).val) x.val β r (fun e => (hβ e).2)
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b, hb, hRim, hOff, hFlux, _hOld, hRaw⟩ := hD d
  have hr (e : Bool) : r e < tubeRadius (ASDGeometry.endKnot (K := K) e) :=
    ((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius _)).trans (outerRadius_lt_tubeRadius _)
  obtain ⟨U, projTube, A, hU, hdis, hA, hπ⟩ :=
    the_actual_horizontal_form_extends_around_both_closed_end_disks d b hb r hr
  have hSeam : ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (B e).val.val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w := by
    intro e p hp v t a k z w
    obtain ⟨hUz, hPz, hrow⟩ := (hπ e).2.2 (p : Source) t hp.le
    refine ⟨hUz, hPz, (hrow (w,a)).trans ?_⟩
    have hβRim := hRim e (p.1.1, t) (w.1, a)
    have hCartan := the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
      (B e).val.val x.val (β e) (r e) ((hβ e).2.2.2) p hp v
    exact hβRim.trans hCartan.symm
  refine ⟨b, hb, hRim, hOff, hFlux, ⟨U, projTube, A, hU, hdis, hA,
    (fun e => (hπ e).2.2), (fun e => ⟨(hπ e).1, (hπ e).2.1⟩), ?_, hSeam⟩, hRaw⟩
  exact (the_same_classified_baseline_has_its_actual_oriented_native_end_correction.{u} m hm x hx ν ell hν hc).1
    d (fun e => (B e).val) β r U projTube
      (show (letI := (G₀ d).ambientCharts; (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ) from A)
      (fun e => (hβ e).2.2.2) hSeam

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        (∃ (δ : ℝ) (χ : ℝ → ℝ), 0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          ∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
          ∃ η b : (p : Complement k) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle (𝓡 3) (Complement k) => η u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle (𝓡 3) (Complement k) => b u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η p = 0) ∧
            (∀ p v, b p v - x.val * η p v = ((bd e).val p v 0 0).im) ∧
            ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k η p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k b p v = β e p.1.1 w.1)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            (∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N) ∧
            (∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ (e : Bool) (p : Source) (t : Completion.EndTime), ‖p.2‖ ≤ r e →
                let z := (p, seamClock d t)
                let q := actualSeamTubeMap d e z
                q ∈ U e ∧ projTube e q = seam d e (z.1.1, z.2) ∧
                ∀ (v : TangentSpace IT z),
                  A q (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (z.1.1, z.2))
                      (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2))) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w) ∧
            ∀ S : ASDSetup.Raw.{u} d ν x.val, S.boundary = bd → S.GeometryConditions →
              ∀ s : Completion.Surface d,
                let C := S.metricData.normalCharts s
                ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
                  ContDiff ℝ ∞ α ∧
                  (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
                    (ASDGeometry.baseCoordinates v)) ∧
                  ∀ (z : Model 4) (hz : z ∈ C.chart.source)
                    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
                    let q := ASDGeometry.normalChartPoint S.completion C z hz hn
                    (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                      S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
                    (S.cutoff (ASDGeometry.normalRadius z) = 1 →
                      ∀ (b₀ : ℝ) (v : Model 4),
                        (b₀ + x.val * α z v) -
                          x.val * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := the_same_signed_flux_and_baseline_have_their_actual_oriented_native_end_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
