import KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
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

open KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
local notation "I₃" => 𝓡 3
local notation "I₁" => 𝓡 1

namespace KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds

universe u

/-- A smooth coefficient on the entire native complement which pulls back to
the longitude inside a positive collar extends smoothly across the actual knot. -/
theorem extend_the_actual_spatial_end_across_its_knot (K : Representative)
    (δ : ℝ) (hδ : 0 < δ) (hlt : δ < tubeRadius K)
    (β : LongitudeForm)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I₁ Circle => β z.proj z.2))
    (b : (p : Complement K) → TangentSpace I₃ p →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I₃ (Complement K) => b z.proj z.2))
    (hrow : ∀ (p : nativeTubeSourceOpen K) (v : TangentSpace sourceModel p),
      ‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback K b p v = β p.1.1 (nativeTubeSourceDerivativeEquiv K p v).1) :
    ∃ B : (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ,
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle I₃ UnitS3 => B z.proj z.2) ∧
      (∀ (p : Complement K) (v : TangentSpace I₃ p),
        B p.val (mfderiv I₃ I₃ (Subtype.val : Complement K → UnitS3) p v) = b p v) ∧
      ∀ (p : Source), ‖p.2‖ < δ → ∀ v : TangentSpace sourceModel p,
        B (tubeMap K p) (mfderiv sourceModel I₃ (tubeMap K) p v) = β p.1 v.1 := by
  classical
  let j := fun q : UnitS3 => if h : q ∈ complementOpen K then
    (⟨q,h⟩ : Complement K) else chosenPoint K
  have hj (p : Complement K) : j p.val = p := by simp [j, p.property]
  have hjS : ContMDiffOn I₃ I₃ ∞ j (complementOpen K) := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff (complementOpen K) _ _).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(complementOpen K).isOpen.mem_nhds hq] with x hx
    exact congrArg Subtype.val (hj ⟨x,hx⟩)
  let L (q : UnitS3) := (b (j q)).comp (mfderiv I₃ I₃ j q)
  have hL (p : Complement K) (v : TangentSpace I₃ p) :
      L p.val (mfderiv I₃ I₃ (Subtype.val : Complement K → UnitS3) p v) = b p v := by
    have h1 := (hjS.contMDiffAt ((complementOpen K).isOpen.mem_nhds p.property)).mdifferentiableAt
      (by simp)
    have h2 := (contMDiff_subtype_val (I := I₃) (U := complementOpen K) (n := ∞) p).mdifferentiableAt
      (by simp)
    have he : j ∘ (Subtype.val : Complement K → UnitS3) = id := funext hj
    change b ((j ∘ (Subtype.val : Complement K → UnitS3)) p)
      (mfderiv I₃ I₃ j p.val (mfderiv I₃ I₃ (Subtype.val : Complement K → UnitS3) p v)) = _
    rw [← mfderiv_comp_apply p h1 h2 v, he, mfderiv_id]
    rfl
  let φ := (tubularHomeomorph K).symm
  let ell : UnitS3 → Circle := Prod.fst ∘ φ
  have hell : ContMDiffOn I₃ I₁ ∞ ell (tubeImageOpen K) :=
    contMDiff_fst.comp_contMDiffOn (tubularHomeomorph_contMDiffOn_symm K)
  let R (q : UnitS3) := (β (ell q)).comp (mfderiv I₃ I₁ ell q)
  have hR (p : Source) (hp : ‖p.2‖ < tubeRadius K) (v : TangentSpace sourceModel p) :
      R (tubeMap K p) (mfderiv sourceModel I₃ (tubeMap K) p v) = β p.1 v.1 := by
    have hx : tubeMap K p ∈ tubeImageOpen K := ⟨p,hp,rfl⟩
    have h1 := (hell.contMDiffAt ((tubeImageOpen K).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 := (tubeMap_contMDiff K p).mdifferentiableAt (by simp)
    have he : ell ∘ tubeMap K =ᶠ[𝓝 p] Prod.fst := by
      filter_upwards [(tubeDomainOpen K).isOpen.mem_nhds hp] with x hx
      exact congrArg Prod.fst ((tubularHomeomorph K).left_inv hx)
    have hd := he.mfderiv_eq (I := sourceModel) (I' := I₁)
    change β ((ell ∘ tubeMap K) p)
      (mfderiv I₃ I₁ ell (tubeMap K p) (mfderiv sourceModel I₃ (tubeMap K) p v)) = _
    rw [← mfderiv_comp_apply p h1 h2 v, hd, mfderiv_fst, he.self_of_nhds]
    rfl
  let B (q : UnitS3) := if q ∈ complementOpen K then L q else R q
  have hB (p : Complement K) (v : TangentSpace I₃ p) :
      B p.val (mfderiv I₃ I₃ (Subtype.val : Complement K → UnitS3) p v) = b p v := by
    rw [show B p.val = L p.val from ite_eq_left p.property]
    exact hL p v
  have hTube (p : Source) (hp : ‖p.2‖ < δ) (v : TangentSpace sourceModel p) :
      B (tubeMap K p) (mfderiv sourceModel I₃ (tubeMap K) p v) = β p.1 v.1 := by
    by_cases h : tubeMap K p ∈ complementOpen K
    · have hn : p.2 ≠ 0 := by
        intro hn
        apply h
        exact ⟨p.1, (tubeMap_zero K p.1).symm.trans
          (congrArg (tubeMap K) (Prod.ext rfl hn.symm))⟩
      let x : nativeTubeSourceOpen K := ⟨p, hp.trans hlt, hn⟩
      obtain ⟨u, hu⟩ := (nativeTubeSourceDerivativeEquiv K x).surjective v
      have h1 := (contMDiff_subtype_val (I := I₃) (U := complementOpen K) (n := ∞)
        (nativeTubeParam K x)).mdifferentiableAt (by simp)
      have h2 := (nativeTubeParam_contMDiff K x).mdifferentiableAt (by simp)
      have h3 := (tubeMap_contMDiff K p).mdifferentiableAt (by simp)
      have h4 := (contMDiff_subtype_val (I := sourceModel) (U := nativeTubeSourceOpen K) (n := ∞)
        x).mdifferentiableAt (by simp)
      have hpush := (mfderiv_comp_apply x h1 h2 u).symm.trans (mfderiv_comp_apply x h3 h4 u)
      have hh := (hB (nativeTubeParam K x) (mfderiv sourceModel I₃ (nativeTubeParam K) x u)).trans
        (hrow x u hp.le)
      rw [hpush] at hh
      rw [← hu]
      exact hh
    · rw [show B (tubeMap K p) = R (tubeMap K p) from ite_eq_right h]
      exact hR p (hp.trans hlt) v
  refine ⟨B, ?_, hB, hTube⟩
  intro z
  let pr : TangentBundle I₃ UnitS3 → UnitS3 := Bundle.TotalSpace.proj
  have hc : Continuous pr := FiberBundle.continuous_proj _ _
  by_cases h : z.proj ∈ complementOpen K
  · have ho := (complementOpen K).isOpen
    have hT : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap I₃ I₃ j)
        (pr ⁻¹' (complementOpen K : Set UnitS3)) := by
      apply (hjS.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
      intro w hw
      exact (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hw)
        ((hjS.contMDiffAt (ho.mem_nhds hw)).mdifferentiableAt (by simp))).symm
    have hn : pr ⁻¹' (complementOpen K : Set UnitS3) ∈ 𝓝 z := (ho.preimage hc).mem_nhds h
    apply ((hb _).comp z (hT.contMDiffAt hn)).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    rw [show B w.proj = L w.proj from ite_eq_left hw]
    rfl
  · have hk : z.proj ∈ range K := not_not.mp h
    have ht := knotImage_subset_tubeImage K hk
    have ho := (tubeImageOpen K).isOpen
    have hT : ContMDiffOn (𝓡 3).tangent (𝓡 1).tangent ∞ (tangentMap I₃ I₁ ell)
        (pr ⁻¹' (tubeImageOpen K : Set UnitS3)) := by
      apply (hell.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
      intro w hw
      exact (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hw)
        ((hell.contMDiffAt (ho.mem_nhds hw)).mdifferentiableAt (by simp))).symm
    have hn : pr ⁻¹' (tubeImageOpen K : Set UnitS3) ∈ 𝓝 z := (ho.preimage hc).mem_nhds ht
    have hz : (φ z.proj).2 = 0 := by
      obtain ⟨s, hs⟩ := hk
      rw [← hs, ← tubeMap_zero K s]
      exact congrArg Prod.snd ((tubularHomeomorph K).left_inv
        (show (s,0) ∈ tubeDomainOpen K from by
          change ‖(0 : Model 2)‖ < tubeRadius K
          simpa using tubeRadius_pos K))
    have hcφ : ContinuousAt (fun w : TangentBundle I₃ UnitS3 => ‖(φ w.proj).2‖) z :=
      ((φ.continuousAt ht).comp hc.continuousAt).snd.norm
    have hn' : ∀ᶠ w in 𝓝 z, ‖(φ w.proj).2‖ < δ :=
      hcφ.eventually (gt_mem_nhds (by change ‖(φ z.proj).2‖ < δ; rw [hz,norm_zero]; exact hδ))
    apply ((hβ _).comp z (hT.contMDiffAt hn)).congr_of_eventuallyEq
    filter_upwards [hn, hn'] with w hw hw'
    have heq : B w.proj = R w.proj := by
      have he : tubeMap K (φ w.proj) = w.proj := (tubularHomeomorph K).right_inv hw
      suffices B (tubeMap K (φ w.proj)) = R (tubeMap K (φ w.proj)) by rwa [he] at this
      apply ContinuousLinearMap.ext
      intro v
      have hd := tubeMap_isLocalDiffeomorphOn_closed K ⟨φ w.proj, (show ‖(φ w.proj).2‖ < δ from hw').trans hlt |>.le⟩
      obtain ⟨u, rfl⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (hTube _ hw' u).trans (hR _ (hw'.trans hlt) u).symm
    rw [heq]
    rfl

open private outer_boundary_open inner_boundary_open outer_seam_end inner_seam_end from
  KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open private outer_positive_in_seam inner_positive_in_seam seam_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private def seam4 {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    UnitS3 × Completion.SeamTime d → Completion.Ambient d :=
  if e then Completion.outerSeam d else Completion.innerSeam d

private def closedEnd {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    Set (Completion.Ambient d) :=
  range (fun z : UnitS3 × Completion.EndTime => seam4 d e (z.1, seamClock d z.2))

private theorem closedEnd_closed {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    IsClosed (closedEnd d e) := by
  let ι : UnitS3 → Completion.AmbientBoundary d :=
    if e then Completion.outerBoundary d else Completion.innerBoundary d
  have hi : Continuous ι := by
    cases e
    · exact (inner_boundary_open d).continuous
    · exact (outer_boundary_open d).continuous
  have hL : IsClosed (range ι) := (isCompact_range hi).isClosed
  have he (p : UnitS3) (t : Completion.EndTime) :
      seam4 d e (p, seamClock d t) = Completion.ambientEnd d (ι p, t) := by
    cases e
    · exact inner_seam_end d _ t
    · exact outer_seam_end d _ t
  have hset : closedEnd d e = Completion.ambientEnd d '' (range ι ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨⟨p,t⟩, rfl⟩
      exact ⟨(ι p, t), ⟨⟨p, rfl⟩, mem_univ _⟩, (he p t).symm⟩
    · rintro ⟨⟨b,t⟩, ⟨⟨p,hp⟩,_⟩, rfl⟩
      change ι p = b at hp
      subst b
      exact ⟨(p,t), he p t⟩
  rw [hset]
  have hc := CompletionAttachTopology.attach_quotient_closed (GlobalBlowup d)
    (Completion.AmbientBoundary d) ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))
    _ (isClosedMap_inr _ (hL.prod (isClosed_univ : IsClosed (univ : Set Completion.EndTime))))
  rw [Set.image_image] at hc
  exact hc

private theorem spatial_projection {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    ∃ P : Completion.Ambient d → UnitS3,
      ContMDiffOn IA I₃ ∞ P (range (seam4 d e)) ∧
      ∀ z, P (seam4 d e z) = z.1 := by
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let : Nonempty (UnitS3 × Completion.SeamTime d) := ⟨(K 1, seamClock d Completion.endTimeZero)⟩
  let f := seam4 d e
  have ho : IsOpenEmbedding f := by
    cases e
    · exact G.innerSeam_openEmbedding
    · exact G.outerSeam_openEmbedding
  have hi : IsImmersion Completion.ambientEndModel IA ∞ f := by
    cases e
    · exact G.innerSeam_immersion
    · exact G.outerSeam_immersion
  let j := ho.toOpenPartialHomeomorph f
  refine ⟨Prod.fst ∘ j.symm, ?_, ?_⟩
  · intro q hq
    have h : q ∈ j.target := by simpa [j,f] using hq
    have hg : f ∘ j.symm =ᶠ[𝓝 q] id := by
      filter_upwards [j.open_target.mem_nhds h] with w hw
      exact j.right_inv hw
    have hs : ContMDiffAt IA Completion.ambientEndModel ∞ j.symm q :=
      (ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersionAt (j.symm q))).2
        ⟨j.continuousAt_symm h, contMDiffAt_id.congr_of_eventuallyEq hg⟩
    exact (contMDiffAt_fst.comp q hs).contMDiffWithinAt
  · intro z
    exact congrArg Prod.fst (j.left_inv (show z ∈ j.source from mem_univ _))

private theorem spatial_invertible {K : Representative} (x : Complement K) :
    (mfderiv I₃ I₃ (Subtype.val : Complement K → UnitS3) x).IsInvertible := by
  let inc : Complement K → UnitS3 := Subtype.val
  have hImm : IsImmersionAtOfComplement PUnit.{1} I₃ I₃ ∞ inc x :=
    IsImmersionAtOfComplement.of_opens (complementOpen K) x
  let L : Model 3 →L[ℝ] Model 3 := mfderiv I₃ I₃ inc x
  have hInj : Function.Injective L.toLinearMap := hImm.mfderiv_injective (by simp)
  have hSurj := LinearMap.injective_iff_surjective.mp hInj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Extend the two full spatial forms through the actual disjoint seams. -/
theorem extend_spatial_forms_to_both_whole_ends {K : Representative} (d : ImmersedDisk K)
    (B : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
    (hB : ∀ e, ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I₃ UnitS3 => B e z.proj z.2)) :
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    ∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p),
        A (ASDGeometry.openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
            B e p.1 v.1) ∧
      ∀ e (p : Source) (t : Completion.EndTime),
        let z := (p, seamClock d t)
        ∀ v : TangentSpace IT z,
          A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
            B e (tubeMap (ASDGeometry.endKnot (K := K) e) p)
              (mfderiv sourceModel I₃ (tubeMap (ASDGeometry.endKnot (K := K) e)) p v.1) := by
  classical
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := G.ambientSecondCountable
  let : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  let : SigmaCompactSpace (Completion.Ambient d) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : ParacompactSpace (Completion.Ambient d) := paracompact_of_locallyCompact_sigmaCompact
  let : NormalSpace (Completion.Ambient d) := NormalSpace.of_paracompactSpace_r1Space
  let U := fun e => range (seam4 d e)
  let V := U true ∪ U false
  have hU (e : Bool) : IsOpen (U e) := by
    cases e
    · exact G.innerSeam_openEmbedding.isOpen_range
    · exact G.outerSeam_openEmbedding.isOpen_range
  have hdis : Disjoint (U true) (U false) := seam_ranges_disjoint d
  have hsub (e : Bool) : closedEnd d e ⊆ U e := by
    rintro _ ⟨⟨x,t⟩,rfl⟩
    exact ⟨(x,seamClock d t),rfl⟩
  have hsub' := Set.union_subset_union (hsub true) (hsub false)
  obtain ⟨χ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IA (n := ⊤)
    ((hU true).union (hU false)).isClosed_compl
    ((closedEnd_closed d true).union (closedEnd_closed d false))
    (Set.disjoint_left.mpr (fun _ hx hy => hx (hsub' hy)))
  choose P hP hleft using spatial_projection d
  let A₀ := fun e q => (B e (P e q)).comp (mfderiv IA I₃ (P e) q)
  let A (q : Completion.Ambient d) : TangentSpace IA q →L[ℝ] ℝ :=
    χ q • (if q ∈ U true then A₀ true q else if q ∈ U false then A₀ false q else 0)
  have hloc (e : Bool) (q : Completion.Ambient d) (hq : q ∈ U e) :
      A q = χ q • A₀ e q := by
    cases e
    · have hn : q ∉ U true := fun h => Set.disjoint_left.mp hdis h hq
      simp [A,hn,hq]
    · simp [A,hq]
  have heq (e : Bool) (q : Completion.Ambient d) (hq : q ∈ closedEnd d e) :
      A q = A₀ e q := by
    have hu : ∀ i : Bool, closedEnd d i ⊆ closedEnd d true ∪ closedEnd d false := by
      intro i
      cases i
      · exact subset_union_right
      · exact subset_union_left
    have h : χ q = 1 := (hone.filter_mono (nhds_le_nhdsSet (hu e hq))).self_of_nhds
    rw [hloc e q (hsub e hq),h,one_smul]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro z
    let pr : TangentBundle IA (Completion.Ambient d) → Completion.Ambient d := Bundle.TotalSpace.proj
    have hp : Continuous pr := FiberBundle.continuous_proj _ _
    have hpc : ContMDiff (𝓡 4).tangent IA ∞ pr := contMDiff_proj (TangentSpace IA)
    by_cases h : z.proj ∈ V
    · have help (e : Bool) (hz : z.proj ∈ U e) :
          ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
            (fun w : TangentBundle IA (Completion.Ambient d) => A w.proj w.2) z := by
        have ht : ContMDiffOn (𝓡 4).tangent (𝓡 3).tangent ∞ (tangentMap IA I₃ (P e))
            (pr ⁻¹' U e) := by
          apply ((hP e).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
            (hU e).uniqueMDiffOn).congr
          intro w hw
          have hx : w.proj ∈ U e := hw
          exact (tangentMapWithin_eq_tangentMap ((hU e).uniqueMDiffOn _ hx)
            (((hP e).contMDiffAt ((hU e).mem_nhds hx)).mdifferentiableAt (by simp))).symm
        have hn : pr ⁻¹' U e ∈ 𝓝 z := ((hU e).preimage hp).mem_nhds hz
        have hsm := (hB e (tangentMap IA I₃ (P e) z)).comp z (ht.contMDiffAt hn)
        apply ((χ.contMDiff.comp hpc).contMDiffAt.mul hsm).congr_of_eventuallyEq
        filter_upwards [hn] with w hw
        rw [hloc e w.proj hw]
        rfl
      exact h.elim (help true) (help false)
    · have hz : ∀ᶠ x in 𝓝 z.proj, χ x = 0 := hzero.filter_mono (nhds_le_nhdsSet h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(hp.tendsto z).eventually hz] with w hw
      change χ w.proj = 0 at hw
      simp [A,hw]
  · intro e p v
    let f := ASDGeometry.openEndMap (d := d) e
    have hin (z : UnitS3 × Completion.PositiveTime) :
        seam4 d e (z.1, seamClock d (Completion.positiveTimeToEndTime z.2)) = f z := by
      cases e
      · exact inner_positive_in_seam d z
      · exact outer_positive_in_seam d z
    have hm : f p ∈ closedEnd d e := ⟨(p.1,Completion.positiveTimeToEndTime p.2),hin p⟩
    have he : P e ∘ f = Prod.fst := by
      funext z
      change P e (f z) = z.1
      rw [← hin z,hleft]
    have hf : IsImmersion Completion.ambientEndModel IA ∞ f := by
      cases e
      · exact G.innerOpenEnd_immersion
      · exact G.outerOpenEnd_immersion
    have h1 := ((hP e).contMDiffAt ((hU e).mem_nhds (hsub e hm))).mdifferentiableAt (by simp)
    have h2 := (hf.contMDiff p).mdifferentiableAt (by simp)
    rw [heq e _ hm]
    change B e ((P e ∘ f) p) (mfderiv IA I₃ (P e) (f p)
      (mfderiv Completion.ambientEndModel IA f p v)) = _
    rw [← mfderiv_comp_apply p h1 h2 v, he, mfderiv_fst]
    rfl
  · intro e p t z v
    let k := ASDGeometry.endKnot (K := K) e
    let f := actualSeamTubeMap d e
    have hm : f z ∈ closedEnd d e := ⟨(tubeMap k p,t),rfl⟩
    have he : P e ∘ f = tubeMap k ∘ Prod.fst := by
      funext y
      exact hleft e (tubeMap k y.1,y.2)
    have hseam : IsImmersion Completion.ambientEndModel IA ∞ (seam4 d e) := by
      cases e
      · exact G.innerSeam_immersion
      · exact G.outerSeam_immersion
    have hf : ContMDiff IT IA ∞ f :=
      hseam.contMDiff.comp ((tubeMap_contMDiff k).prodMap contMDiff_id)
    have h1 := ((hP e).contMDiffAt ((hU e).mem_nhds (hsub e hm))).mdifferentiableAt (by simp)
    have h2 := (hf z).mdifferentiableAt (by simp)
    have h3 := (tubeMap_contMDiff k p).mdifferentiableAt (by simp)
    rw [heq e _ hm]
    change B e ((P e ∘ f) z) (mfderiv IA I₃ (P e) (f z) (mfderiv IT IA f z v)) = _
    rw [← mfderiv_comp_apply z h1 h2 v, he, mfderiv_comp_apply z h3 mdifferentiableAt_fst v,
      mfderiv_fst]
    rfl

theorem the_same_signed_baseline_has_one_smooth_ambient_extension_matching_both_entire_ends :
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
        ∃ (δ : ℝ) (χ : ℝ → ℝ)
          (η bEnd : ∀ e : Bool, (p : Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (F : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => η e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (η e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => F e u.proj u.2) ∧
            (∀ (p : Complement k) (v : TangentSpace I₃ p),
              F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < δ → ∀ v : TangentSpace sourceModel p,
              F e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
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
            (∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p),
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                    F e p.1 v.1) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime)
                  (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                  (v : TangentSpace Completion.ambientEndModel p),
                let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
                let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
                    - x.val * η e q w = ((bd e).val q w 0 0).im) ∧
              ∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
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
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ,
      ⟨δ, χ, hδ, hlt, hχ, h1, h0, h3⟩, hD⟩ :=
    the_same_signed_flux_and_baseline_have_their_actual_oriented_native_end_correction.{u}
      m hm x hx ν ell hν hc
  choose η bEnd hη hbEnd hvan hB hrow using h3
  have hsmall (e : Bool) : δ < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
    have hr := ((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius _)).trans
      (outerRadius_lt_tubeRadius _)
    exact (show δ < r e by linarith [hlt e]).trans hr
  choose F hF hres hTube using fun e => extend_the_actual_spatial_end_across_its_knot
    (ASDGeometry.endKnot (K := K) e) δ hδ (hsmall e) (β e) (hβ e).1
    (bEnd e) (hbEnd e) (fun p v hp => (hrow e p v).2 hp)
  refine ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,?_,?_⟩
  · intro e
    exact ⟨hη e,hbEnd e,hvan e,hB e,hrow e,hF e,hres e,hTube e⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b,hb,hRim,hOff,hFlux,hCollar,hRaw⟩ := hD d
  obtain ⟨A,hA,hfull,hseam⟩ := extend_spatial_forms_to_both_whole_ends d F hF
  refine ⟨b,hb,hRim,hOff,hFlux,⟨A,hA,hfull,?_,?_⟩,hCollar,hRaw⟩
  · intro e p hp v q w
    have hi : mfderiv I₃ I₃
        (Subtype.val : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3) q w = v.1 :=
      ((spatial_invertible q).inverse_apply_eq.mp rfl).symm
    have he := hres e q w
    rw [hi] at he
    rw [hfull]
    exact (congrArg (fun a : ℝ => a - x.val * η e q w) he).trans (hB e q w)
  · intro e p t hp z v
    exact (hseam e p t v).trans ((hTube e p hp v.1).trans
      (hRim e (p.1,t) (v.1.1,v.2)).symm)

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
        ∃ (δ : ℝ) (χ : ℝ → ℝ)
          (η bEnd : ∀ e : Bool, (p : Complement (ASDGeometry.endKnot (K := K) e)) →
            TangentSpace I₃ p →L[ℝ] ℝ)
          (F : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
          0 < δ ∧ (∀ e, 2 * δ < r e) ∧ ContDiff ℝ ∞ χ ∧
          (∀ t, 0 ≤ t → t ≤ δ → χ t = 1) ∧ (∀ t, 2 * δ ≤ t → χ t = 0) ∧
          (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => η e u.proj u.2) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ (Complement k) => bEnd e u.proj u.2) ∧
            (∀ p, p ∉ puncturedTube k → η e p = 0) ∧
            (∀ p v, bEnd e p v - x.val * η e p v = ((bd e).val p v 0 0).im) ∧
            (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
              let w := nativeTubeSourceDerivativeEquiv k p v
              nativeTubeOneFormPullback k (η e) p v = χ ‖p.1.2‖ * sourceAngularForm (p : Source) w ∧
              (‖p.1.2‖ ≤ δ → nativeTubeOneFormPullback k (bEnd e) p v = β e p.1.1 w.1)) ∧
            ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
              (fun u : TangentBundle I₃ UnitS3 => F e u.proj u.2) ∧
            (∀ (p : Complement k) (v : TangentSpace I₃ p),
              F e p.val (mfderiv I₃ I₃ (Subtype.val : Complement k → UnitS3) p v) = bEnd e p v) ∧
            ∀ (p : Source), ‖p.2‖ < δ → ∀ v : TangentSpace sourceModel p,
              F e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) ∧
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
            (∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
              ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p),
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
                    F e p.1 v.1) ∧
              (∀ e (p : UnitS3 × Completion.PositiveTime)
                  (hp : ASDGeometry.openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
                  (v : TangentSpace Completion.ambientEndModel p),
                let q := ASDGeometry.endBoundaryPoint (G₀ d) e p hp
                let w := ASDGeometry.endSpatialVector (G₀ d) e p hp v
                A (ASDGeometry.openEndMap (d := d) e p)
                  (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v)
                    - x.val * η e q w = ((bd e).val q w 0 0).im) ∧
              ∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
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
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := the_same_signed_baseline_has_one_smooth_ambient_extension_matching_both_entire_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
