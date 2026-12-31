import KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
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
open KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
local notation "I₃" => 𝓡 3
local notation "I₁" => 𝓡 1

namespace KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods

universe u

open private seam4 closedEnd closedEnd_closed from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
open private endDisk endDisk_closed from
  KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
open private seamTubeChart seamTubeChart_eq seamTubeChart_mem_source from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes
open private outer_seam_end inner_seam_end from
  KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open private core_eq_end_iff outer_positive_in_seam inner_positive_in_seam seam_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private theorem off_seam_misses_ends {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (s : Completion.Surface d) (hs : s ∉ CompletionNormalMetricSeam.seamDomain d) :
    Completion.surfaceMap d s ∉ closedEnd d e := by
  rcases (CompletionSeamTopology.completion_chart_cover d).2 s with ⟨p,hp,rfl⟩ | h
  · rintro ⟨⟨x,t⟩,he⟩
    let ι : UnitS3 → Completion.AmbientBoundary d :=
      if e then Completion.outerBoundary d else Completion.innerBoundary d
    have he' : seam4 d e (x, seamClock d t) = Completion.ambientEnd d (ι x, t) := by
      cases e
      · exact inner_seam_end d _ t
      · exact outer_seam_end d _ t
    have hk : Completion.ambientCore d (globalProperTransform d p) =
        Completion.ambientEnd d (ι x, t) := he.symm.trans he'
    have hval := ((core_eq_end_iff (Completion.AmbientBoundary d)
      (globalProperTransform d p) (ι x,t)).mp hk).1
    apply hp
    change p ∈ (𝓡∂ 2).boundary (PuncturedSource d)
    rw [← globalProperTransform_boundary_preimage d]
    change globalProperTransform d p ∈ Completion.AmbientBoundary d
    rw [hval]
    exact (ι x).property
  · exact (hs h).elim

private theorem same_seam_time {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (z : Source × Completion.SeamTime d)
    (hz : actualSeamTubeMap d e z ∈ closedEnd d true ∪ closedEnd d false) :
    0 ≤ z.2.val := by
  have he : ∃ i, actualSeamTubeMap d e z ∈ closedEnd d i :=
    hz.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨i, ⟨x,t⟩, h⟩ := he
  let y := tubeMap (ASDGeometry.endKnot (K := K) e) z.1
  change seam4 d i (x, seamClock d t) = seam4 d e (y,z.2) at h
  have hi : i = e := by
    by_contra hne
    have hd : Disjoint (range (seam4 d i)) (range (seam4 d e)) := by
      cases i <;> cases e
      · exact (hne rfl).elim
      · exact (seam_ranges_disjoint d).symm
      · exact seam_ranges_disjoint d
      · exact (hne rfl).elim
    exact Set.disjoint_left.mp hd ⟨_,h⟩ ⟨_,rfl⟩
  subst i
  have hin : Injective (seam4 d e) := by
    cases e
    · exact (G₀ d).innerSeam_openEmbedding.injective
    · exact (G₀ d).outerSeam_openEmbedding.injective
  have ht : seamClock d t = z.2 := congrArg Prod.snd (hin h)
  rw [← ht]
  exact t.property

private def innerImage {K : Representative} (d : ImmersedDisk K) (δ : ℝ) (e : Bool) :=
  actualSeamTubeMap d e '' {z : Source × Completion.SeamTime d | ‖z.1.2‖ < δ}

private theorem inner_open {K : Representative} (d : ImmersedDisk K) (δ : ℝ) (e : Bool)
    (hr : δ < tubeRadius (ASDGeometry.endKnot (K := K) e)) :
    IsOpen (innerImage d δ e) := by
  let := (G₀ d).ambientCharts
  let E := seamTubeChart d e
  have hO : IsOpen {z : Source × Completion.SeamTime d | ‖z.1.2‖ < δ} :=
    isOpen_lt continuous_fst.snd.norm continuous_const
  unfold innerImage
  rw [← seamTubeChart_eq d e]
  exact E.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO
    (fun z hz => seamTubeChart_mem_source d e z (lt_trans hz hr))

private theorem uniform_inward_width {K : Representative} (d : ImmersedDisk K) (δ : ℝ) (e : Bool)
    (V : Set (Completion.Ambient d)) (ho : IsOpen V) (hc : endDisk d e (δ/2) ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Source × Completion.SeamTime d,
      ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val → actualSeamTubeMap d e z ∈ V := by
  let t₀ := seamClock d Completion.endTimeZero
  have hf : Continuous (actualSeamTubeMap d e) := by
    have hs : Continuous (seam4 d e) := by
      cases e
      · exact (G₀ d).innerSeam_openEmbedding.continuous
      · exact (G₀ d).outerSeam_openEmbedding.continuous
    exact hs.comp (((tubeMap_contMDiff (ASDGeometry.endKnot (K := K) e)).continuous.comp
      continuous_fst).prodMk continuous_snd)
  have hh : closedRadialDomain (δ/2) ×ˢ ({t₀} : Set (Completion.SeamTime d)) ⊆
      actualSeamTubeMap d e ⁻¹' V := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = t₀ at ht
    subst t
    exact hc ⟨(p,Completion.endTimeZero),⟨hp,mem_univ _⟩,rfl⟩
  obtain ⟨U,T,_,ht,hu,ht₀,hs⟩ := generalized_tube_lemma
    (KnotExterior.closedRadialDomain_isCompact (δ/2)) isCompact_singleton (ho.preimage hf) hh
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds (ht₀ (mem_singleton t₀)))
  refine ⟨ε,hε,?_⟩
  rintro ⟨p,t⟩ hp htime
  change -ε < t.val at htime
  by_cases ht' : 0 ≤ t.val
  · let t' : Completion.EndTime := ⟨t.val,ht'⟩
    have heq : seamClock d t' = t := Subtype.ext rfl
    exact hc ⟨(p,t'),⟨hp,mem_univ _⟩,congrArg (fun u => actualSeamTubeMap d e (p,u)) heq⟩
  · have hmem : t ∈ T := by
      apply he
      change dist (t.val : ℝ) 0 < ε
      rw [Real.dist_eq,sub_zero,abs_of_neg (lt_of_not_ge ht')]
      linarith
    exact hs (show (p,t) ∈ U ×ˢ T from ⟨hu hp,hmem⟩)

private theorem horizontal_extension {K : Representative} (d : ImmersedDisk K)
    (δ : ℝ) (hδ : 0 < δ) (hr : ∀ e, δ < tubeRadius (ASDGeometry.endKnot (K := K) e)) :
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ∀ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
        ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) →
        (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
          let z := (p, seamClock d t)
          ∀ v : TangentSpace IT z,
            A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
              b (seam d e (p.1, seamClock d t))
                (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) →
        ∀ L : Set (Completion.Surface d), IsClosed L → L ⊆ CompletionNormalMetricSeam.seamDomain d →
              ∃ (A' : (q : Completion.Ambient d) → TangentSpace IA q →L[ℝ] ℝ)
                  (V : Bool → Set (Completion.Ambient d))
                  (P : Bool → Completion.Ambient d → Completion.Surface d)
                  (W : Set (Completion.Ambient d)) (ε : ℝ),
                ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) ∧
                (∀ e (p : UnitS3 × Completion.PositiveTime),
                  A' (ASDGeometry.openEndMap (d := d) e p) = A (ASDGeometry.openEndMap (d := d) e p)) ∧
                IsOpen W ∧ Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ ⊆ W ∧
                (∀ q ∈ W, A' q = 0) ∧
                0 < ε ∧ ε < globalCollarWidth d ∧
                Completion.surfaceMap d '' L ⊆ V true ∪ V false ∧ Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2))) ∧
                  ∀ z : Circle × Completion.SeamTime d, seam d e z ∈ L →
                    Completion.surfaceMap d (seam d e z) ∈ V e ∧
                    P e (Completion.surfaceMap d (seam d e z)) = seam d e z := by
  classical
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
  intro b hb A hA hrow L hL hsubL
  obtain ⟨U,P,B,hU,hdis,hB,hP⟩ :=
    the_actual_completed_seam_tube_pulls_back_the_same_surface_covector d b hb
  let D := closedEnd d true ∪ closedEnd d false
  let C := endDisk d true (δ/2) ∪ endDisk d false (δ/2)
  let H := Completion.surfaceMap d '' L
  let Z := Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ
  let O := innerImage d δ true ∪ innerImage d δ false
  have hcD : IsClosed D := (closedEnd_closed d true).union (closedEnd_closed d false)
  have hcC : IsClosed C := (endDisk_closed d true _).union (endDisk_closed d false _)
  have hemb := CompletionSurfaceTopology.completion_surface_closed_embedding d
  have hcH : IsClosed H := hemb.isClosedMap _ hL
  have hcZ : IsClosed Z := hemb.isClosedMap _ (CompletionNormalMetricSeam.seamDomain_open d).isClosed_compl
  have ho : IsOpen O := (inner_open d δ true (hr true)).union (inner_open d δ false (hr false))
  have hCD : C ⊆ D := by
    have h (e : Bool) : endDisk d e (δ/2) ⊆ closedEnd d e := by
      rintro _ ⟨⟨p,t⟩,_,rfl⟩
      exact ⟨(tubeMap (ASDGeometry.endKnot (K := K) e) p,t),rfl⟩
    exact Set.union_subset_union (h true) (h false)
  have hCO : C ⊆ O := by
    have h (e : Bool) : endDisk d e (δ/2) ⊆ innerImage d δ e := by
      rintro _ ⟨⟨p,t⟩,⟨hp,_⟩,rfl⟩
      change ‖p.2‖ ≤ δ/2 at hp
      exact ⟨(p,seamClock d t),hp.trans_lt (half_lt_self hδ),rfl⟩
    exact Set.union_subset_union (h true) (h false)
  have hHO : H ⊆ O := by
    have h (e : Bool) (z : Circle × Completion.SeamTime d) :
        Completion.surfaceMap d (seam d e z) ∈ innerImage d δ e := by
      refine ⟨((z.1,0),z.2),?_,CompletionNormalMetricSeam.seamDiskMap_zero d e z⟩
      change ‖(0 : Model 2)‖ < δ
      simpa using hδ
    rintro _ ⟨s,hs,rfl⟩
    rcases hsubL hs with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact Or.inl (h true z)
    · exact Or.inr (h false z)
  have hZD : Disjoint Z (D ∪ H) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ (h | ⟨t,ht,he⟩)
    · exact h.elim (off_seam_misses_ends d true s hs) (off_seam_misses_ends d false s hs)
    · exact hs (hemb.injective he ▸ hsubL ht)
  obtain ⟨μ,hμ0,hμ1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IA (n := ⊤)
    hcZ (hcD.union hcH) hZD
  obtain ⟨blend,hBlend0,hBlend1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IA (n := ⊤)
    ho.isClosed_compl (hcC.union hcH)
    (Set.disjoint_left.mpr (fun _ hx hy => hx (hy.elim (fun t => hCO t) (fun t => hHO t))))
  have hOU (e : Bool) : innerImage d δ e ⊆ U e := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((hP e).2.2 z (lt_trans hz (hr e))).1
  have hB_eq (q : Completion.Ambient d) (hq : q ∈ D) (hoq : q ∈ O) : B q = A q := by
    have h : ∃ e, q ∈ innerImage d δ e :=
      hoq.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    obtain ⟨e,⟨p,t⟩,hz,rfl⟩ := h
    change ‖p.2‖ < δ at hz
    let t' : Completion.EndTime := ⟨t.val, same_seam_time d e (p,t) hq⟩
    have ht : seamClock d t' = t := Subtype.ext rfl
    let z := (p,seamClock d t')
    have hsame : B (actualSeamTubeMap d e z) = A (actualSeamTubeMap d e z) := by
      have hloc : IsLocalDiffeomorphAt IT IA ∞ (actualSeamTubeMap d e) z := by
        rw [← seamTubeChart_eq d e]
        exact ⟨seamTubeChart d e,
          seamTubeChart_mem_source d e z (hz.trans (hr e)), Set.eqOn_refl _ _⟩
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨w,rfl⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (((hP e).2.2 z (hz.trans (hr e))).2.2 w).trans (hrow e p t' hz w).symm
    dsimp only [z] at hsame
    rw [ht] at hsame
    exact hsame
  let A' (q : Completion.Ambient d) : TangentSpace IA q →L[ℝ] ℝ :=
    μ q • (blend q • B q + (1 - blend q) • A q)
  have hA' : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) := by
    let pr : TangentBundle IA (Completion.Ambient d) → Completion.Ambient d := Bundle.TotalSpace.proj
    have hc : Continuous pr := FiberBundle.continuous_proj _ _
    have hpc : ContMDiff (𝓡 4).tangent IA ∞ pr := contMDiff_proj (TangentSpace IA)
    have hBlend := blend.contMDiff.comp hpc
    have hterm : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IA (Completion.Ambient d) => blend z.proj * B z.proj z.2) := by
      intro z
      by_cases h : z.proj ∈ O
      · have hm : z.proj ∈ U true ∪ U false := Set.union_subset_union (hOU true) (hOU false) h
        have hn : pr ⁻¹' (U true ∪ U false) ∈ 𝓝 z :=
          (((hU true).union (hU false)).preimage hc).mem_nhds hm
        exact hBlend.contMDiffAt.mul (hB.contMDiffAt hn)
      · have hz : ∀ᶠ q in 𝓝 z.proj, blend q = 0 := hBlend0.filter_mono (nhds_le_nhdsSet h)
        apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [(hc.tendsto z).eventually hz] with w hw
        change blend w.proj = 0 at hw
        simp [hw]
    exact (μ.contMDiff.comp hpc).mul (hterm.add (((contMDiff_const (c := (1:ℝ))).sub hBlend).mul hA))
  have heq (q : Completion.Ambient d) (hq : q ∈ D) : A' q = A q := by
    have hu : q ∈ D ∪ H := Or.inl hq
    have hμ : μ q = 1 := (hμ1.filter_mono (nhds_le_nhdsSet hu)).self_of_nhds
    dsimp only [A']
    rw [hμ,one_smul]
    by_cases h : q ∈ O
    · have hsum : blend q + (1 - blend q) = 1 := by ring
      rw [hB_eq q hq h,← add_smul, hsum, one_smul]
    · have hl : blend q = 0 := (hBlend0.filter_mono (nhds_le_nhdsSet h)).self_of_nhds
      rw [hl,zero_smul,zero_add,sub_zero,one_smul]
  let W := interior {q | μ q = 0}
  let Y := interior {q | μ q = 1} ∩ interior {q | blend q = 1}
  let V := fun e => innerImage d δ e ∩ Y
  have hY : C ∪ H ⊆ Y := by
    intro q hq
    have hq' : q ∈ D ∪ H := Set.union_subset_union hCD (Set.Subset.refl H) hq
    exact ⟨mem_interior_iff_mem_nhds.mpr (hμ1.filter_mono (nhds_le_nhdsSet hq')),
      mem_interior_iff_mem_nhds.mpr (hBlend1.filter_mono (nhds_le_nhdsSet hq))⟩
  have hV (e : Bool) : IsOpen (V e) :=
    (inner_open d δ e (hr e)).inter (isOpen_interior.inter isOpen_interior)
  have hVU (e : Bool) : V e ⊆ U e := fun _ h => hOU e h.1
  have hCV (e : Bool) : endDisk d e (δ/2) ⊆ V e := by
    have hs : endDisk d e (δ/2) ⊆ C := by
      cases e
      · exact subset_union_right
      · exact subset_union_left
    intro q hq
    refine ⟨?_, hY (Or.inl (hs hq))⟩
    obtain ⟨⟨p,t⟩,⟨hp,_⟩,rfl⟩ := hq
    change ‖p.2‖ ≤ δ/2 at hp
    exact ⟨(p,seamClock d t),hp.trans_lt (half_lt_self hδ),rfl⟩
  have hval (q : Completion.Ambient d) (hq : q ∈ Y) : A' q = B q := by
    have hμ : μ q = 1 := interior_subset (s := {p | μ p = 1}) hq.1
    have hl : blend q = 1 := interior_subset (s := {p | blend p = 1}) hq.2
    simp [A',hμ,hl]
  choose a ha ha' using fun e => uniform_inward_width d δ e (V e) (hV e) (hCV e)
  let ε := min (min (a true) (a false)) (globalCollarWidth d / 2)
  have hε : 0 < ε := lt_min (lt_min (ha true) (ha false))
    (half_pos (globalCollarWidth_properties d).1)
  have hε' : ε < globalCollarWidth d :=
    (min_le_right _ _).trans_lt (half_lt_self (globalCollarWidth_properties d).1)
  refine ⟨A',V,P,W,ε,hA',?_,isOpen_interior,?_,?_,hε,hε',?_,
    hdis.mono (hVU true) (hVU false),?_⟩
  · intro e p
    apply heq
    have h : ASDGeometry.openEndMap (d := d) e p ∈ closedEnd d e := by
      refine ⟨(p.1,Completion.positiveTimeToEndTime p.2),?_⟩
      cases e
      · exact inner_positive_in_seam d p
      · exact outer_positive_in_seam d p
    cases e
    · exact Or.inr h
    · exact Or.inl h
  · intro q hq
    exact mem_interior_iff_mem_nhds.mpr (hμ0.filter_mono (nhds_le_nhdsSet hq))
  · intro q hq
    have hμ : μ q = 0 := interior_subset (s := {p | μ p = 0}) hq
    simp [A',hμ]
  · intro q hq
    exact (hHO hq).elim (fun h => Or.inl ⟨h,hY (Or.inr hq)⟩)
      (fun h => Or.inr ⟨h,hY (Or.inr hq)⟩)
  · intro e
    refine ⟨hV e,(hP e).1.mono (hVU e),?_,?_,?_,?_⟩
    · intro q hq
      exact (hval q hq.2).trans ((hP e).2.1 q (hVU e hq))
    · intro z hz ht
      have hle : ε ≤ a e := by
        cases e
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact (min_le_left _ _).trans (min_le_left _ _)
      exact ha' e z hz ((neg_le_neg hle).trans_lt ht)
    · intro z hz hq
      rw [hval _ hq.2]
      exact ((hP e).2.2 z (hz.trans (hr e))).2
    · intro z hz
      let y : Source × Completion.SeamTime d := ((z.1,0),z.2)
      have hy : ‖y.1.2‖ < δ := by
        change ‖(0 : Model 2)‖ < δ
        simpa using hδ
      have he : actualSeamTubeMap d e y = Completion.surfaceMap d (seam d e z) :=
        CompletionNormalMetricSeam.seamDiskMap_zero d e z
      refine ⟨⟨⟨y,hy,he⟩,hY (Or.inr ⟨_,hz,rfl⟩)⟩,?_⟩
      rw [← he]
      exact ((hP e).2.2 y (hy.trans (hr e))).2.1

theorem the_same_entire_end_form_is_horizontal_on_open_tubes_and_arbitrary_closed_seam_portions :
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
              (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
              ∀ L : Set (Completion.Surface d), IsClosed L → L ⊆ CompletionNormalMetricSeam.seamDomain d →
              ∃ (A' : (q : Completion.Ambient d) → TangentSpace IA q →L[ℝ] ℝ)
                  (V : Bool → Set (Completion.Ambient d))
                  (P : Bool → Completion.Ambient d → Completion.Surface d)
                  (W : Set (Completion.Ambient d)) (ε : ℝ),
                ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) ∧
                (∀ e (p : UnitS3 × Completion.PositiveTime),
                  A' (ASDGeometry.openEndMap (d := d) e p) = A (ASDGeometry.openEndMap (d := d) e p)) ∧
                IsOpen W ∧ Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ ⊆ W ∧
                (∀ q ∈ W, A' q = 0) ∧
                0 < ε ∧ ε < globalCollarWidth d ∧
                Completion.surfaceMap d '' L ⊆ V true ∪ V false ∧ Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2))) ∧
                  ∀ z : Circle × Completion.SeamTime d, seam d e z ∈ L →
                    Completion.surfaceMap d (seam d e z) ∈ V e ∧
                    P e (Completion.surfaceMap d (seam d e z)) = seam d e z) ∧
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
  obtain ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,h3,hD⟩ :=
    the_same_signed_baseline_has_one_smooth_ambient_extension_matching_both_entire_ends.{u}
      m hm x hx ν ell hν hc
  refine ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,h3,?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b,hb,hRim,hOff,hFlux,⟨A,hA,hfull,hbd,hrow⟩,hCollar,hRaw⟩ := hD d
  refine ⟨b,hb,hRim,hOff,hFlux,⟨A,hA,hfull,hbd,hrow,?_⟩,hCollar,hRaw⟩
  have hr (e : Bool) : δ < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
    have h := ((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius _)).trans
      (outerRadius_lt_tubeRadius _)
    exact (show δ < r e by linarith [hlt e]).trans h
  exact horizontal_extension d δ hδ hr b hb A hA hrow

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
              (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
                let z := (p, seamClock d t)
                ∀ v : TangentSpace IT z,
                  A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                    b (seam d e (p.1, seamClock d t))
                      (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) ∧
              ∀ L : Set (Completion.Surface d), IsClosed L → L ⊆ CompletionNormalMetricSeam.seamDomain d →
              ∃ (A' : (q : Completion.Ambient d) → TangentSpace IA q →L[ℝ] ℝ)
                  (V : Bool → Set (Completion.Ambient d))
                  (P : Bool → Completion.Ambient d → Completion.Surface d)
                  (W : Set (Completion.Ambient d)) (ε : ℝ),
                ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) ∧
                (∀ e (p : UnitS3 × Completion.PositiveTime),
                  A' (ASDGeometry.openEndMap (d := d) e p) = A (ASDGeometry.openEndMap (d := d) e p)) ∧
                IsOpen W ∧ Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ ⊆ W ∧
                (∀ q ∈ W, A' q = 0) ∧
                0 < ε ∧ ε < globalCollarWidth d ∧
                Completion.surfaceMap d '' L ⊆ V true ∪ V false ∧ Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2))) ∧
                  ∀ z : Circle × Completion.SeamTime d, seam d e z ∈ L →
                    Completion.surfaceMap d (seam d e z) ∈ V e ∧
                    P e (Completion.surfaceMap d (seam d e z)) = seam d e z) ∧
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
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := the_same_entire_end_form_is_horizontal_on_open_tubes_and_arbitrary_closed_seam_portions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
