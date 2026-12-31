import KnotHolonomy.ProofExecution20261113.OriginalOneSeamSupportedFluxExtendsAcrossTheWholeSurface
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
open KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamProjectionFixesExactlyItsOwnSurfaceAxis

open private horizontal_extension off_seam_misses_ends uniform_inward_width from
  KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open private seam4 closedEnd closedEnd_closed from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
open private endDisk from
  KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
open private outer_positive_in_seam inner_positive_in_seam seam_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

-- The zero section of the physical tube belongs to the ambient seam with
-- the same label. This is independent of all subsequent cutoffs.
private theorem axis_in_seam {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (z : Circle × Completion.SeamTime d) :
    Completion.surfaceMap d (seam d e z) ∈ range (seam4 d e) :=
  ⟨(tubeMap (ASDGeometry.endKnot (K := K) e) (z.1,0),z.2),
    CompletionNormalMetricSeam.seamDiskMap_zero d e z⟩

private theorem axis_label {K : Representative} (d : ImmersedDisk K)
    (i e : Bool) (z : Circle × Completion.SeamTime d)
    (h : Completion.surfaceMap d (seam d i z) ∈ range (seam4 d e)) : i = e := by
  by_contra hne
  have hd : Disjoint (range (seam4 d i)) (range (seam4 d e)) := by
    cases i <;> cases e
    · exact (hne rfl).elim
    · exact (seam_ranges_disjoint d).symm
    · exact seam_ranges_disjoint d
    · exact (hne rfl).elim
  exact Set.disjoint_left.mp hd (axis_in_seam d i z) h

-- Removing the image of the nonseam locus gives a genuine converse on
-- surface points. No assertion about the two ambient ranges covering
-- arbitrary core points is needed.
private theorem matching_axis {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (s : Completion.Surface d)
    (h : Completion.surfaceMap d s ∈ range (seam4 d e))
    (hout : Completion.surfaceMap d s ∉
      Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ) :
    ∃ z, seam d e z = s := by
  have hs : s ∈ CompletionNormalMetricSeam.seamDomain d := by
    by_contra hn
    exact hout ⟨s,hn,rfl⟩
  obtain ⟨i,z,hi⟩ : ∃ i z, seam d i z = s := by
    rcases hs with ⟨z,hz⟩ | ⟨z,hz⟩
    · exact ⟨true,z,hz⟩
    · exact ⟨false,z,hz⟩
  have hie : i = e := axis_label d i e z (by rw [hi]; exact h)
  subst i
  exact ⟨z,hi⟩

/-- Choose one horizontal extension. Every surface point in either open
projection region is on its own axis, including the part with negative
seam time. The same choice works on a uniform two-sided small tube. -/
theorem the_same_seam_projection_fixes_exactly_its_own_surface_axis :
∀ {K : Representative} (d : ImmersedDisk K) (δ : ℝ), 0 < δ →
    (∀ e, δ < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ∀ τ : Completion.Surface d → ℝ,
      closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d →
      (∀ s, τ s = 0 → b s = 0) →
      ∀ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
        ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) →
        (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
          let z := (p, seamClock d t)
          ∀ v : TangentSpace IT z,
            A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
              b (seam d e (p.1, seamClock d t))
                (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) →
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
                range (Completion.surfaceMap d) ⊆ V true ∪ V false ∪ W ∧
                (∀ s ∈ closure {s | τ s ≠ 0},
                  ∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∧
                (∀ s, (∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∨
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b y = 0)) ∧
                Disjoint (V true) (V false) ∧
                (∀ e s, Completion.surfaceMap d s ∈ V e → ∃ z, seam d e z = s) ∧
                (∀ e z, Completion.surfaceMap d (seam d e z) ∈ V (!e) → False) ∧
                (∀ e z, Completion.surfaceMap d (seam d e z) ∈ V e →
                  P e (Completion.surfaceMap d (seam d e z)) = seam d e z) ∧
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
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2))) := by
  intro K d δ hδ hr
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
  intro b hb τ hsupp hzero A hA hrow
  let D := closedEnd d true ∪ closedEnd d false
  let L := closure {s | τ s ≠ 0} ∪ Completion.surfaceMap d ⁻¹' D
  let H := Completion.surfaceMap d '' L
  have hcD : IsClosed D := (closedEnd_closed d true).union (closedEnd_closed d false)
  have hemb := CompletionSurfaceTopology.completion_surface_closed_embedding d
  have hL : IsClosed L := isClosed_closure.union (hcD.preimage hemb.continuous)
  have hcH : IsClosed H := hemb.isClosedMap _ hL
  have hsubL : L ⊆ CompletionNormalMetricSeam.seamDomain d := by
    rintro s (h | h)
    · exact hsupp h
    · by_contra hn
      exact Or.elim h (off_seam_misses_ends d true s hn) (off_seam_misses_ends d false s hn)
  obtain ⟨B,V,P,_,ε₀,hB,hend,_,_,_,hε₀,_,_,hdis,hV⟩ :=
    horizontal_extension d δ hδ hr b hb A hA hrow L hL hsubL
  let T := Completion.surfaceMap d '' (CompletionNormalMetricSeam.seamDomain d)ᶜ
  have hcT : IsClosed T :=
    hemb.isClosedMap _ (CompletionNormalMetricSeam.seamDomain_open d).isClosed_compl
  let U := fun e => V e ∩ (range (seam4 d e) ∩ Tᶜ)
  have ho (e : Bool) : IsOpen (U e) := by
    apply (hV e).1.inter
    refine IsOpen.inter ?_ hcT.isOpen_compl
    cases e
    · exact G.innerSeam_openEmbedding.isOpen_range
    · exact G.outerSeam_openEmbedding.isOpen_range
  have haxis (e : Bool) (s : Completion.Surface d) (he : Completion.surfaceMap d s ∈ U e) :
      ∃ z, seam d e z = s := matching_axis d e s he.2.1 he.2.2
  have hfix (e : Bool) (s : Completion.Surface d) (he : Completion.surfaceMap d s ∈ U e) :
      P e (Completion.surfaceMap d s) = s := by
    obtain ⟨z,hi⟩ := haxis e s he
    let y : Source × Completion.SeamTime d := ((z.1,0),z.2)
    have hy : ‖y.1.2‖ < δ := by
      change ‖(0 : Model 2)‖ < δ
      simpa using hδ
    have heq : actualSeamTubeMap d e y = Completion.surfaceMap d s :=
      (CompletionNormalMetricSeam.seamDiskMap_zero d e z).trans (congrArg _ hi)
    have hh : actualSeamTubeMap d e y ∈ V e := by rw [heq]; exact he.1
    rw [← heq]
    exact ((hV e).2.2.2.2.1 y hy hh).1.trans hi
  have hcover (s : Completion.Surface d) (hs : s ∈ L) :
      ∃ e, Completion.surfaceMap d s ∈ U e ∧ P e (Completion.surfaceMap d s) = s := by
    have h (e : Bool) (z : Circle × Completion.SeamTime d) (hz : seam d e z ∈ L) :
        Completion.surfaceMap d (seam d e z) ∈ U e ∧
          P e (Completion.surfaceMap d (seam d e z)) = seam d e z := by
      obtain ⟨hu,hp⟩ := (hV e).2.2.2.2.2 z hz
      have hT : Completion.surfaceMap d (seam d e z) ∉ T := by
        rintro ⟨s,hs,he⟩
        exact hs (hemb.injective he ▸ hsubL hz)
      exact ⟨⟨hu,axis_in_seam d e z,hT⟩,hp⟩
    rcases hsubL hs with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact ⟨true,h true z hs⟩
    · exact ⟨false,h false z hs⟩
  let Z := range (Completion.surfaceMap d) \ (U true ∪ U false)
  have hcZ : IsClosed Z := hemb.isClosed_range.sdiff ((ho true).union (ho false))
  have hZD : Disjoint Z (D ∪ H) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨s,rfl⟩,hn⟩ h
    have hs : s ∈ L := by
      rcases h with h | ⟨t,ht,he⟩
      · exact Or.inr h
      · exact hemb.injective he ▸ ht
    obtain ⟨e,he,_⟩ := hcover s hs
    cases e
    · exact hn (Or.inr he)
    · exact hn (Or.inl he)
  obtain ⟨μ,hμ0,hμ1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IA (n := ⊤)
    hcZ (hcD.union hcH) hZD
  let A' (q : Completion.Ambient d) : TangentSpace IA q →L[ℝ] ℝ := μ q • B q
  have hA' : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => A' z.proj z.2) := by
    have hpc : ContMDiff (𝓡 4).tangent IA ∞
        (fun z : TangentBundle IA (Completion.Ambient d) => z.proj) :=
      contMDiff_proj (TangentSpace IA)
    exact (μ.contMDiff.comp hpc).mul hB
  let Y := interior {q | μ q = 1}
  let V' := fun e => U e ∩ Y
  have hY : D ∪ H ⊆ Y :=
    fun _ h => mem_interior_iff_mem_nhds.mpr (hμ1.filter_mono (nhds_le_nhdsSet h))
  have hval (q : Completion.Ambient d) (hq : q ∈ Y) : A' q = B q := by
    have h : μ q = 1 := interior_subset (s := {p | μ p = 1}) hq
    simp [A',h]
  have hv (e : Bool) : IsOpen (V' e) := (ho e).inter isOpen_interior
  have hsv (e : Bool) : V' e ⊆ V e := fun _ h => h.1.1
  have hcv (e : Bool) : endDisk d e (δ/2) ⊆ V' e := by
    rintro _ ⟨⟨p,t⟩,⟨hp,_⟩,rfl⟩
    let z := (p,seamClock d t)
    let y := tubeMap (ASDGeometry.endKnot (K := K) e) p
    have hd : actualSeamTubeMap d e z ∈ closedEnd d e := ⟨(y,t),rfl⟩
    refine ⟨⟨(hV e).2.2.2.1 z hp ((neg_lt_zero.mpr hε₀).trans_le t.property),
      ⟨(y,z.2),rfl⟩,?_⟩, hY (Or.inl ?_)⟩
    · rintro ⟨s,hs,he⟩
      exact off_seam_misses_ends d e s hs (he.symm ▸ hd)
    cases e
    · exact Or.inr hd
    · exact Or.inl hd
  have hnear (s : Completion.Surface d) (hs : s ∉ L) :
      (∀ᶠ q in 𝓝 (Completion.surfaceMap d s), A' q = 0) ∧ (∀ᶠ y in 𝓝 s, b y = 0) := by
    have hb0 : ∀ᶠ y in 𝓝 s, b y = 0 := by
      filter_upwards [hL.isOpen_compl.mem_nhds hs] with y hy
      exact hzero y (by
        by_contra h
        exact hy (Or.inl (subset_closure (show y ∈ {s | τ s ≠ 0} from h))))
    refine ⟨?_,hb0⟩
    by_cases hu : Completion.surfaceMap d s ∈ U true ∪ U false
    swap
    · have hz : Completion.surfaceMap d s ∈ Z := ⟨⟨s,rfl⟩,hu⟩
      filter_upwards [hμ0.filter_mono (nhds_le_nhdsSet hz)] with q hq
      simp [A',hq]
    obtain ⟨e,he⟩ : ∃ e, Completion.surfaceMap d s ∈ U e :=
      hu.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have hp := hfix e s he
    have hp0 : ∀ᶠ y in 𝓝 (P e (Completion.surfaceMap d s)), b y = 0 := by
      rw [hp]
      exact hb0
    have hn := (hV e).1.mem_nhds he.1
    have hpc := ((hV e).2.1.contMDiffAt hn).continuousAt
    filter_upwards [hpc.eventually hp0,hn] with q hq hq'
    simp [A',(hV e).2.2.1 q hq',hq]
  let W' := interior {q | A' q = 0}
  have hW' (s : Completion.Surface d) (hs : s ∉ L) : Completion.surfaceMap d s ∈ W' :=
    mem_interior_iff_mem_nhds.mpr (hnear s hs).1
  choose a ha ha' using fun e => uniform_inward_width d δ e (V' e) (hv e) (hcv e)
  let ε := min (min (a true) (a false)) (globalCollarWidth d / 2)
  have hε : 0 < ε := lt_min (lt_min (ha true) (ha false))
    (half_pos (globalCollarWidth_properties d).1)
  have hε' : ε < globalCollarWidth d :=
    (min_le_right _ _).trans_lt (half_lt_self (globalCollarWidth_properties d).1)
  have hgood (s : Completion.Surface d) (hs : s ∈ L) :
      ∃ e, Completion.surfaceMap d s ∈ V' e ∧ P e (Completion.surfaceMap d s) = s := by
    obtain ⟨e,hu,hp⟩ := hcover s hs
    exact ⟨e,⟨hu,hY (Or.inr ⟨s,hs,rfl⟩)⟩,hp⟩
  refine ⟨A',V',P,W',ε,hA',?_,isOpen_interior,?_,?_,hε,hε',?_,?_,?_,
    hdis.mono (hsv true) (hsv false),?_,?_,?_,?_⟩
  · intro e p
    refine (hval _ (hY (Or.inl ?_))).trans (hend e p)
    have h : ASDGeometry.openEndMap (d := d) e p ∈ closedEnd d e := by
      refine ⟨(p.1,Completion.positiveTimeToEndTime p.2),?_⟩
      cases e
      · exact inner_positive_in_seam d p
      · exact outer_positive_in_seam d p
    cases e
    · exact Or.inr h
    · exact Or.inl h
  · rintro _ ⟨s,hs,rfl⟩
    exact hW' s (fun h => hs (hsubL h))
  · exact fun _ h => interior_subset (s := {q | A' q = 0}) h
  · rintro _ ⟨s,rfl⟩
    by_cases hs : s ∈ L
    · obtain ⟨e,h,_⟩ := hgood s hs
      cases e
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
    · exact Or.inr (hW' s hs)
  · exact fun s hs => hgood s (Or.inl hs)
  · intro s
    by_cases hs : s ∈ L
    · exact Or.inl (hgood s hs)
    · exact Or.inr ⟨hW' s hs,(hnear s hs).2⟩
  · exact fun e s hs => haxis e s hs.1
  · intro e z hz
    have h := axis_label d e (!e) z hz.1.2.1
    cases e <;> cases h
  · exact fun e z hz => hfix e _ hz.1
  · intro e
    refine ⟨hv e,(hV e).2.1.mono (hsv e),?_,?_,?_⟩
    · intro q hq
      exact (hval q hq.2).trans ((hV e).2.2.1 q (hsv e hq))
    · intro z hz ht
      have hle : ε ≤ a e := by
        cases e
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact (min_le_left _ _).trans (min_le_left _ _)
      exact ha' e z hz ((neg_le_neg hle).trans_lt ht)
    · intro z hz hq
      rw [hval _ hq.2]
      exact (hV e).2.2.2.2.1 z hz (hsv e hq)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (δ : ℝ), 0 < δ →
    (∀ e, δ < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ∀ τ : Completion.Surface d → ℝ,
      closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d →
      (∀ s, τ s = 0 → b s = 0) →
      ∀ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
        ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2) →
        (∀ e (p : Source) (t : Completion.EndTime), ‖p.2‖ < δ →
          let z := (p, seamClock d t)
          ∀ v : TangentSpace IT z,
            A (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
              b (seam d e (p.1, seamClock d t))
                (mfderiv IE IS (seam d e) (p.1,seamClock d t) (v.1.1,v.2))) →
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
                range (Completion.surfaceMap d) ⊆ V true ∪ V false ∪ W ∧
                (∀ s ∈ closure {s | τ s ≠ 0},
                  ∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∧
                (∀ s, (∃ e, Completion.surfaceMap d s ∈ V e ∧ P e (Completion.surfaceMap d s) = s) ∨
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b y = 0)) ∧
                Disjoint (V true) (V false) ∧
                (∀ e s, Completion.surfaceMap d s ∈ V e → ∃ z, seam d e z = s) ∧
                (∀ e z, Completion.surfaceMap d (seam d e z) ∈ V (!e) → False) ∧
                (∀ e z, Completion.surfaceMap d (seam d e z) ∈ V e →
                  P e (Completion.surfaceMap d (seam d e z)) = seam d e z) ∧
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
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2))) := the_same_seam_projection_fixes_exactly_its_own_surface_axis

end KnotHolonomy.ProofExecution20261113.OriginalSeamProjectionFixesExactlyItsOwnSurfaceAxis
