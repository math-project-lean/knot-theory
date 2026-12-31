import KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux
import KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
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

open KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux
local notation "IC" => 𝓡∂ 2

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSeamSupportedFluxExtendsAcrossTheWholeSurface

universe u

open private horizontal_extension off_seam_misses_ends uniform_inward_width from
  KnotHolonomy.ProofExecution20261113.OriginalWholeEndFormIsHorizontalOnOpenSeamNeighborhoods
open private seam4 closedEnd closedEnd_closed from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds
open private endDisk from
  KnotHolonomy.ProofExecution20261113.OriginalSameSignedSurfaceFluxHasItsOrientedEndCorrection
open private outer_positive_in_seam inner_positive_in_seam seam_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private theorem global_selection {K : Representative} (d : ImmersedDisk K)
    (δ : ℝ) (hδ : 0 < δ) (hr : ∀ e, δ < tubeRadius (ASDGeometry.endKnot (K := K) e)) :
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
  obtain ⟨B,V,P,W,ε₀,hB,hend,hW,hZW,hW0,hε₀,_,_,hdis,hV⟩ :=
    horizontal_extension d δ hδ hr b hb A hA hrow L hL hsubL
  let U := fun e => V e ∩ range (seam4 d e)
  have ho (e : Bool) : IsOpen (U e) := by
    apply (hV e).1.inter
    cases e
    · exact G.innerSeam_openEmbedding.isOpen_range
    · exact G.outerSeam_openEmbedding.isOpen_range
  have hseam (e : Bool) (z : Circle × Completion.SeamTime d) :
      Completion.surfaceMap d (seam d e z) ∈ range (seam4 d e) :=
    ⟨(tubeMap (ASDGeometry.endKnot (K := K) e) (z.1,0),z.2),
      CompletionNormalMetricSeam.seamDiskMap_zero d e z⟩
  have hcover (s : Completion.Surface d) (hs : s ∈ L) :
      ∃ e, Completion.surfaceMap d s ∈ U e ∧ P e (Completion.surfaceMap d s) = s := by
    have h (e : Bool) (z : Circle × Completion.SeamTime d) (hz : seam d e z ∈ L) :
        Completion.surfaceMap d (seam d e z) ∈ U e ∧
          P e (Completion.surfaceMap d (seam d e z)) = seam d e z := by
      obtain ⟨hu,hp⟩ := (hV e).2.2.2.2.2 z hz
      exact ⟨⟨hu,hseam e z⟩,hp⟩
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
      ⟨(y,z.2),rfl⟩⟩, hY (Or.inl ?_)⟩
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
    by_cases hs' : s ∈ CompletionNormalMetricSeam.seamDomain d
    swap
    · filter_upwards [hW.mem_nhds (hZW ⟨s,hs',rfl⟩)] with q hq
      simp [A',hW0 q hq]
    by_cases hu : Completion.surfaceMap d s ∈ U true ∪ U false
    swap
    · have hz : Completion.surfaceMap d s ∈ Z := ⟨⟨s,rfl⟩,hu⟩
      filter_upwards [hμ0.filter_mono (nhds_le_nhdsSet hz)] with q hq
      simp [A',hq]
    obtain ⟨e,he⟩ : ∃ e, Completion.surfaceMap d s ∈ U e :=
      hu.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have hp : P e (Completion.surfaceMap d s) = s := by
      obtain ⟨i,z,hi⟩ : ∃ i z, seam d i z = s := by
        rcases hs' with ⟨z,h⟩ | ⟨z,h⟩
        · exact ⟨true,z,h⟩
        · exact ⟨false,z,h⟩
      have hie : i = e := by
        by_contra hne
        have hd : Disjoint (range (seam4 d i)) (range (seam4 d e)) := by
          cases i <;> cases e
          · exact (hne rfl).elim
          · exact (seam_ranges_disjoint d).symm
          · exact seam_ranges_disjoint d
          · exact (hne rfl).elim
        exact Set.disjoint_left.mp hd (hi ▸ hseam i z : Completion.surfaceMap d s ∈ _) he.2
      subst i
      let y : Source × Completion.SeamTime d := ((z.1,0),z.2)
      have hy : ‖y.1.2‖ < δ := by
        change ‖(0 : Model 2)‖ < δ
        simpa using hδ
      have heq : actualSeamTubeMap d e y = Completion.surfaceMap d s :=
        (CompletionNormalMetricSeam.seamDiskMap_zero d e z).trans (congrArg _ hi)
      have hh : actualSeamTubeMap d e y ∈ V e := by rw [heq]; exact he.1
      rw [← heq]
      exact ((hV e).2.2.2.2.1 y hy hh).1.trans hi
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
    hdis.mono (hsv true) (hsv false),?_⟩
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

theorem the_same_seam_supported_flux_has_a_whole_end_extension_horizontal_near_every_surface_point :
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
              (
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
              ∃ (τ : Completion.Surface d → ℝ)
                (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
                ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
                closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
                (∀ s, b' s = τ s • b s) ∧
                ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
                (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
                (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
                  b' (seam d e (p.1, seamClock d p.2))
                    (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
                (
                let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
                  fun p => (b' (Completion.surfaceCore d p)).comp
                    (mfderiv IC IS (Completion.surfaceCore d) p)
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
            ∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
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
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b' y = 0)) ∧
                Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b' (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b' (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2)))) ∧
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
    the_same_entire_end_form_is_horizontal_on_open_tubes_and_arbitrary_closed_seam_portions.{u}
      m hm x hx ν ell hν hc
  refine ⟨B,hR,hN,hdiag,hI,hflat,β,r,hβ,δ,χ,η,bEnd,F,hδ,hlt,hχ,h1,h0,h3,?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b,hb,hRim,hOff,⟨Ω,N,hON,hNI,hF⟩,⟨A,hA,hfull,hbd,hrow,_⟩,hCollar,hRaw⟩ := hD d
  obtain ⟨τ,b',hτ,hτrng,hone,hzero,hsupp,hval,hb',heq,hRim',_,_,hF'⟩ :=
    the_actual_surface_cutoff_preserves_the_same_rims_and_signed_source_flux d x.val β b Ω N
      hb hRim hON hNI
  refine ⟨b,hb,hRim,hOff,⟨Ω,N,hON,hNI,hF,τ,b',hτ,hτrng,hone,hzero,hsupp,hval,hb',
    heq,hRim',hF',A,hA,hfull,hbd,hrow,?_⟩,hCollar,hRaw⟩
  have hr (e : Bool) : δ < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
    have h := ((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius _)).trans
      (outerRadius_lt_tubeRadius _)
    exact (show δ < r e by linarith [hlt e]).trans h
  refine global_selection d δ hδ hr b' hb' τ hsupp ?_ A hA ?_
  · intro s hs
    rw [hval,hs,zero_smul]
  · intro e p t hp z v
    have hmem : seam d e (p.1,seamClock d t) ∈ CompletionNormalMetricSeam.closedEnds d := by
      rw [seamClock_restricts_end d e (p.1,t)]
      exact ⟨_,rfl⟩
    rw [heq _ hmem]
    exact hrow e p t hp v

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
              (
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
              ∃ (τ : Completion.Surface d → ℝ)
                (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
                ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
                (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
                closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
                (∀ s, b' s = τ s • b s) ∧
                ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
                  (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
                (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
                (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
                  b' (seam d e (p.1, seamClock d p.2))
                    (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
                (
                let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
                  fun p => (b' (Completion.surfaceCore d p)).comp
                    (mfderiv IC IS (Completion.surfaceCore d) p)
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
            ∃ A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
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
                  (Completion.surfaceMap d s ∈ W ∧ ∀ᶠ y in 𝓝 s, b' y = 0)) ∧
                Disjoint (V true) (V false) ∧
                ∀ e, IsOpen (V e) ∧ ContMDiffOn IA IS ∞ (P e) (V e) ∧
                  (∀ q ∈ V e, A' q = (b' (P e q)).comp (mfderiv IA IS (P e) q)) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ ≤ δ / 2 → -ε < z.2.val →
                    actualSeamTubeMap d e z ∈ V e) ∧
                  (∀ z : Source × Completion.SeamTime d, ‖z.1.2‖ < δ →
                    actualSeamTubeMap d e z ∈ V e →
                    P e (actualSeamTubeMap d e z) = seam d e (z.1.1,z.2) ∧
                    ∀ v : TangentSpace IT z,
                      A' (actualSeamTubeMap d e z) (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                        b' (seam d e (z.1.1,z.2))
                          (mfderiv IE IS (seam d e) (z.1.1,z.2) (v.1.1,v.2)))) ∧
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
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := the_same_seam_supported_flux_has_a_whole_end_extension_horizontal_near_every_surface_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSeamSupportedFluxExtendsAcrossTheWholeSurface
