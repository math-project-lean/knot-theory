import P013AmbientArcActual
import P013AmbientArcInterface

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC12 GC01 GC02 GC03 GC04 GC05 GC06 GC07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem interiorFromWitnessAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧
    T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩

/-- The interior branch uses the supplied original cover and metric witness.
Its homotopy is the literal original normal arc; the same homotopy has a
smooth extension in every filled source chart, including both time endpoints. -/
theorem actualAD04_interiorFromWitness
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let G := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := G.atlas
    letI := (interiorFromWitnessAtlasClasses G).1
    letI := (interiorFromWitnessAtlasClasses G).2.1
    letI := (interiorFromWitnessAtlasClasses G).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∀ (C : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4)
      (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4)
      (S : F → Set M) (a : Finset F),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      (∀ p : F, IsNativeBallAt DoubleModel D.metric
        (ordinaryManifoldChart L₄ p.val) p.val (S p)) →
      (∀ J : Set F, J.Nonempty →
        GeodesicBallLaws (m := 4) DoubleModel D.metric (⋂ p ∈ J, S p)) →
      (∀ p ∈ a, p.val ∈ U → S p ⊆ U ∧ S p ∩ F = S p) →
      ∀ (J : Set F), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set F))
        (p₀ : F), p₀ ∈ J → p₀.val ∈ U →
        let W := (⋂ p ∈ J, S p) ∩ F
        W.Nonempty →
        ∃ (b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b)),
          W ⊆ U ∧ ({y : ↥W | y.val ∈ F \ U} : Set ↥W) = ∅ ∧
          (∀ t : unitInterval, H (t,b) = b) ∧
          P013SmoothPrism.ChartPrismExtension (modelWithCornersEuclideanHalfSpace 4)
            (⟨fun y => projection B y.val,
              (projection_continuous B).comp continuous_subtype_val⟩ : C(↥W,CapFilledCarrier x d n))
            H.toContinuousMap := by
  let G := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := G.atlas
  let := (interiorFromWitnessAtlasClasses G).1
  let := (interiorFromWitnessAtlasClasses G).2.1
  let := (interiorFromWitnessAtlasClasses G).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  dsimp only
  intro C hd L₄ S a balls inter hclass J hJ hJa p₀ hp₀ hpU hW
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  let V : Set M := ⋂ p ∈ J, S p
  let W : Set M := V ∩ F
  have hBallSubset : V ⊆ S p₀ := fun _ hx => mem_iInter₂.mp hx p₀ hp₀
  have hInterior := hclass p₀ (hJa hp₀) hpU
  have hVU : V ⊆ U := hBallSubset.trans hInterior.1
  have hVF : V ⊆ F := by
    intro y hy
    have hs : y ∈ S p₀ := hBallSubset hy
    rw [← hInterior.2] at hs
    exact hs.2
  have hWV : W = V :=
    Subset.antisymm (fun _ hy => hy.1) (fun _ hy => ⟨hy,hVF hy⟩)
  have hWU : W ⊆ U := fun _ hy => hVU hy.1
  have hFaceEmpty : ({y : ↥W | y.val ∈ F \ U} : Set ↥W) = ∅ := by
    ext y
    constructor
    · intro hy
      exact (hy.2 (hWU y.property)).elim
    · intro hy
      exact hy.elim
  obtain ⟨z,hz⟩ := hW
  let b : ↥W := ⟨z,hz⟩
  let E₀ := ordinaryManifoldChart L₄ p₀.val
  let c := E₀.chart
  let g := nativeChartMatrix DoubleModel D.metric c
  let O := c.target
  let z₀ := c p₀.val
  obtain ⟨D₀,B₀,r,w,hr,hw,nb,fit,hread⟩ := balls p₀
  have hs : ({z₀} : Set (Coord 4)) ⊆ O := singleton_subset_iff.mpr (fit nb.center)
  let A₀ := buildGC04 D₀ hs c.open_target Subset.rfl
    (native_matrix_smooth DoubleModel D.metric D.metric_smooth c E₀.inverse)
    (fun y hy => (native_matrix_positive DoubleModel D.metric D.metric_symm D.metric_pos
      c E₀.inverse E₀.smooth y hy).det_pos.ne')
  have hInc : W ⊆ c.symm '' pathBall g O z₀ r := by
    intro y hy
    change y ∈ E₀.chart.symm '' pathBall g O z₀ r
    rw [← hread]
    exact hBallSubset hy.1
  have hLaw : GeodesicBallLaws (m := 4) DoubleModel D.metric W := by
    rw [hWV]
    exact inter J hJ
  obtain ⟨family,diag,con⟩ :=
    fixedOriginalNormalFamily1106 DoubleModel D.metric E₀ D.metric_smooth
      D.metric_symm D.metric_pos A₀ B₀ nb fit W hInc hLaw b.val b.property
  let H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b) :=
    { toFun := fun q => ⟨originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.2.val b.val q.1.val,
        (family q.2.val q.2.property).2.2.2 q.1.property⟩
      continuous_toFun := con.subtype_mk _
      map_zero_left := fun y => Subtype.ext (family y.val y.property).1
      map_one_left := fun y => Subtype.ext (family y.val y.property).2.1 }
  let A : M × ℝ → M := fun q => originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.1 b.val q.2
  obtain ⟨N,hN,hNW,hSmooth⟩ :=
    originalNormalArc1106_sameMetric_openPrism DoubleModel D.metric E₀
      D.metric_smooth D.metric_symm D.metric_pos B₀ nb fit b.val (hInc b.property)
  have hFirst (m : M) (hm : m ∈ U) :
      projection B m ∈ Bᶜ ∧ inclusion B true (projection B m) = m := by
    obtain ⟨z,rfl⟩ := hm
    constructor
    · change z.val ∈ Bᶜ
      exact fun hz => hz z.property
    · rfl
  refine ⟨b,H,hWU,hFaceEmpty,fun t => Subtype.ext (diag t.val t.property),?_⟩
  apply actualAD04_interiorChartPrismExtension
    (⟨Subtype.val,continuous_subtype_val⟩ : C(↥W,M))
    (⟨fun y => projection B y.val,
      (projection_continuous B).comp continuous_subtype_val⟩ : C(↥W,CapFilledCarrier x d n))
    H.toContinuousMap A N
  · intro y
    exact (hFirst y.val (hWU y.property)).1
  · intro y
    exact (hFirst y.val (hWU y.property)).2
  · intro q
    rfl
  · exact hN
  · intro q
    exact hNW q.2.val (hInc q.2.property) q.1.val q.1.property
  · exact hSmooth

#print axioms actualAD04_interiorFromWitness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
