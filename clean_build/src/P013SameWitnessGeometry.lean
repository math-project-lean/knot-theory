import P013InteriorFromWitness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC12

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC12 GC01 GC02 GC03 GC04 GC05 GC06 GC07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem sameWitnessGeometryAtlasClasses {x : TargetSpectralPoint}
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

/-- A single elimination of the original GC12 witness supplies both branches
on the very same selected cover. The boundary homotopy is the literal one
returned by that witness, and its ambient map is the original normal arc. -/
theorem actualAD04_sameWitnessGeometry
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let G := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := G.atlas
    letI := (sameWitnessGeometryAtlasClasses G).1
    letI := (sameWitnessGeometryAtlasClasses G).2.1
    letI := (sameWitnessGeometryAtlasClasses G).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∃ (C : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4)
      (C' : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
      (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4) (S : F → Set M) (a : Finset F),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
      D.retainedPhysical = gphysical ∧
      ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
      (∀ (J : Set F), J.Nonempty → ∀ (_hJa : J ⊆ (↑a : Set F))
        (p₀ : F), p₀ ∈ J → p₀.val ∈ U →
        let W := (⋂ p ∈ J, S p) ∩ F
        W.Nonempty →
        ∃ (b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b)),
          W ⊆ U ∧ ({y : ↥W | y.val ∈ F \ U} : Set ↥W) = ∅ ∧
          (∀ t : unitInterval, H (t,b) = b) ∧
          P013SmoothPrism.ChartPrismExtension (modelWithCornersEuclideanHalfSpace 4)
            (⟨fun y => projection B y.val,
              (projection_continuous B).comp continuous_subtype_val⟩ : C(↥W,CapFilledCarrier x d n))
            H.toContinuousMap) ∧
      (∀ (J : Set F), J.Nonempty → ∀ (_hJa : J ⊆ (↑a : Set F)),
        (∀ p ∈ J, p.val ∉ U) →
        let W := (⋂ p ∈ J, S p) ∩ F
        W.Nonempty →
        ∃ (x₀ b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b))
          (A : M × ℝ → M) (N : Set (M × ℝ)),
          b.val = prZero1102 C'.toProduct x₀.val ∧ b.val ∈ F \ U ∧
          (∀ q : unitInterval × ↥W, (H q).val = A (q.2.val,q.1.val)) ∧
          IsOpen N ∧ (∀ q : unitInterval × ↥W, (q.2.val,q.1.val) ∈ N) ∧
          ContMDiffOn (DoubleModel.prod 𝓘(ℝ,ℝ)) DoubleModel ∞ A N ∧
          (∀ q : unitInterval × ↥W,
            (C'.toProduct (H q).val).2 = (1-q.1.val)*(C'.toProduct q.2.val).2) ∧
          (∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U) ∧
          ∀ t : unitInterval, H (t,b) = b) := by
  let G := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := G.atlas
  let := (sameWitnessGeometryAtlasClasses G).1
  let := (sameWitnessGeometryAtlasClasses G).2.1
  let := (sameWitnessGeometryAtlasClasses G).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have h := (GC12Data.actual x d n hn gphysical).sameWitness
  dsimp only at h ⊢
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,hclass,hface,hrel,P,sub,unity,proj,geometry⟩ := h
  refine ⟨C,hd,C',L₄,S,a,phys,hrel,?_,?_⟩
  · exact actualAD04_interiorFromWitness x d n hn gphysical C hd L₄ S a
      (fun p => (balls p).1) inter (fun p hp => (hclass p hp).1)
  · intro J hJ hJa hboundary hW
    obtain ⟨x₀,p₀,hp₀,b,hbzero,hb,D₀,B₀,r,w,hr,hw,nb,fit,hread,
      H,hArc,hGeo,hheight,hH,hfix,_⟩ := geometry J hJ hJa hboundary hW
    let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
    let F : Set M := range (inclusion B true)
    let W : Set M := (⋂ p ∈ J, S p) ∩ F
    let E₀ := ordinaryManifoldChart L₄ p₀.val
    let c := E₀.chart
    let g := nativeChartMatrix DoubleModel D.metric c
    let A : M × ℝ → M := fun q => originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.1 b.val q.2
    have inBall (y : ↥W) : y.val ∈ c.symm '' pathBall g c.target (c p₀.val) r := by
      change y.val ∈ E₀.chart.symm '' pathBall g c.target (c p₀.val) r
      rw [← hread]
      exact mem_iInter₂.mp y.property.1 p₀ hp₀
    obtain ⟨N,hN,hNW,hSmooth⟩ :=
      originalNormalArc1106_sameMetric_openPrism DoubleModel D.metric E₀
        D.metric_smooth D.metric_symm D.metric_pos B₀ nb fit b.val (inBall b)
    exact ⟨x₀,b,H,A,N,hbzero,hb,hArc,hN,
      fun q => hNW q.2.val (inBall q.2) q.1.val q.1.property,
      hSmooth,hheight,hH,hfix⟩

#print axioms actualAD04_sameWitnessGeometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306
