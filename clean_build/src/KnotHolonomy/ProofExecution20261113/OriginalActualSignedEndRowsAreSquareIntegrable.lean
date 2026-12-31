import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells


namespace KnotHolonomy.ProofExecution20261113.OriginalActualSignedEndRowsAreSquareIntegrable

universe u

/- The native point is a subtype of the ambient manifold, and membership
in the chosen end makes a second subtype. Both proofs of membership are
irrelevant once the canonical ambient point is identified. -/
private theorem same_uncut_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (c d : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side))
    (hc : ActualUncutEndRead S side c)
    (hd : ActualUncutEndRead S side d) :
    c = d := by
  apply Homeomorph.ext
  intro w
  apply Subtype.ext
  apply Subtype.ext
  exact (hc.1 w).trans (hd.1 w).symm

/- At a fixed parameter the two endPoint witnesses identify precisely
the same tangent space. The end vectors in the HEqs differ only in the
proof that the common parameter lies off the surface. -/
private theorem same_signed_vector :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
      (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
      let G := S.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (f f' : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
        SameSignedEndFrame S side c f →
        SameSignedEndFrame S side c f' →
        ∀ (w : NativeEndCylinder K side) (i : Fin 4), f (c w) i = f' (c w) i := by
  intro K disk ν omega S side c G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro f f' hf hf' w i
  obtain ⟨_,_,hv⟩ := hf w
  obtain ⟨_,_,hv'⟩ := hf' w
  exact eq_of_heq ((hv i).trans (hv' i).symm)

private theorem same_signed_frame :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
      (c d : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
      let G := S.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (f f' : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
        ActualUncutEndRead S side c →
        ActualUncutEndRead S side d →
        SameSignedEndFrame S side c f →
        SameSignedEndFrame S side d f' →
        c = d ∧ f = f' := by
  intro K disk ν omega S side c d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro f f' hc hd hf hf'
  have hcd := same_uncut_coordinates S side c d hc hd
  subst d
  refine ⟨rfl, ?_⟩
  funext q i
  obtain ⟨w,rfl⟩ := c.surjective q
  exact same_signed_vector S side c f f' hf hf' w i

private theorem mem_of_scalar_row
    {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    (v : Lp ℝ 2 ρ) (f : X → ℝ)
    (hv : (fun x => v x) =ᵐ[ρ] f) :
    MemLp f 2 ρ :=
  (memLp_congr_ae hv).mp (Lp.memLp v)

/-- The continuous positive orthonormal frame and both square integrable
families are attached to any supplied actual coordinate and signed frame.
All indices of the first covariant derivative are retained. -/
theorem the_actual_signed_end_rows_are_square_integrable :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
      (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      ActualUncutEndRead S side c →
      SameSignedEndFrame S side c frame →
      let z := fun x : ℝ × EndBase K side => c (endTimeCylinder K side x)
      let endRead := fun x => (z x).val
      let ρ := uncutRealTimeProduct K ν side
      (∀ (c' : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
        (frame' : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
        ActualUncutEndRead S side c' → SameSignedEndFrame S side c' frame' →
          c = c' ∧ frame = frame') ∧
      MeasurePreserving endRead ρ (μ.restrict (nativeEndRegion G side)) ∧
      (∀ i, Continuous (fun q : nativeEndRegion G side =>
        (⟨q.val,frame q i⟩ : TangentBundle (𝓡 4) P))) ∧
      (∀ (q : nativeEndRegion G side) (i k : Fin 4),
        g.tensor q.val (frame q i) (frame q k) = if i = k then 1 else 0) ∧
      (∀ q : nativeEndRegion G side,
        0 < ASDGeometry.orientationForm G q.val (frame q)) ∧
      (∀ β : F, MemLp (readZero β) 2 μ → ∀ i k : Fin 4,
        MemLp (fun x => β (endRead x) ![frame (z x) i,frame (z x) k]) 2 ρ) ∧
      (∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
        MemLp (readOne β) 2 μ → ∀ i k l : Fin 4,
        MemLp (fun x => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (endRead x)
          ![frame (z x) i,frame (z x) k,frame (z x) l]) 2 ρ) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ F e Dref tensor readZero readOne hFrames hG side c frame hc hf z endRead ρ
  have unique :
      ∀ (d : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
        (f : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
        ActualUncutEndRead S side d → SameSignedEndFrame S side d f →
          c = d ∧ frame = f := by
    intro d f hd hfd
    exact same_signed_frame S side c d frame f hc hd hf hfd
  refine ⟨unique, ?_⟩
  obtain ⟨C,W,hC,hmp,hcont,hgram,hpos,hW,
    coeff,B,J,_,_,_,_,_,_,_,hB,hJ⟩ :=
    OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows.the_same_selected_scalar_graph_core_has_its_actual_signed_end_rows
      S hFrames hG
  have hw : SameSignedEndFrame S side (C side) (W side) := hW side
  obtain ⟨hcEq,hfEq⟩ := unique (C side) (W side) (hC side) hw
  subst c
  subst frame
  refine ⟨hmp side,hcont side,hgram side,hpos side,?_,?_⟩
  · intro β hβ i k
    exact mem_of_scalar_row (B side i k (hβ.toLp (readZero β))) _
      (hB β hβ side i k)
  · intro β hs hβ i k l
    exact mem_of_scalar_row (J side i k l (hβ.toLp (readOne β))) _
      (hJ β hs hβ side i k l)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
      (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      ActualUncutEndRead S side c →
      SameSignedEndFrame S side c frame →
      let z := fun x : ℝ × EndBase K side => c (endTimeCylinder K side x)
      let endRead := fun x => (z x).val
      let ρ := uncutRealTimeProduct K ν side
      (∀ (c' : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
        (frame' : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
        ActualUncutEndRead S side c' → SameSignedEndFrame S side c' frame' →
          c = c' ∧ frame = frame') ∧
      MeasurePreserving endRead ρ (μ.restrict (nativeEndRegion G side)) ∧
      (∀ i, Continuous (fun q : nativeEndRegion G side =>
        (⟨q.val,frame q i⟩ : TangentBundle (𝓡 4) P))) ∧
      (∀ (q : nativeEndRegion G side) (i k : Fin 4),
        g.tensor q.val (frame q i) (frame q k) = if i = k then 1 else 0) ∧
      (∀ q : nativeEndRegion G side,
        0 < ASDGeometry.orientationForm G q.val (frame q)) ∧
      (∀ β : F, MemLp (readZero β) 2 μ → ∀ i k : Fin 4,
        MemLp (fun x => β (endRead x) ![frame (z x) i,frame (z x) k]) 2 ρ) ∧
      (∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
        MemLp (readOne β) 2 μ → ∀ i k l : Fin 4,
        MemLp (fun x => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (endRead x)
          ![frame (z x) i,frame (z x) k,frame (z x) l]) 2 ρ) := the_actual_signed_end_rows_are_square_integrable.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualSignedEndRowsAreSquareIntegrable
