import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
open scoped BoundedContinuousFunction
open scoped Classical Pointwise
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalWeakCurvatureYieldsOneCountableCoverWithItsActualGaugesAndAllLiftedSubcores OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
open OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition
def KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts.SameFinitePhysicalAtlas.{u, v}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (A : J₀ → ℕ → Fin 4 → E4 → V)
    (M : J₀ → E4 ≃L[ℝ] E4) (t : J₀ → ℝ) (α : J₀ → E4 ≃ₜ E4)
    (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2)
    (φ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame (ζ i) γ (α i z)
      let A₁ := fun i (n : ℕ) (j : Fin 4) z =>
        t i • ∑ k : Fin 4, (M i (S4StereographicMetric.basis j)).ofLp k • A i n k (α i z)
      let orient := fun i j => ∀ a : P, ζ i = .inl a → ∃ b : P, ζ j = .inl b
      let q₀ := fun i => proj (ζ i) ∘ α i
      let Label := (OpenPartialHomeomorph E4 E4) × (E4 → V ≃ₗᵢ[ℝ] V) × (Fin 4 → E4 → V)
      let Edge := (J₀ × J₀) × Label × E4 × ℝ
      ∃ Λ : Set Edge,
      let I₁ := ↥Λ
      let src := fun i : I₁ => i.val.1.1
      let dst := fun i : I₁ => i.val.1.2
      let F := fun i : I₁ => i.val.2.1.1
      let τ := fun i : I₁ => i.val.2.1.2.1
      let b₀ := fun i : I₁ => i.val.2.1.2.2
      let O := fun i : I₁ => Metric.ball i.val.2.2.1 (2 * i.val.2.2.2)
      let K := fun i : I₁ => Metric.closedBall i.val.2.2.1 i.val.2.2.2
      let U := fun i => U₁ (src i) ∘ φ
      let U' := fun i => U₁ (dst i) ∘ φ
      let a := fun i => a₁ (src i) ∘ φ
      let b := fun i => a₁ (dst i) ∘ φ
      let J := fun i => closure (O i)
      let D := fun i => F i '' J i
      let ν := fun i => (volume : Measure E4).restrict (O i)
      let P := fun i (k j : Fin 4) (x : E4) =>
        (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
      let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
        τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
      let L₀ := fun i x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap
      let e := S4StereographicMetric.basis
      Λ.Countable ∧
      (∀ i : I₁, orient (src i) (dst i) ∧ 0 < i.val.2.2.2 ∧
        ∀ z ∈ (F i).source, q₀ (src i) z = q₀ (dst i) (F i z)) ∧
      (∀ i j, orient i j → ∀ z ∈ B₂, ∀ y ∈ B₂, q₀ i z = q₀ j y →
        ∃ e : I₁, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧ F e z = y) ∧
      (∀ i j, orient i j → ∀ Z : Set E4, IsCompact Z → Z ⊆ B₂ →
        (∀ z ∈ Z, ∃ y ∈ B₂, q₀ i z = q₀ j y) →
        ∃ D₀ : Finset I₁, (∀ e ∈ D₀, src e = i ∧ dst e = j) ∧
          ∀ z ∈ Z, ∃ e ∈ D₀, z ∈ interior (K e)) ∧
      (∀ S₀ : Finset J₀, ∃ E₀ : Finset I₁,
        (∀ e ∈ E₀, src e ∈ S₀ ∧ dst e ∈ S₀) ∧
        ∀ i ∈ S₀, ∀ j ∈ S₀, orient i j → ∀ z ∈ B₂,
          q₀ i z ∈ closure (Ubase i) ∩ closure (Ubase j) →
          ∃ e ∈ E₀, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧
            F e z ∈ B₂ ∧ q₀ i z = q₀ j (F e z)) ∧
      (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧
        J i ⊆ B₂ ∩ (F i).source ∧ D i ⊆ B₂ ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
        (∀ k, ContDiffOn ℝ ∞ (b₀ i k) (F i).source) ∧ IsCompact (K i)) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
        ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) ∧
      (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A₁ (src i) n k x =
        τ i x (∑ j : Fin 4, P i k j x • A₁ (dst i) n j (F i x)) + b₀ i k x) ∧
      ∃ hKO : ∀ i, K i ⊆ O i,
        ∃ (u : ∀ i, ℕ → Fin 4 → (↥(J i) →ᵇ V)) (v : ∀ i, ℕ → Fin 4 → (↥(D i) →ᵇ V))
        (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V)) (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V)),
        let X := fun i (x : ↥(K i)) => (⟨x.1, subset_closure (hKO i x.property)⟩ : ↥(J i))
        let Z := fun i (x : ↥(K i)) =>
          (⟨F i x, Set.mem_image_of_mem (F i) (X i x).property⟩ : ↥(D i))
        (∀ i n k, ∀ᵐ x ∂(volume : Measure E4).restrict (J i),
          ∀ hx : x ∈ J i, u i n k ⟨x,hx⟩ = a i n k x) ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (D i),
          ∀ hx : x ∈ D i, v i n j ⟨x,hx⟩ = b i n j x) ∧
        (∀ i k, Tendsto (fun n => u i n k) atTop (𝓝 (p i k))) ∧
        (∀ i j, Tendsto (fun n => v i n j) atTop (𝓝 (q i j))) ∧
        ∃ (T : I₁ → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I₁ → E4 → SU2 → SU2),
          let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
          let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
          (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
            (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
            ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
              ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) ∧
          (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
            ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) ∧
          ∀ s : ℕ → ℕ, StrictMono s →
            ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧ StrictMono (φ ∘ s ∘ r) ∧
              (∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (R i ∘ s ∘ r) (L i) ∧
                (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n k x, (L i).firstRep n k x =
                  (L i).rep n x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i (s (r n)) j (Z i x)) + b₀ i k x) -
                    matrixRead (u i (s (r n)) k (X i x)) * (L i).rep n x) ∧
                ∀ k x, (L i).firstValue k x =
                  (L i).value x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
                    matrixRead (p i k (X i x)) * (L i).value x) ∧
              ∀ (i j k : I₁) (W : Set E4),
                src i = src k → dst i = src j → dst j = dst k →
                IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
                (∀ x ∈ W, F j (F i x) = F k x) →
                (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
                  onAmbient ((L k).rep n) x) ∧
                ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
                  onAmbient (L k).value x

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts

universe u

private theorem finite_union_of_oriented_families.{v,w}
    {I : Type v} {E : Type w}
    (src dst : E → I) (orient : I → I → Prop)
    (region : I → I → Set E4) (covers : I → I → E4 → E → Prop)
    (hpairs : ∀ i j, orient i j → ∃ D : Finset E,
      (∀ e ∈ D, src e = i ∧ dst e = j) ∧
      ∀ z ∈ region i j, ∃ e ∈ D, covers i j z e)
    (S : Finset I) :
    ∃ D : Finset E, (∀ e ∈ D, src e ∈ S ∧ dst e ∈ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, orient i j →
        ∀ z ∈ region i j, ∃ e ∈ D, covers i j z e := by
  classical
  have total (i j : I) : ∃ D : Finset E,
      (∀ e ∈ D, src e = i ∧ dst e = j) ∧
      (orient i j → ∀ z ∈ region i j, ∃ e ∈ D, covers i j z e) := by
    by_cases h : orient i j
    · obtain ⟨D, hD, hcov⟩ := hpairs i j h
      exact ⟨D, hD, fun _ => hcov⟩
    · exact ⟨∅, by simp,
        fun hij => False.elim (h hij)⟩
  let d := fun i j => Classical.choose (total i j)
  have hd (i j : I) :
      (∀ e ∈ d i j, src e = i ∧ dst e = j) ∧
      (orient i j → ∀ z ∈ region i j, ∃ e ∈ d i j, covers i j z e) :=
    Classical.choose_spec (total i j)
  refine ⟨S.biUnion (fun i => S.biUnion (d i)), ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp hei
    obtain ⟨hsrc, hdst⟩ := (hd i j).1 e hej
    rw [hsrc, hdst]
    exact ⟨hi, hj⟩
  · intro i hi j hj hij z hz
    obtain ⟨e, he, hcover⟩ := (hd i j).2 hij z hz
    have hei : e ∈ S.biUnion (d i) := Finset.mem_biUnion.mpr ⟨j, hj, he⟩
    exact ⟨e, Finset.mem_biUnion.mpr ⟨i, hi, hei⟩, hcover⟩

private theorem compact_source_for_a_base_pair.{v,w}
    {I : Type v} {X : Type w} [TopologicalSpace X]
    (B : Set E4) (q : I → E4 → X) (U : I → Set X) (V₀ : I → Set E4)
    (i j : I) (hc : IsCompact (closure (U i))) (hv : B ⊆ V₀ i)
    (hlift : ∀ L : Set X, IsCompact L → L ⊆ closure (U i) →
      IsCompact (V₀ i ∩ q i ⁻¹' L) ∧ V₀ i ∩ q i ⁻¹' L ⊆ B ∧
      (L ⊆ closure (U j) → ∀ z ∈ V₀ i ∩ q i ⁻¹' L, ∃ y ∈ B, q i z = q j y)) :
    ∃ Z : Set E4, IsCompact Z ∧ Z ⊆ B ∧
      (∀ z ∈ Z, ∃ y ∈ B, q i z = q j y) ∧
      B ∩ q i ⁻¹' (closure (U i) ∩ closure (U j)) ⊆ Z := by
  let L := closure (U i) ∩ closure (U j)
  have hL : IsCompact L := hc.inter_right isClosed_closure
  have hleft : L ⊆ closure (U i) := Set.inter_subset_left
  have hright : L ⊆ closure (U j) := Set.inter_subset_right
  obtain ⟨hz, hb, hmatch⟩ := hlift L hL hleft
  refine ⟨V₀ i ∩ q i ⁻¹' L, hz, hb, hmatch hright, ?_⟩
  intro z h
  exact ⟨hv h.1, h.2⟩

private theorem actual_value_on_a_buffer.{v,w,t}
    {I : Type v} {E : Type w} {X : Type t}
    (src dst : E → I) (q : I → E4 → X)
    (F : E → OpenPartialHomeomorph E4 E4) (K O : E → Set E4) (B : Set E4)
    (hKO : ∀ e, K e ⊆ O e)
    (hgeom : ∀ e, closure (O e) ⊆ B ∩ (F e).source ∧ F e '' closure (O e) ⊆ B)
    (hproj : ∀ e, ∀ z ∈ (F e).source, q (src e) z = q (dst e) (F e z))
    (i j : I) (e : E) (hsrc : src e = i) (hdst : dst e = j)
    (z : E4) (hz : z ∈ interior (K e)) :
    F e z ∈ B ∧ q i z = q j (F e z) := by
  have hK : z ∈ K e := interior_subset hz
  have hclosure : z ∈ closure (O e) := subset_closure (hKO e hK)
  have hsource : z ∈ (F e).source := ((hgeom e).1 hclosure).2
  have htarget := (hgeom e).2 (Set.mem_image_of_mem (F e) hclosure)
  have heq := hproj e z hsource
  rw [hsrc, hdst] at heq
  exact ⟨htarget, heq⟩

private theorem finite_buffers_for_physical_lifts.{v,w,t}
    {I : Type v} {E : Type w} {X : Type t} [TopologicalSpace X]
    (B : Set E4) (q : I → E4 → X) (U : I → Set X) (V₀ : I → Set E4)
    (src dst : E → I) (orient : I → I → Prop)
    (F : E → OpenPartialHomeomorph E4 E4) (K O : E → Set E4)
    (hc : ∀ i, IsCompact (closure (U i))) (hv : ∀ i, B ⊆ V₀ i)
    (hlift : ∀ i j, ∀ L : Set X, IsCompact L → L ⊆ closure (U i) →
      IsCompact (V₀ i ∩ q i ⁻¹' L) ∧ V₀ i ∩ q i ⁻¹' L ⊆ B ∧
      (L ⊆ closure (U j) → ∀ z ∈ V₀ i ∩ q i ⁻¹' L, ∃ y ∈ B, q i z = q j y))
    (hKO : ∀ e, K e ⊆ O e)
    (hgeom : ∀ e, closure (O e) ⊆ B ∩ (F e).source ∧ F e '' closure (O e) ⊆ B)
    (hproj : ∀ e, ∀ z ∈ (F e).source, q (src e) z = q (dst e) (F e z))
    (hcover : ∀ i j, orient i j → ∀ Z : Set E4, IsCompact Z → Z ⊆ B →
      (∀ z ∈ Z, ∃ y ∈ B, q i z = q j y) →
      ∃ D : Finset E, (∀ e ∈ D, src e = i ∧ dst e = j) ∧
        ∀ z ∈ Z, ∃ e ∈ D, z ∈ interior (K e)) :
    ∀ S : Finset I, ∃ D : Finset E,
      (∀ e ∈ D, src e ∈ S ∧ dst e ∈ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, orient i j → ∀ z ∈ B,
        q i z ∈ closure (U i) ∩ closure (U j) →
        ∃ e ∈ D, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧
          F e z ∈ B ∧ q i z = q j (F e z) := by
  let region := fun i j => B ∩ q i ⁻¹' (closure (U i) ∩ closure (U j))
  let covers := fun i j z e =>
    src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧
    F e z ∈ B ∧ q i z = q j (F e z)
  have hpairs (i j : I) (hij : orient i j) :
      ∃ D : Finset E, (∀ e ∈ D, src e = i ∧ dst e = j) ∧
        ∀ z ∈ region i j, ∃ e ∈ D, covers i j z e := by
    obtain ⟨Z, hZ, hb, hmatch, hsub⟩ :=
      compact_source_for_a_base_pair B q U V₀ i j (hc i) (hv i) (hlift i j)
    obtain ⟨D, hD, hcov⟩ := hcover i j hij Z hZ hb hmatch
    refine ⟨D, hD, ?_⟩
    intro z hz
    obtain ⟨e, he, hint⟩ := hcov z (hsub hz)
    obtain ⟨hs, hd⟩ := hD e he
    exact ⟨e, he, hs, hd, hint,
      actual_value_on_a_buffer src dst q F K O B hKO hgeom hproj i j e hs hd z hint⟩
  intro S
  obtain ⟨D, hD, hcov⟩ :=
    finite_union_of_oriented_families src dst orient region covers hpairs S
  refine ⟨D, hD, ?_⟩
  intro i hi j hj hij z hz hbase
  exact hcov i hi j hj hij z ⟨hz, hbase⟩

theorem the_same_gauged_family_and_cocycle_admit_a_single_finite_buffer_set_for_every_finite_choice_of_base_charts :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (hG : S.GeometryConditions), 0 < ν →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
      let P := ASDGeometry.Complement G
      let I := P ⊕ Completion.Surface disk
      let C := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
        (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
      let ord := fun i : I => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I => Sum.elim (fun _ => 0) (fun s => (C s).ell) i
      let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
      let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
        (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
      ∃ (R sgn₀ : I → ℝ) (g : I → MetricField)
        (A : I → ℕ → Fin 4 → Model 4 → V) (D : I → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      let K := fun i => Metric.closedBall (ctr i) (R i)
      let U := fun i => Metric.ball (ctr i) (R i)
      ∃ (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ : I → ℝ)
        (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X),
      let e := S4StereographicMetric.basis
      let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (x : E4) =>
        t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i x)
      let a := fun i n j (x : E4) => (as_ i n j).val.1 x
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      (∀ i,
        SameFullPhysicalInput S x F hG i (R i) (sgn₀ i) (g i) (A i) (D i) ∧
        SameOriginalChartRows S x i (R i) (A i) ∧
        0 < R i ∧ K i ⊆ valid i ∧ (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) ∧
        SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
        (ord i) (ell i) (sgn₀ i) (ctr i) (K i) (U i) (g i) (A i) (D i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < 1 ∧ (∀ x, α i x = L i ((L i).symm (ctr i) + t i • x)) ∧
        α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k x, α i (integerDeck (ord i) k x) = ctr i + integerDeck (ord i) k (α i x - ctr i)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun x => (vs i n).1 x) =ᵐ[μ] fun x => (Us i n x : Matrix2)) ∧
          (∀ k : ℤ, (fun x => Us i n (integerDeck (ord i) k x)) =ᵐ[μ]
            fun x => integerLift (ord i) (ell i) k * Us i n x * (integerLift (ord i) (ell i) k)⁻¹) ∧
          ∀ᵐ x ∂μ, ∀ j, (vs i n).2.1 j x = (Us i n x : Matrix2) * matrixRead (A₀ i n j x) -
            matrixRead (a i n j x) * (Us i n x : Matrix2)) ∧
      let B₀ : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
      let V₀ := fun i => α i ⁻¹' valid₀ i
      let q := fun i => proj i ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V₀ i ∩ q i ⁻¹' L
      ∃ (O : I → Set (Completion.Ambient disk)) (D₀ : Set I),
        (∀ i, IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid₀ i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D₀.Countable ∧ (∀ x, ∃ i ∈ D₀, x ∈ O i) ∧
        (∀ K : Set (Completion.Ambient disk), IsCompact K →
          ∃ J : Finset I, (↑J : Set I) ⊆ D₀ ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i) ∧
        (∀ i, B₀ ⊆ V₀ i ∧ IsOpen (V₀ i) ∧ ContinuousOn (q i) (V₀ i) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
            IsCompact (lifts i L) ∧ lifts i L ⊆ B₀ ∧ q i '' lifts i L = L ∧
            ∀ j, L ⊆ closure (O j) → ∀ x ∈ lifts i L,
              ∃ y ∈ B₀, q i x = q j y) ∧
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (r : ℕ → ℕ) (W : ∀ _ : ↥D₀, ℕ → Fin 4 → (↥(B) →ᵇ V))
        (p : ∀ _ : ↥D₀, Fin 4 → (↥(B) →ᵇ V)),
        StrictMono r ∧ StrictMono (s ∘ r) ∧
        SameFinitePhysicalAtlas S (fun i : ↥D₀ => i.val)
          (fun i => A i.val) (fun i => L i.val) (fun i => t i.val) (fun i => α i.val)
          (fun i => a i.val) (fun i => Us i.val) (s ∘ r) (fun i => O i.val) ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (B),
          ∀ hx : x ∈ B, W i n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
        (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) ∧
        (∀ i, ∃ D : ℝ, 0 ≤ D ∧
          (∀ n j (x y : ↥(B)), ‖W i n j x‖ ≤ D ∧
            ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
          ∀ j (x y : ↥(B)), ‖p i j x‖ ≤ D ∧
            ‖p i j x - p i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
        ∀ (i : ↥D₀) (J : Set E4) (hJ : J ⊆ B),
          let X : ↥J → ↥(B) := fun x => ⟨x.1,hJ x.2⟩
          ∃ (u : ℕ → Fin 4 → (↥J →ᵇ V)) (v : Fin 4 → (↥J →ᵇ V)),
            (∀ n j x, u n j x = W i n j (X x)) ∧ (∀ j x, v j x = p i j (X x)) ∧
            (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict J,
              ∀ hx : x ∈ J, u n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
            (∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v j))) ∧
            ∀ (t : ℕ → ℕ), StrictMono t →
              ∀ j, Tendsto (fun n => u (t n) j) atTop (𝓝 (v j))
  ) := by
  intro m basisColor
  have initial :=
    the_same_original_weak_curvature_gives_a_countable_gauged_cover_with_all_compact_limits_and_triples.{u}
      m basisColor
  refine Exists.elim initial (fun X xData => ?_)
  refine Exists.elim xData (fun tr trData => ?_)
  refine Exists.elim trData (fun δ deltaData => ?_)
  refine Exists.elim deltaData (fun C₀ cData => ?_)
  refine Exists.elim cData (fun E₁ eData => ?_)
  refine Exists.elim eData (fun Q qData => ?_)
  refine Exists.elim qData (fun C₃ c3Data => ?_)
  refine Exists.elim c3Data (fun C₆ c6Data => ?_)
  refine Exists.elim c6Data (fun C_sec data => ?_)
  have constants := data.2.2.2
  have bounds := constants.2.2.2.2
  refine ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
    data.1, data.2.1, data.2.2.1, constants.1, constants.2.1, constants.2.2.1,
    constants.2.2.2.1, bounds.1, bounds.2.1, bounds.2.2.1, ?_⟩
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  have physical :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  intro P I C χ T ctr valid ord ell base valid₀ proj
  refine Exists.elim physical (fun R radiusData => ?_)
  refine Exists.elim radiusData (fun sgn₀ signData => ?_)
  refine Exists.elim signData (fun g metricData => ?_)
  refine Exists.elim metricData (fun A rowData => ?_)
  refine Exists.elim rowData (fun D jetData => ?_)
  refine Exists.elim jetData (fun L linearData => ?_)
  refine Exists.elim linearData (fun t scaleData => ?_)
  refine Exists.elim scaleData (fun α chartData => ?_)
  refine Exists.elim chartData (fun ρ coreData => ?_)
  refine Exists.elim coreData (fun vs gaugeData => ?_)
  refine Exists.elim gaugeData (fun Us unitaryData => ?_)
  refine Exists.elim unitaryData (fun as_ selected => ?_)
  refine ⟨R, sgn₀, g, A, D, L, t, α, ρ, vs, Us, as_, selected.1, ?_⟩
  intro B₀ V₀ q lifts
  refine Exists.elim selected.2 (fun O windowData => ?_)
  refine Exists.elim windowData (fun D₀ coverData => ?_)
  have compactData := coverData.2.2.2
  have hlifts := compactData.2.1
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, hlifts, ?_⟩
  intro s hs
  refine Exists.elim (compactData.2.2 s hs) (fun r rData => ?_)
  refine Exists.elim rData (fun W wData => ?_)
  refine Exists.elim wData (fun p samples => ?_)
  refine ⟨r, W, p, samples.1, samples.2.1, ?_, samples.2.2.2⟩
  have hatlas := samples.2.2.1
  unfold SamePhysicalAtlasLimits at hatlas
  unfold SameFinitePhysicalAtlas
  refine Exists.elim hatlas (fun Λ atlas => ?_)
  have horient := atlas.2.1
  have hcover := atlas.2.2.2.1
  have rest := atlas.2.2.2.2
  have hgeom := rest.2.1
  refine ⟨Λ, atlas.1, horient, atlas.2.2.1, hcover, ?_, rest⟩
  refine Exists.elim rest.2.2.2.2.2 (fun hKO _ => ?_)
  let orient := fun i j : ↥D₀ =>
    ∀ a : P, i.val = .inl a → ∃ b : P, j.val = .inl b
  let src := fun e : ↥Λ => e.val.1.1
  let dst := fun e : ↥Λ => e.val.1.2
  let change := fun e : ↥Λ => e.val.2.1.1
  let inner := fun e : ↥Λ => Metric.closedBall e.val.2.2.1 e.val.2.2.2
  let outer := fun e : ↥Λ => Metric.ball e.val.2.2.1 (2 * e.val.2.2.2)
  refine finite_buffers_for_physical_lifts B₀ (fun i : ↥D₀ => q i.val)
    (fun i => O i.val) (fun i => V₀ i.val) src dst orient change inner outer
    (fun i => (coverData.1 i.val).2.2.1) (fun i => (hlifts i.val).1)
    ?_ hKO ?_ (fun e => (horient e).2.2) hcover
  · intro i j Z hZ hleft
    have h := (hlifts i.val).2.2.2 Z hZ hleft
    exact ⟨h.1, h.2.1, h.2.2.2 j.val⟩
  · intro e
    have h := (hgeom e).2.2.2
    exact ⟨h.1, h.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts
