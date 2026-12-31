import KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalTheActualOrdinaryWeakConnectionDifferenceHasItsTrueScaledExteriorReadInTheReferenceFrame
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1300000000
set_option maxRecDepth 184000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ManifoldConnections
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces (sameNativeWeakCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration
open OriginalTheActualOrdinaryWeakConnectionDifferenceHasItsTrueScaledExteriorReadInTheReferenceFrame
open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
open OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
open private alternatingPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private smooth_compact_native_slot_memLp integrable_restricted_scalar_test
  actual_recovered_smooth_row_scalar_weak actual_metric_christoffel_lower_indices from
  KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
open private coefficient_on_the_same_lift from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open private cover_bracket from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSolvedTranslatedConnectionSuppliesItsWholeUnscaledAffineWeakRows

universe u

private abbrev X4 := Model 4
private abbrev Color := ASDAdjoint.AdjointModel

private theorem reconstruct_each_row (T : X4 [×1]→L[ℝ] Color)
    (a : Fin 4 → Color) (h : ∀ j, T (fun _ => S4StereographicMetric.basis j) = a j)
    (v : X4) : T (fun _ => v) = ∑ j : Fin 4, v.ofLp j • a j := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  have hB : (∑ j : Fin 4, v.ofLp j • S4StereographicMetric.basis j) = v := by
    simpa only [B, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      S4StereographicMetric.basis] using B.sum_repr v
  let Q : X4 →L[ℝ] Color := (continuousMultilinearCurryFin1 ℝ X4 Color) T
  have hq (w : X4) : Q w = T (fun _ => w) := rfl
  calc
    T (fun _ => v) = Q v := (hq v).symm
    _ = Q (∑ j : Fin 4, v.ofLp j • S4StereographicMetric.basis j) := by rw [hB]
    _ = ∑ j : Fin 4, Q (v.ofLp j • S4StereographicMetric.basis j) := by rw [map_sum]
    _ = ∑ j : Fin 4, v.ofLp j • Q (S4StereographicMetric.basis j) := by simp only [map_smul]
    _ = _ := by simp only [hq, h]

private theorem subtract_smooth_reference (K O W : Set X4)
    (hK : IsCompact K) (hOW : O ⊆ K) (hKW : K ⊆ W) (hW : IsOpen W)
    (r a : Fin 4 → X4 → Color) (d : Fin 4 → Fin 4 → X4 → Color)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) W)
    (hA : OriginalNativeAffineWeakRows K O
      (fun j z => r j z + a j z)
      (fun i j z => fderiv ℝ (r j) z (S4StereographicMetric.basis i) + d i j z))
    (h4 : ∀ j, MemLp (fun z => r j z + a j z) 4 (volume.restrict K)) :
    OriginalNativeAffineWeakRows K O a d ∧
      ∀ j, MemLp (a j) 4 ((volume : Measure X4).restrict K) := by
  let μ : Measure X4 := volume.restrict K
  let e := S4StereographicMetric.basis
  let A : Fin 4 → X4 → Color := fun j z => r j z + a j z
  let D : Fin 4 → Fin 4 → X4 → Color := fun i j z => fderiv ℝ (r j) z (e i) + d i j z
  have hR (p : ℝ≥0∞) (j : Fin 4) : MemLp (r j) p μ :=
    smooth_compact_native_slot_memLp p hK ((hr j).continuousOn.mono hKW)
  have hD (i j : Fin 4) : MemLp (fun z => fderiv ℝ (r j) z (e i)) 2 μ :=
    smooth_compact_native_slot_memLp 2 hK
      ((((hr j).continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const).mono hKW)
  have eqA (j : Fin 4) : a j = fun z => A j z - r j z := by
    funext z
    dsimp [A]
    abel
  have eqD (i j : Fin 4) : d i j = fun z => D i j z - fderiv ℝ (r j) z (e i) := by
    funext z
    dsimp [D]
    abel
  refine ⟨⟨fun j => ?_,fun i j => ?_,?_⟩,fun j => ?_⟩
  · rw [eqA j]
    exact (hA.1 j).sub (hR 2 j)
  · rw [eqD i j]
    exact (hA.2.1 i j).sub (hD i j)
  · intro φ hφ hc hs i j
    let δ := fun z => fderiv ℝ φ z (e i)
    have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsK := hs.trans hOW
    have htK : tsupport δ ⊆ K := (tsupport_fderiv_apply_subset ℝ (e i)).trans hsK
    have hWhole := actual_recovered_smooth_row_scalar_weak hW (hr j) (e i) φ hφ hc (hsK.trans hKW)
    have hEqμ (u : X4 → ℝ) (g : X4 → Color) (hs : tsupport u ⊆ K) :
        (∫ z, u z • g z ∂μ) = ∫ z, u z • g z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h),zero_smul]
    have hSmooth : (∫ z, φ z • fderiv ℝ (r j) z (e i) ∂μ) =
        -(∫ z, δ z • r j z ∂μ) := by
      rw [hEqμ φ _ hsK, hEqμ δ _ htK]
      exact hWhole
    change (∫ z, φ z • d i j z ∂μ) = -(∫ z, δ z • a j z ∂μ)
    rw [eqD i j, eqA j]
    simp only [smul_sub]
    rw [integral_sub (integrable_restricted_scalar_test hK (hA.2.1 i j) hφ.continuous)
      (integrable_restricted_scalar_test hK (hD i j) hφ.continuous),
      integral_sub (integrable_restricted_scalar_test hK (hA.1 j) hδ)
        (integrable_restricted_scalar_test hK (hR 2 j) hδ),
      hA.2.2 φ hφ hc hs i j, hSmooth]
    abel
  · rw [eqA j]
    exact (h4 j).sub (hR 4 j)

private theorem whole_native_curvature_witness :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    S.GeometryConditions → ∀ (x : S.Configuration) (R : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val R →
      ∃ F : ASDClosedGraph.TwoForm E, sameNativeWeakCurvature S x F := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro hG x R hR
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace S.measure p k)) =
      ASDDomains.SobolevJetSet E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
  let x' : X 1 (S.order - 1) :=
    ⟨x.val, (Set.ext_iff.mp (hX 1 (S.order - 1)) x.val).2 x.property⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,values⟩ :=
    the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment S hG X hX
  obtain ⟨a, da, q, ha, _, hw, _, haltern, hEq⟩ := values x'
  let Z : ASDClosedGraph.TwoForm E := fun p => R p + alternatingPair (q p) (haltern p)
  refine ⟨Z, a, da, R, ?_, hw, hR, ?_⟩
  · exact ha
  · change ∀ᵐ p ∂S.measure, ∀ (v w : TangentSpace (𝓡 4) p) (s : E.Fiber p),
      ASDAdjoint.AdjointFiber.toEnd _ (Z p ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (R p ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da p ![v,w] - da p ![w,v]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (a p ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (a p ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a p ![w]) (ASDAdjoint.AdjointFiber.toEnd _ (a p ![v]) s)
    filter_upwards [hEq] with p hp
    intro v w s
    have hAdd (y z : ASDAdjoint.Fiber E p) :
        ASDAdjoint.AdjointFiber.toEnd _ (y + z) s =
          ASDAdjoint.AdjointFiber.toEnd _ y s + ASDAdjoint.AdjointFiber.toEnd _ z s := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (R p ![v,w] + q p ![v,w]) s = _
    rw [hp v w, hAdd, hAdd, original_adjoint_commutator_toEnd_apply]
    abel

theorem the_same_solved_end_connection_and_true_shifted_curvature_supply_both_whole_unit_ball_weak_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let F := ASDClosedGraph.TwoForm E
    let Phys := fun (x : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g S.measure S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) x A
    let I := P ⊕ Completion.Surface disk
    let Ch := fun s => S.atlas.charts s
    let χ := fun q : P => extChartAt (𝓡 4) q
    let ctr := Sum.elim (fun q : P => χ q q)
      (fun s => (Ch s).chart.chart.symm (Completion.surfaceMap disk s))
    let valid := Sum.elim (fun q : P => AdjointTensorChartReadout.chartDomain E J q)
      (fun s => ASDGeometry.uniformizingSource G ν (Ch s).chart)
    let proj := Sum.elim (fun (q : P) (z : Model 4) => ((χ q).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (Ch s).chart)
    let dom := Sum.elim (fun q : P => AdjointTensorChartReadout.chartDomain E J q)
      (fun s => atCover S s)
    let e := S4StereographicMetric.basis
    let V := ASDAdjoint.AdjointModel
    let read₁ := fun (i : I) (A : H) (z : Model 4) => Sum.elim
      (fun q : P => (continuousMultilinearCurryFin1 ℝ (Model 4) V).symm (anchoredHomRead V q A z))
      (fun s => originalActualOffAxisCoverTensor E J (Ch s) 1 A z) i
    let row := fun (i : I) (Y : F) (z : Model 4) (j l : Fin 4) =>
      Sum.elim
        (fun q : P => (trivializationAt V (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ
          ((χ q).symm z) (Y ((χ q).symm z) ![chartFrame q z j,chartFrame q z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ j l else 0) i
    0 < ν → S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
    ∀ (side : Bool),
      let Em := ASDGeometry.openEndMap (d := disk) side
      let h := actualCompletedHeight disk
      let U := {p : P | p.val ∈ Set.range Em ∧ 1 < h p.val}
      let mid := {p : P | p ∈ U ∧ 5/2 < h p.val ∧ h p.val < 129/32}
      ∀ (t : ℝ) (ht : 0 ≤ t) (f : OpenPartialHomeomorph P P),
        f.source = U → MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ p ∈ U, ∀ (v w : TangentSpace (𝓡 4) p), g.tensor p v w = g.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p v) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p w)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Em z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G side z hz)).val = Em (originalCylinderTimeShift t ht z)) →
        (let push : P → P := by classical exact U.piecewise f id
         MeasurePreserving push (S.measure.restrict U) (S.measure.restrict f.target)) →
      ∀ (u x : S.Configuration) (A B : H) (F₀ Y₀ : F) (c : ℝ),
        0 < c → Phys u A → Phys x B → sameNativeWeakCurvature S u F₀ →
        (∀ p ∈ mid, B p = c • originalActualAdjointTensorPullback E J side f A p) →
        (∀ p ∈ mid, ∀ v, Y₀ p v = c • originalActualAdjointTensorPullback E J side f
          (fun q => (F₀ q).toContinuousMultilinearMap) p v) →
      ∀ (i : I) (R : ℝ) (r : Fin 4 → Model 4 → V) (α : Model 4 ≃ₜ Model 4)
        (L : Model 4 ≃L[ℝ] Model 4),
        let W := Metric.ball (ctr i) R
        let B₁ := Metric.ball (0 : Model 4) 1
        let K := α '' Metric.closedBall (0 : Model 4) 1
        0 < R → Metric.closedBall (ctr i) R ⊆ valid i → K ⊆ W →
        (∀ z, α z = ctr i + L z) →
        (∀ z ∈ K, proj i z ∈ Set.range Em ∧ 5/2 < h (proj i z) ∧ h (proj i z) < 129/32) →
        (Sum.elim
          (fun q : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
            b.repr (bracket (r j z) (b l)) o =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b q j o l z)
          (fun s => ASDGeometry.normalProjection (ctr i) = 0 ∧
            ∃ C : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (Ch s) J S.reference.val.val S.nativeAdjoint C ∧
              ∀ j z, z ∈ W → bracket (r j z) = C z (e j)) i) →
        ∃ (a : Fin 4 → Model 4 → V) (d : Fin 4 → Fin 4 → Model 4 → V),
          OriginalNativeAffineWeakRows K (α '' B₁) a d ∧
          (∀ j, MemLp (a j) 4 ((volume : Measure (Model 4)).restrict K)) ∧
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₁, α z ∈ dom i ∧
            (∀ j, read₁ i B (α z) (fun _ => L (e j)) =
              ∑ l : Fin 4, (L (e j)).ofLp l • a l (α z)) ∧
            ∀ j l : Fin 4, row i Y₀ (α z) j l =
              d j l (α z) - d l j (α z) + bracket (r j (α z)) (a l (α z)) -
                bracket (r l (α z)) (a j (α z)) + c⁻¹ • bracket (a j (α z)) (a l (α z))
 := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g b k H F Phys I Ch χ ctr valid proj dom e V read₁ row hν hG hm hflat hk side Em h U mid
    t ht f hsource hmaps hf hfi hmetric hshift hpres u x A B F₀ Y₀ c hc hA hB hF₀ hBmid hY₀
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let Weak := fun (a : H) (d : ASDAdjoint.CovariantTensor E 2) =>
    CovariantWeakSobolev.WeakCovariantDerivative V g S.nativeAdjoint.val b a d
  let EqAt := fun (a : H) (d : ASDAdjoint.CovariantTensor E 2) (p : P) =>
    ∀ v w : TangentSpace (𝓡 4) p, Y₀ p ![v,w] = d p ![v,w] - d p ![w,v] +
      c⁻¹ • originalAdjointCommutator (E.Fiber p) (a p ![v]) (a p ![w])
  obtain ⟨Y, hY, hNative⟩ :=
    one_genuine_pullback_two_form_is_the_normalized_curvature_for_every_weak_realization_on_the_whole_open_middle_band
      S hG hm hflat hk side t ht f hsource hmaps hf hfi hmetric hshift hpres u x A B F₀ c hc
        hA hB hF₀ hBmid
  have hH : Continuous (fun p : P => h p.val) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hUOpen : IsOpen U := by
    have hEm : Topology.IsOpenEmbedding Em := by
      cases side
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact (hEm.isOpen_range.preimage continuous_subtype_val).inter
      (isOpen_lt continuous_const hH)
  have hMeasMid : MeasurableSet mid :=
    (hUOpen.inter ((isOpen_lt continuous_const hH).inter
      (isOpen_lt hH continuous_const))).measurableSet
  have hReadBand (a : H) (d : ASDAdjoint.CovariantTensor E 2)
      (ha : Phys x a) (hd : Weak a d) :
      ∀ᵐ p ∂S.measure, a p = B p ∧ (p ∈ mid → EqAt a d p) := by
    obtain ⟨hSame,hCurv⟩ := hNative a d ha hd
    have hLocal : ∀ᵐ p ∂S.measure.restrict mid, EqAt a d p := by
      filter_upwards [ae_restrict_mem hMeasMid, hCurv] with p hp hh
      intro v w
      exact ((hY₀ p hp _).trans (hY p hp _).symm).trans (hh v w)
    exact hSame.and ((ae_restrict_iff' hMeasMid).mp hLocal)
  intro i R r α L W B₁ K hR hValid hKW hAff hBand hReference
  have hK : IsCompact K := (isCompact_closedBall (0 : X4) 1).image α.continuous
  have hO : IsOpen (α '' B₁) := α.isOpenMap _ Metric.isOpen_ball
  have hOK : α '' B₁ ⊆ K := Set.image_mono Metric.ball_subset_closedBall
  have hKB : K ⊆ Metric.closedBall (ctr i) R := hKW.trans Metric.ball_subset_closedBall
  have hMapK : ∀ᵐ z ∂(volume : Measure X4).restrict B₁, α z ∈ K := by
    filter_upwards [ae_restrict_mem (s := B₁) Metric.isOpen_ball.measurableSet] with z hz
    exact hOK ⟨z,hz,rfl⟩
  have hKAff : (fun z : X4 => ctr i + L z) '' Metric.closedBall (0 : X4) 1 ⊆ W := by
    simpa only [← hAff] using hKW
  have hMidPoint (p : P) (hp : p.val ∈ Set.range Em ∧ 5/2 < h p.val ∧ h p.val < 129/32) :
      p ∈ mid := ⟨⟨hp.1, by linarith only [hp.2.1]⟩, hp.2⟩
  have hPull (Q : X4 → Prop)
      (hQ : ∀ᵐ z ∂(volume : Measure X4).restrict B₁, Q (ctr i + L z)) :
      ∀ᵐ z ∂(volume : Measure X4).restrict B₁, Q (α z) := by
    filter_upwards [hQ] with z hz
    rw [hAff z]
    exact hz
  cases i with
  | inl q =>
    obtain ⟨a, da, ha, hw, _, _⟩ :=
      every_local_adjoint_derivative_passing_the_true_open_tests_is_the_same_first_native_slot S hG hk x
    obtain ⟨aa,dd,hRows,h4,hAt⟩ :=
      all_ordinary_weak_first_rows_read_the_scaled_exterior_derivative_and_every_bracket_in_the_same_physical_frame
        S hG q x a da ha hw K (α '' B₁) hK (hKB.trans hValid) hO hOK
    have hRead := hPull (fun w =>
      a ((χ q).symm w) = B ((χ q).symm w) ∧
        ((χ q).symm w ∈ mid → EqAt a da ((χ q).symm w)))
      ((every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points
        S hG _ (hReadBand a da ha hw)).1 q R L B₁ (fun z hz => (hValid hz).1)
          hKAff Metric.ball_subset_closedBall)
    refine ⟨aa,dd,hRows,h4,?_⟩
    filter_upwards [hMapK,hRead] with z hz hq
    have hDom := hValid (hKB hz)
    have hMid : (χ q).symm (α z) ∈ mid := hMidPoint _ (hBand (α z) hz)
    obtain ⟨hValue,hEq⟩ := hq
    refine ⟨hDom, ?_, ?_⟩
    · intro j
      apply reconstruct_each_row
      intro l
      change anchoredHomRead V q B (α z) (e l) = aa l (α z)
      let p : P := (χ q).symm (α z)
      change a p = B p at hValue
      let pointRead (T : TangentSpace (𝓡 4) p [×1]→L[ℝ] ASDAdjoint.Fiber E p) : V :=
        (((trivializationAt V (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ p).comp
          (((ContinuousMultilinearMap.ofSubsingleton ℝ
            (TangentSpace (𝓡 4) p) (ASDAdjoint.Fiber E p) (0 : Fin 1)).symm T).comp
              ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ p))) (e l)
      change pointRead (B p) = aa l (α z)
      have hv : pointRead (a p) = aa l (α z) := ((hAt _ hDom).1 l).symm
      exact (congrArg pointRead hValue.symm).trans hv
    · intro j l
      exact (hAt _ hDom).2 r (hReference _ (hKW hz)) c⁻¹ Y₀ (hEq hMid) j l
  | inr s =>
    obtain ⟨hCenter, C₁, hC₁, hCoeff⟩ := hReference
    have hSourceWeak := hF₀
    obtain ⟨_,_,R₀,_,_,hR₀,_⟩ := hSourceWeak
    obtain ⟨F₁,hF₁⟩ := whole_native_curvature_witness S hG x R₀ hR₀
    obtain ⟨a, da, _, BC, Rec, ha, hw, _, _, hBC, _, _, hTotal, hFour, _⟩ :=
      the_same_completed_configuration_supplies_its_actual_native_flat_weak_core S hG x F₁ hF₁
        s (ctr (.inr s)) R hCenter hR hValid K (α '' B₁) ∅ (fun _ => (1 : ℝ))
        hK hKW hO hOK (empty_subset _) continuous_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        (fun _ _ => rfl)
    let C := Ch s
    let D := atCover S s
    let η := S.metricData.normalConnections s
    let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s) η (hG.metric.2.1.2.1 s)
    let Γ := originalCoverChristoffelLinear gC
    let aCov := originalActualOffAxisCoverTensor E J C 1 a
    let dCov := originalActualOffAxisCoverTensor E J C 2 da
    let aa : Fin 4 → X4 → V := fun j z => aCov z ![e j]
    let dd : Fin 4 → Fin 4 → X4 → V := fun i j z =>
      dCov z ![e i,e j] - BC z (e i) (aa j z) +
        ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • aa l z
    let rr : Fin 4 → X4 → V := fun j z => Rec (BC z (e j))
    have hSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (rr j) W :=
      Rec.contDiff.comp_contDiffOn ((hBC.1.mono (Metric.ball_subset_closedBall.trans hValid)).clm_apply
        contDiffOn_const)
    have hdTot (j l : Fin 4) (z : X4) :
        fderiv ℝ (rr l) z (e j) + dd j l z =
          fderiv ℝ (rr l) z (e j) + dCov z ![e j,e l] - BC z (e j) (aa l z) +
            ∑ m : Fin 4, (Γ z (e j) (e l)).ofLp m • aa m z := by
      dsimp [dd]
      abel
    have hTot : OriginalNativeAffineWeakRows K (α '' B₁)
        (fun j z => rr j z + aa j z)
        (fun i j z => fderiv ℝ (rr j) z (e i) + dd i j z) := by
      simp_rw [hdTot]
      exact hTotal
    obtain ⟨hRows,h4⟩ := subtract_smooth_reference K (α '' B₁) W hK hOK hKW
      Metric.isOpen_ball rr aa dd hSmooth hTot hFour
    let Q (w : X4) : Prop := ∃ hd : w ∈ D,
      let p := ASDAdjoint.coverPoint ν C.chart ⟨w,hd⟩
      a p = B p ∧ (p ∈ mid → EqAt a da p)
    have hRead := hPull Q
      ((every_actual_physical_full_measure_property_holds_on_both_normalized_lifts_with_the_literal_full_cover_points
        S hG _ (hReadBand a da ha hw)).2 s (ctr (.inr s)) R L B₁ hCenter hR hValid
          hKAff Metric.ball_subset_closedBall)
    refine ⟨aa,dd,hRows,h4,?_⟩
    filter_upwards [hMapK,hRead] with z hz hq
    obtain ⟨hzD,hSame,hEq⟩ := hq
    let z' : D := ⟨α z,hzD⟩
    let p := ASDAdjoint.coverPoint ν C.chart z'
    change a p = B p at hSame
    change p ∈ mid → EqAt a da p at hEq
    have hMid : p ∈ mid := hMidPoint _ (hBand (α z) hz)
    have hFrameEq : BC (α z) = C₁ (α z) :=
      coefficient_on_the_same_lift S C BC C₁ hBC hC₁ z'
    have hConn (j : Fin 4) : BC (α z) (e j) = bracket (r j (α z)) := by
      rw [hFrameEq, ← hCoeff j _ (hKW hz)]
    have hs (ws : Fin 1 → X4) : aCov (α z) ws =
        originalActualOffAxisCoverTensor E J C 1 B (α z) ws := by
      rw [original_actual_off_axis_cover_tensor_full_value E J C 1 a z' ws,
        original_actual_off_axis_cover_tensor_full_value E J C 1 B z' ws]
      change (C.fiberIsometry z') (a p _) = (C.fiberIsometry z') (B p _)
      rw [hSame]
    refine ⟨hzD, ?_, ?_⟩
    · intro j
      change originalActualOffAxisCoverTensor E J C 1 B (α z) (fun _ => L (e j)) = _
      rw [← hs]
      apply reconstruct_each_row
      intro l
      have eq : (fun _ : Fin 1 => e l) = ![e l] := by funext i; fin_cases i; rfl
      rw [eq]
    · intro j l
      let v (m : Fin 4) := ASDAdjoint.coverTangent ν C.chart z' (e m)
      let ϕ := C.fiberIsometry z'
      have hAread (m : Fin 4) : aa m (α z) = ϕ (a p ![v m]) := by
        have hv := original_actual_off_axis_cover_tensor_full_value E J C 1 a z' ![e m]
        have eq : (fun i => ASDAdjoint.coverTangent ν C.chart z' (![e m] i)) = ![v m] := by
          funext i; fin_cases i; rfl
        simpa only [aa, aCov, eq] using hv
      have hDread (m n : Fin 4) : dCov (α z) ![e m,e n] = ϕ (da p ![v m,v n]) := by
        have hv := original_actual_off_axis_cover_tensor_full_value E J C 2 da z' ![e m,e n]
        have eq : (fun i => ASDAdjoint.coverTangent ν C.chart z' (![e m,e n] i)) = ![v m,v n] := by
          funext i; fin_cases i <;> rfl
        simpa only [dCov, eq] using hv
      change (if hd : α z ∈ D then actualOrdered S s Y₀ ⟨α z,hd⟩ j l else 0) = _
      rw [dite_eq_left hzD]
      change ϕ (Y₀ p ![v j,v l]) = _
      have hCurv := hEq hMid (v j) (v l)
      rw [hCurv, map_add, map_sub, map_smul, cover_bracket, ← hAread, ← hAread, ← hDread, ← hDread]
      unfold dd
      rw [hConn j,hConn l,actual_metric_christoffel_lower_indices gC (α z) (e j) (e l)]
      abel
end KnotHolonomy.ProofExecution20261113.OriginalSameSolvedTranslatedConnectionSuppliesItsWholeUnscaledAffineWeakRows
