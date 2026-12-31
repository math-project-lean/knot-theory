import KnotHolonomy.ProofExecution20261113.OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres
import KnotHolonomy.ProofExecution20261113.OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped _root_.Topology ContDiff MeasureTheory ENNReal Matrix Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
open OriginalRadialTestDensityRetainsItsSignedFrameDeterminant
open OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient
open OriginalPositiveRadialChartReadsTheActualRelativeDensity
open OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows

open scoped Classical
open CompletionOrientedNormalFrame ASDNormalConventions
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity
open OriginalNormalFibresKeepTheActualSurfaceChartSign
open OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns

open OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres
open OriginalASDLinearizationToNativeFredholm
open OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheHorizontalCoefficientVanishesAboveTheCore

universe u

open private horizontal_recovers_scalar from
  KnotHolonomy.ProofExecution20261113.OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
open private coordinateTests from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

/-- The actual bundle has a nonzero vector at each complement point.
Use a local unitary frame at the point itself, with no global section. -/
private theorem nonzeroFiber :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ q : ASDGeometry.Complement G, ∃ e : E.Fiber q, e ≠ 0 := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro q
  let F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model :=
    HermitianLocalUnitaryFrame.localUnitaryFrame E q.val q.val
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  refine ⟨F.symm (b 0), ?_⟩
  intro h
  apply b.ne_zero 0
  apply F.symm.injective
  exact h.trans (map_zero F.symm).symm

/-- A single vanishing horizontal entry suffices on a unit cutoff
chart. The residue squares to minus the identity on the same fiber. -/
private theorem horizontalZero
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (T : ASDAdjoint.AdjointFiber V) (H₀ : V →L[ℂ] V) (k : ℝ)
    (hsq : H₀ ^ 2 = -1)
    (h01 : ASDAdjoint.AdjointFiber.toEnd V T = k • H₀)
    (hne : ∃ e : V, e ≠ 0) (hz : T = 0) : k = 0 := by
  obtain ⟨e, he⟩ := hne
  exact ((horizontal_recovers_scalar T H₀ k hsq h01).2.2 e he).mp hz

/-- High chart points contribute zero for arbitrary scalar slopes.
In particular the radial formula may be specialized to either convention
for a cutoff derivative without differentiating the high test. -/
private theorem highProducts
    (j J omega s r k ε : ℝ) (hj : j = 0) (hk : k = 0) :
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * k
    j * J = c ∧ j = c / J ∧
    j * |J| = c * ε ∧ |j| * |J| = |c| ∧
    |c * ε| = |c| ∧
    j = (c * ε) / |J| ∧ j * |J| * ε = c ∧
    j * |J| * r = omega / (4 * Real.pi ^ 2) * s * k * ε ∧
    |j| * |J| * r = |omega / (4 * Real.pi ^ 2) * s * k| ∧
    2 * Real.pi * (j * |J| * r) = omega / (2 * Real.pi) * s * k * ε ∧
    2 * Real.pi * (|j| * |J| * r) = |omega / (2 * Real.pi) * s * k| ∧
    ∀ η : ℝ → ℝ,
      let c₀ := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * k
      j * |J| = c₀ * ε ∧ j * |J| = -c₀ * ε := by
  intro c
  simp [c, hj, hk]

/-- The ambient input is read in the chosen chart, with a coefficient
depending on its base alone. In particular no comparison between arbitrary
curvature witnesses in distinct charts is needed. -/
theorem theHorizontalCoefficientVanishesAboveTheCore :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2
    letI := G.surfaceCharts; letI := G.surfaceManifold
    S.GeometryConditions →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E)
      (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    (∀ q : ASDGeometry.Complement G, 1 < actualCompletedHeight d q.val → FA q = 0) →
    let M := Completion.Ambient d
    let D' := S.metricData.normalCharts
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  ∀ K₀ : Completion.Surface d → Model 2 → ℝ,
  (∀ t : Completion.Surface d,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  (∀ t, ∀ x ∈ W t, 1 < H (L₀ t x) →
    k t x = 0 ∧ K₀ t x = omega * normalCurvatureRead (S.metricData.normalConnections t) x) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source, 1 < H ((D' t).chart z) →
    k t (baseCoordinates z) = 0 ∧
    ∀ᶠ w in 𝓝 z, k t (baseCoordinates w) = 0) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source, k t (baseCoordinates z) ≠ 0 →
    H ((D' t).chart z) ≤ 1 ∧ H (L₀ t (baseCoordinates z)) ≤ 1) ∧
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  ∀ (t : Completion.Surface d) (q₀ : ASDGeometry.Complement G),
  let C := D' t
  let χ := surfaceChart d t
  let T := fun x => G.surfaceOrientation.topForm (χ x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let Z := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ : Model 4 → ASDGeometry.Complement G := fun z =>
    if h : z ∈ Z then normalChartPoint G C z h.1 h.2 else q₀
  let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
  let A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z i l =>
      (ASDGeometry.tangentCoordinates G (τ z) (v z l)).ofLp i
  let J := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z) * (A z).det
  let ε := fun z => Real.sign (T (baseCoordinates z))
  let F := fun z => k t (baseCoordinates z)
  (∀ z ∈ Z, 1 < H (C.chart z) →
    let r := normalRadius z
    let p := τ z
    let x := baseCoordinates z
    x ∈ W t ∧ 0 < r ∧ p.val = C.chart z ∧
    H (L₀ t x) = H p.val ∧ FA p = 0 ∧ F z = 0 ∧ j p = 0 ∧
    ∀ s : ℝ,
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F z
    j p * J z = c ∧ j p = c / J z ∧
    j p * |J z| = c * ε z ∧ |j p| * |J z| = |c| ∧
    |c * ε z| = |c| ∧
    j p = (c * ε z) / |J z| ∧ j p * |J z| * ε z = c ∧
    j p * |J z| * r = omega / (4 * Real.pi ^ 2) * s * F z * ε z ∧
    |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * s * F z| ∧
    2 * Real.pi * (j p * |J z| * r) = omega / (2 * Real.pi) * s * F z * ε z ∧
    2 * Real.pi * (|j p| * |J z| * r) = |omega / (2 * Real.pi) * s * F z| ∧
    ∀ η : ℝ → ℝ,
      let c₀ := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F z
      j p * |J z| = c₀ * ε z ∧ j p * |J z| = -c₀ * ε z) ∧
  ∀ (D : Set (Model 4)), MeasurableSet D → D ⊆ Z →
  ∀ slope : Model 4 → ℝ,
  let c := fun z => omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) * F z
  (∀ z ∈ D, H (C.chart z) ≤ 1 →
    j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z|) →
  (∀ z ∈ D, j (τ z) * |J z| = c z * ε z ∧
    |j (τ z)| * |J z| = |c z| ∧ |c z * ε z| = |c z|) ∧
  ∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (j (τ z) * |J z|)) = (∫ z in D, f z * (c z * ε z)) ∧
    (∫ z in D, |f z| * (|j (τ z)| * |J z|)) = (∫ z in D, |f z| * |c z|) := by
  intro K d ν omega S G E R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro hg B FA hFA hhigh M D' W s P O L₀ hs hW hid hL hsrc hread H hend V' ho hsub K₀ hamb k
  obtain ⟨hnear, hproj, hsmall⟩ :=
    highSurfacePointsHaveArbitrarilySmallHighPuncturedFibres G D' W s P O L₀
      hs hW hid hL hsrc hread hend V' ho hsub
  obtain ⟨F', _, huniq, hlocal⟩ :=
    unit_cutoff_curvature_has_its_actual_six_residue_components S hg
  have hsame : FA = F' := huniq FA hFA
  have hbase (t : Completion.Surface d) (x : Model 2) (hx : x ∈ W t)
      (hh : 1 < H (L₀ t x)) : k t x = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, z, hz, hn, he, _, _, hV, ht, _⟩ :=
      (hsmall t x hx hh).2.2 s hs
    let C := D' t
    let q := normalChartPoint G C z hz hn
    obtain ⟨hcut, hR, hA⟩ := hamb t z hz hn hV
    obtain ⟨H₀, hsq, _, _, _, h01, _⟩ :=
      hlocal t z hz hn hcut hR (K₀ t (baseCoordinates z)) hA
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
    have hz' : F' q = 0 := (congrFun hsame q).symm.trans (hhigh q ht)
    have hzero : F' q ![w 0,w 1] = 0 :=
      by rw [hz']; rfl
    have hvalue : k t (baseCoordinates z) = 0 :=
      horizontalZero (F' q ![w 0,w 1]) H₀ (k t (baseCoordinates z))
        hsq h01 (nonzeroFiber E q) hzero
    exact (congrArg (k t) he).symm.trans hvalue
  have hchart (t : Completion.Surface d) (z : Model 4) (hz : z ∈ (D' t).chart.source)
      (hh : 1 < H ((D' t).chart z)) : k t (baseCoordinates z) = 0 :=
    hbase t _ (hproj t z hz).1 (((hproj t z hz).2.2 hh).2.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x hx hh
    exact ⟨hbase t x hx hh, sub_eq_zero.mp (hbase t x hx hh)⟩
  · intro t z hz hh
    refine ⟨hchart t z hz hh, ?_⟩
    filter_upwards [hnear t z hz hh] with w hw
    exact hchart t w hw.1 hw.2.1
  · intro t z hz hn
    exact ⟨le_of_not_gt (fun hh => hn (hchart t z hz hh)),
      le_of_not_gt (fun hh => hn (hbase t _ (hproj t z hz).1 hh))⟩
  intro ψ j hj t q₀ C χ T Z τ E₄ v A J ε F
  have hpoint (z : Model 4) (hz : z ∈ Z) : (τ z).val = C.chart z := by
    have hτ : τ z = normalChartPoint G C z hz.1 hz.2 := dite_eq_left hz
    exact congrArg Subtype.val hτ
  have hzeros (z : Model 4) (hz : z ∈ Z) (hh : 1 < H (C.chart z)) :
      j (τ z) = 0 ∧ F z = 0 := by
    have ht : 1 < H (τ z).val := by rw [hpoint z hz]; exact hh
    exact ⟨hj _ ht, hchart t z hz.1 hh⟩
  constructor
  · intro z hz hh r p x
    have he : p.val = C.chart z := hpoint z hz
    have hp : 1 < H p.val := by rw [he]; exact hh
    have hn : normalProjection z ≠ 0 := fun h => hz.2 ((coordinateTests z).1.mp h)
    have hr : 0 < r := (norm_pos_iff.mpr hn).trans_eq (coordinateTests z).2
    have ht : H (L₀ t x) = H p.val :=
      ((hproj t z hz.1).2.2 hh).1.trans (congrArg H he.symm)
    obtain ⟨hjz, hF⟩ := hzeros z hz hh
    refine ⟨(hproj t z hz.1).1, hr, he, ht, hhigh p hp, hF, hjz, ?_⟩
    intro slope
    exact highProducts (j p) (J z) omega slope r (F z) (ε z) hjz hF
  intro D hm hD slope c hlow
  have hall (z : Model 4) (hz : z ∈ D) :
      j (τ z) * |J z| = c z * ε z ∧
      |j (τ z)| * |J z| = |c z| ∧ |c z * ε z| = |c z| := by
    rcases le_or_gt (H (C.chart z)) 1 with hl | hh
    · obtain ⟨he, ha⟩ := hlow z hz hl
      refine ⟨he, ha, ?_⟩
      rw [← he, abs_mul, abs_abs, ha]
    · obtain ⟨hjz, hF⟩ := hzeros z (hD hz) hh
      simp [c, hjz, hF]
  refine ⟨hall, ?_⟩
  intro f
  constructor
  · refine setIntegral_congr_fun hm ?_
    intro z hz
    exact congrArg (fun a => f z * a) (hall z hz).1
  · refine setIntegral_congr_fun hm ?_
    intro z hz
    exact congrArg (fun a => |f z| * a) (hall z hz).2.1

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientT2
    letI := G.surfaceCharts; letI := G.surfaceManifold
    S.GeometryConditions →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E)
      (FA : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
    (∀ q : ASDGeometry.Complement G, 1 < actualCompletedHeight d q.val → FA q = 0) →
    let M := Completion.Ambient d
    let D' := S.metricData.normalCharts
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  ∀ K₀ : Completion.Surface d → Model 2 → ℝ,
  (∀ t : Completion.Surface d,
    let C := D' t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V' →
      let q := normalChartPoint G C z hz hn
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
  let k := fun t x => K₀ t x - omega * normalCurvatureRead (S.metricData.normalConnections t) x
  (∀ t, ∀ x ∈ W t, 1 < H (L₀ t x) →
    k t x = 0 ∧ K₀ t x = omega * normalCurvatureRead (S.metricData.normalConnections t) x) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source, 1 < H ((D' t).chart z) →
    k t (baseCoordinates z) = 0 ∧
    ∀ᶠ w in 𝓝 z, k t (baseCoordinates w) = 0) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source, k t (baseCoordinates z) ≠ 0 →
    H ((D' t).chart z) ≤ 1 ∧ H (L₀ t (baseCoordinates z)) ≤ 1) ∧
  ∀ (ψ : ASDGeometry.Complement G → ℝ),
  let j := nativeRelativeDerivativeDensity S S.reference B ψ
  (∀ q : ASDGeometry.Complement G, 1 < H q.val → j q = 0) →
  ∀ (t : Completion.Surface d) (q₀ : ASDGeometry.Complement G),
  let C := D' t
  let χ := surfaceChart d t
  let T := fun x => G.surfaceOrientation.topForm (χ x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let Z := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
  let τ : Model 4 → ASDGeometry.Complement G := fun z =>
    if h : z ∈ Z then normalChartPoint G C z h.1 h.2 else q₀
  let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
  let A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z i l =>
      (ASDGeometry.tangentCoordinates G (τ z) (v z l)).ofLp i
  let J := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z) * (A z).det
  let ε := fun z => Real.sign (T (baseCoordinates z))
  let F := fun z => k t (baseCoordinates z)
  (∀ z ∈ Z, 1 < H (C.chart z) →
    let r := normalRadius z
    let p := τ z
    let x := baseCoordinates z
    x ∈ W t ∧ 0 < r ∧ p.val = C.chart z ∧
    H (L₀ t x) = H p.val ∧ FA p = 0 ∧ F z = 0 ∧ j p = 0 ∧
    ∀ s : ℝ,
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F z
    j p * J z = c ∧ j p = c / J z ∧
    j p * |J z| = c * ε z ∧ |j p| * |J z| = |c| ∧
    |c * ε z| = |c| ∧
    j p = (c * ε z) / |J z| ∧ j p * |J z| * ε z = c ∧
    j p * |J z| * r = omega / (4 * Real.pi ^ 2) * s * F z * ε z ∧
    |j p| * |J z| * r = |omega / (4 * Real.pi ^ 2) * s * F z| ∧
    2 * Real.pi * (j p * |J z| * r) = omega / (2 * Real.pi) * s * F z * ε z ∧
    2 * Real.pi * (|j p| * |J z| * r) = |omega / (2 * Real.pi) * s * F z| ∧
    ∀ η : ℝ → ℝ,
      let c₀ := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F z
      j p * |J z| = c₀ * ε z ∧ j p * |J z| = -c₀ * ε z) ∧
  ∀ (D : Set (Model 4)), MeasurableSet D → D ⊆ Z →
  ∀ slope : Model 4 → ℝ,
  let c := fun z => omega / (4 * Real.pi ^ 2) * (slope z / normalRadius z) * F z
  (∀ z ∈ D, H (C.chart z) ≤ 1 →
    j (τ z) * |J z| = c z * ε z ∧ |j (τ z)| * |J z| = |c z|) →
  (∀ z ∈ D, j (τ z) * |J z| = c z * ε z ∧
    |j (τ z)| * |J z| = |c z| ∧ |c z * ε z| = |c z|) ∧
  ∀ f : Model 4 → ℝ,
    (∫ z in D, f z * (j (τ z) * |J z|)) = (∫ z in D, f z * (c z * ε z)) ∧
    (∫ z in D, |f z| * (|j (τ z)| * |J z|)) = (∫ z in D, |f z| * |c z|) := theHorizontalCoefficientVanishesAboveTheCore.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheHorizontalCoefficientVanishesAboveTheCore
