import KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalTubesTransferTheirSignedAndAbsoluteIntegralsToTheProperSource
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedCorrectedChartDensityVanishesOffThePhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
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

local notation "G₀" => CompletionGeometryAssembly.geometryData

local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.FullContracts20261013.ASDGeometry (baseCoordinates normalRadius)
open OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
open OriginalCorrectedPhysicalTubesTransferTheirSignedAndAbsoluteIntegralsToTheProperSource
open OriginalTheSignedCorrectedChartDensityVanishesOffThePhysicalCore

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedEndDataGiveTheProperSourceFormulaForCorrectedPhysicalTubes

-- Retain any measurable part of a tube containing all nonzero values.
-- No measurability of the test or integrability in advance is needed.
private theorem retain_support
    (U V : Set (Model 4)) (hU : MeasurableSet U) (hV : MeasurableSet V) (hs : V ⊆ U)
    (g : Model 4 → ℝ) (hz : ∀ z ∈ U, z ∉ V → g z = 0) :
    (IntegrableOn g V ↔ IntegrableOn g U) ∧
    (∫ z in V, g z) = (∫ z in U, g z) := by
  have he : V.indicator g = U.indicator g := by
    funext z
    by_cases hv : z ∈ V
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hs hv)]
    rw [Set.indicator_of_notMem hv]
    by_cases hu : z ∈ U
    · rw [Set.indicator_of_mem hu, hz z hu hv]
    rw [Set.indicator_of_notMem hu]
  constructor
  · rw [← integrable_indicator_iff hV, ← integrable_indicator_iff hU, he]
  · rw [← integral_indicator hV, ← integral_indicator hU, he]

private theorem jacobian_support
    (U : Set (Model 4)) (B : Set (Model 2)) (c σ j J : Model 4 → ℝ)
    (hc : ∀ z ∈ U, baseCoordinates z ∉ B → c z = 0)
    (hj : ∀ z ∈ U, j z * |J z| = c z * σ z) :
    ∀ z ∈ U, baseCoordinates z ∉ B → j z = 0 ∨ J z = 0 := by
  intro z hu hn
  have hz := hj z hu
  rw [hc z hu hn, zero_mul] at hz
  exact (mul_eq_zero.mp hz).imp_right abs_eq_zero.mp

private theorem restrict_jacobian
    (U V : Set (Model 4)) (B : Set (Model 2))
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hs : V ⊆ U)
    (hc : ∀ z ∈ U, baseCoordinates z ∈ B → z ∈ V)
    (j J : Model 4 → ℝ)
    (hz : ∀ z ∈ U, baseCoordinates z ∉ B → j z = 0 ∨ J z = 0) :
    (IntegrableOn (fun z => j z * |J z|) V ↔ IntegrableOn (fun z => j z * |J z|) U) ∧
    (IntegrableOn (fun z => |j z| * |J z|) V ↔ IntegrableOn (fun z => |j z| * |J z|) U) ∧
    (∫ z in V, j z * |J z|) = (∫ z in U, j z * |J z|) ∧
    (∫ z in V, |j z| * |J z|) = (∫ z in U, |j z| * |J z|) := by
  have hzero (z : Model 4) (hu : z ∈ U) (hn : z ∉ V) :
      j z * |J z| = 0 ∧ |j z| * |J z| = 0 := by
    rcases hz z hu (fun h => hn (hc z hu h)) with h | h
    · constructor <;> simp [h]
    · constructor <;> simp [h]
  obtain ⟨hi, hs₁⟩ := retain_support U V hU hV hs (fun z => j z * |J z|)
    (fun z hu hn => (hzero z hu hn).1)
  obtain ⟨ha, hs₂⟩ := retain_support U V hU hV hs (fun z => |j z| * |J z|)
    (fun z hu hn => (hzero z hu hn).2)
  exact ⟨hi, ha, hs₁, hs₂⟩

theorem completed_end_data_give_the_proper_source_formula_for_corrected_physical_tubes :
    ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∃ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d),
    readsActualCurvature d Ω α ∧ ProperSourceFormIntegrable d α ∧
    (∀ (e : Bool) (q : Completion.Surface d),
      q ∈ range (CompletionNativeEndNormalMetric.endSurface d e) → Ω q = 0) ∧
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let Z := Metric.closedBall (0 : ℂ) 1
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    MeasurableSet U ∧ MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
    (∫ z in U, c z * σ z) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
    (∫ z in U, |c z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
    (∀ x ∈ W, χ x ∉ range (Completion.surfaceCore d) →
      normalCurvatureRead b x = 0 ∧ normalCurvatureRead A x = 0 ∧
      normalCurvatureRead b' x = 0 ∧ (normalCurvatureRead b' =ᶠ[𝓝 x] 0)) ∧
    (∀ z ∈ U, baseCoordinates z ∉ B → c z = 0) ∧
    IntegrableOn f C μ ∧
    (∫ p in C, f p ∂μ) =
      (∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ) ∧
    (∫ z in U, c z * σ z) =
      ((∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) *
        omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
    (∫ z in U, |c z|) =
      (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) ∧
    (IntegrableOn k Z →
      IntegrableOn h (C ×ˢ Z) ν ∧ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ∧
      IntegrableOn (fun z => c z * σ z) U ∧ IntegrableOn (fun z => |c z|) U) ∧
    (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
      |∫ z in U, c z * σ z| ≤ (∫ z in U, |c z|) ∧
      (∫ z in U, |c z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
    (∀ (Ω' : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
      let f' := fun p => properSourceFormRatio d p (Db p) -
        omega * properSourceFormRatio d p (α' p)
      let h' := fun x : PuncturedSource d × ℂ => f' x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      EqOn f f' C ∧ EqOn h h' (C ×ˢ Z) ∧
      (IntegrableOn h (C ×ˢ Z) ν ↔ IntegrableOn h' (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ↔
        IntegrableOn (fun x => |h' x|) (C ×ˢ Z) ν) ∧
      (∫ x in C ×ˢ Z, h x ∂ν) = (∫ x in C ×ˢ Z, h' x ∂ν) ∧
      (∫ x in C ×ˢ Z, |h x| ∂ν) = (∫ x in C ×ˢ Z, |h' x| ∂ν)) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
      (∫ z in U, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
      (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
        |(∫ z in U, j z * |J z|)| ≤ (∫ z in U, |j z| * |J z|) ∧
        (∫ z in U, |j z| * |J z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
      (IntegrableOn k Z →
        IntegrableOn (fun z => j z * |J z|) U ∧
        IntegrableOn (fun z => |j z| * |J z|) U) ∧
      (∀ z ∈ U, baseCoordinates z ∉ B → j z = 0 ∨ J z = 0) ∧
      ∀ V : Set (Model 4), MeasurableSet V → V ⊆ U →
        (∀ z ∈ U, baseCoordinates z ∈ B → z ∈ V) →
        (IntegrableOn (fun z => j z * |J z|) V ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
        (IntegrableOn (fun z => |j z| * |J z|) V ↔
          IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
        (∫ z in V, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
        (∫ z in V, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
        (∫ z in V, j z * |J z|) =
          ((∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
            omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) *
            omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
        (∫ z in V, |j z| * |J z|) =
          (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) := by
  intro K d β ρ Fs G b₀ hρ hβ hFs hb hend
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  obtain ⟨Ω, α, _, hread, hends, hpull, _, _, _, hα, _⟩ :=
    the_original_scalar_normal_curvature_has_its_proper_source_intrinsic_integral d
  have hΩ : readsActualCurvature d Ω α := by
    constructor
    · intro a y hy u v
      exact hread a y hy u v
    · intro p v
      exact hpull p v
  refine ⟨Ω, α, hΩ, hα, hends, ?_⟩
  intro a W A omega χ A₀ hW hsource hA L b b' T ε θ F bS Db f μ D R ψ₀
    hD hDW hR hT C hc hm B hB U σ r c k Z ν h
  -- The vanishing assertion used below involves only the chart connection
  -- and the given baseline. It has no free curvature representative.
  have hoff := (the_signed_corrected_chart_density_vanishes_off_the_physical_core
    d β ρ Fs b₀ hρ hβ hFs hb hend a W A hW hsource (fun _ hy => hA hy) omega).1
  have hlocal (x : Model 2) (hx : x ∈ W)
      (hn : χ x ∉ range (Completion.surfaceCore d)) :
      normalCurvatureRead b x = 0 ∧ normalCurvatureRead A x = 0 ∧
      normalCurvatureRead b' x = 0 ∧ (normalCurvatureRead b' =ᶠ[𝓝 x] 0) := by
    obtain ⟨h₁, h₂, _, h₃, _, _, h₄, _⟩ := hoff x hx hn
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hzero (x : Model 2) (hx : x ∈ D)
      (hn : χ x ∉ range (Completion.surfaceCore d)) : normalCurvatureRead b' x = 0 :=
    (hlocal x (hDW hx) hn).2.2.1
  have hvanish (z : Model 4) (hz : z ∈ U) (hn : baseCoordinates z ∉ B) :
      c z = 0 := by
    have hout : χ (baseCoordinates z) ∉ range (Completion.surfaceCore d) := by
      intro hr
      apply hn
      rw [hB]
      exact ⟨hz.1, hr⟩
    change r z * normalCurvatureRead b' (baseCoordinates z) = 0
    rw [hzero _ hz.1 hout, mul_zero]
  obtain ⟨hU, hBm, hθ, hi, ha, hs, ht, hs', ht', hprod, hbase, hbound, hindep, hjac⟩ :=
    corrected_physical_tubes_transfer_their_signed_and_absolute_integrals_to_the_proper_source
      d b₀ hb Ω α hΩ a W A omega hW hsource hA D R ψ₀ hD hDW hR hT C hc hm hB hzero
  obtain ⟨hf, hsplit⟩ := hbase hα
  have hvalue : (∫ x in C ×ˢ Z, h x ∂ν) =
      ((∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) *
        omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) := by
    exact hs'.trans (congrArg (fun v => v * omega / (4 * Real.pi ^ 2) *
      (∫ z in Z, k z)) hsplit)
  have hsourceInt (hk : IntegrableOn k Z) :
      IntegrableOn h (C ×ˢ Z) ν ∧ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν := by
    have hh : IntegrableOn h (C ×ˢ Z) ν := hprod hf hk
    exact ⟨hh, hh.integrable.abs⟩
  refine ⟨hU, hBm, hθ, hi, ha, hs, ht, hlocal, hvanish, hf, hsplit,
    hs.trans hvalue, ht.trans ht', ?_, hbound, hindep, ?_⟩
  · intro hk
    obtain ⟨hh, hh'⟩ := hsourceInt hk
    exact ⟨hh, hh', hi.mpr hh, ha.mpr hh'⟩
  intro j J hj
  obtain ⟨hji, hja, hjs, hjt⟩ := hjac j J hj
  have hjz := jacobian_support U B c σ j J hvanish hj
  refine ⟨hji, hja, hjs, hjt, ?_, ?_, hjz, ?_⟩
  · intro P Q hP hQ
    have hpq := hbound P Q hP hQ
    rw [hs, ht] at hpq
    rw [hjs, hjt]
    exact hpq
  · intro hk
    obtain ⟨hh, hh'⟩ := hsourceInt hk
    exact ⟨hji.mpr hh, hja.mpr hh'⟩
  intro V hV hsub hcore
  obtain ⟨hvi, hva, hvs, hvt⟩ := restrict_jacobian U V B hU hV hsub hcore j J hjz
  exact ⟨hvi.trans hji, hva.trans hja, hvs.trans hjs, hvt.trans hjt,
    hvs.trans (hjs.trans hvalue), hvt.trans (hjt.trans ht')⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∃ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d),
    readsActualCurvature d Ω α ∧ ProperSourceFormIntegrable d α ∧
    (∀ (e : Bool) (q : Completion.Surface d),
      q ∈ range (CompletionNativeEndNormalMetric.endSurface d e) → Ω q = 0) ∧
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    ∀ (D : Set (Model 2)) (R : ℝ) (ψ₀ : ℝ → ℝ),
    MeasurableSet D → D ⊆ W → 0 < R → (∀ x ∈ D, T x ≠ 0) →
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C →
    let B := θ '' C
    B = D ∩ χ ⁻¹' range (Completion.surfaceCore d) →
    let U := {z : Model 4 | baseCoordinates z ∈ D ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let σ := fun z : Model 4 => ε (baseCoordinates z)
    let r := fun z : Model 4 =>
      omega / (4 * Real.pi ^ 2) * (deriv ψ₀ (normalRadius z) / normalRadius z)
    let c := fun z => r z * normalCurvatureRead b' (baseCoordinates z)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let Z := Metric.closedBall (0 : ℂ) 1
    let ν := μ.prod (volume : Measure ℂ)
    let h := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    MeasurableSet U ∧ MeasurableSet B ∧ MapsTo θ C W ∧
    (IntegrableOn (fun z => c z * σ z) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
    (∫ z in U, c z * σ z) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
    (∫ z in U, |c z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
    (∀ x ∈ W, χ x ∉ range (Completion.surfaceCore d) →
      normalCurvatureRead b x = 0 ∧ normalCurvatureRead A x = 0 ∧
      normalCurvatureRead b' x = 0 ∧ (normalCurvatureRead b' =ᶠ[𝓝 x] 0)) ∧
    (∀ z ∈ U, baseCoordinates z ∉ B → c z = 0) ∧
    IntegrableOn f C μ ∧
    (∫ p in C, f p ∂μ) =
      (∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ) ∧
    (∫ z in U, c z * σ z) =
      ((∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) *
        omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
    (∫ z in U, |c z|) =
      (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) ∧
    (IntegrableOn k Z →
      IntegrableOn h (C ×ˢ Z) ν ∧ IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ∧
      IntegrableOn (fun z => c z * σ z) U ∧ IntegrableOn (fun z => |c z|) U) ∧
    (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
      |∫ z in U, c z * σ z| ≤ (∫ z in U, |c z|) ∧
      (∫ z in U, |c z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
    (∀ (Ω' : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
      let f' := fun p => properSourceFormRatio d p (Db p) -
        omega * properSourceFormRatio d p (α' p)
      let h' := fun x : PuncturedSource d × ℂ => f' x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      EqOn f f' C ∧ EqOn h h' (C ×ˢ Z) ∧
      (IntegrableOn h (C ×ˢ Z) ν ↔ IntegrableOn h' (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν ↔
        IntegrableOn (fun x => |h' x|) (C ×ˢ Z) ν) ∧
      (∫ x in C ×ˢ Z, h x ∂ν) = (∫ x in C ×ˢ Z, h' x ∂ν) ∧
      (∫ x in C ×ˢ Z, |h x| ∂ν) = (∫ x in C ×ˢ Z, |h' x| ∂ν)) ∧
    ∀ j J : Model 4 → ℝ, (∀ z ∈ U, j z * |J z| = c z * σ z) →
      (IntegrableOn (fun z => j z * |J z|) U ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
      (IntegrableOn (fun z => |j z| * |J z|) U ↔
        IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
      (∫ z in U, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
      (∫ z in U, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
      (∀ P Q : ℝ, (∫ p in C, |f p| ∂μ) ≤ P → (∫ z in Z, |k z|) ≤ Q →
        |(∫ z in U, j z * |J z|)| ≤ (∫ z in U, |j z| * |J z|) ∧
        (∫ z in U, |j z| * |J z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q) ∧
      (IntegrableOn k Z →
        IntegrableOn (fun z => j z * |J z|) U ∧
        IntegrableOn (fun z => |j z| * |J z|) U) ∧
      (∀ z ∈ U, baseCoordinates z ∉ B → j z = 0 ∨ J z = 0) ∧
      ∀ V : Set (Model 4), MeasurableSet V → V ⊆ U →
        (∀ z ∈ U, baseCoordinates z ∈ B → z ∈ V) →
        (IntegrableOn (fun z => j z * |J z|) V ↔ IntegrableOn h (C ×ˢ Z) ν) ∧
        (IntegrableOn (fun z => |j z| * |J z|) V ↔
          IntegrableOn (fun x => |h x|) (C ×ˢ Z) ν) ∧
        (∫ z in V, j z * |J z|) = (∫ x in C ×ˢ Z, h x ∂ν) ∧
        (∫ z in V, |j z| * |J z|) = (∫ x in C ×ˢ Z, |h x| ∂ν) ∧
        (∫ z in V, j z * |J z|) =
          ((∫ p in C, properSourceFormRatio d p (Db p) ∂μ) -
            omega * (∫ p in C, properSourceFormRatio d p (α p) ∂μ)) *
            omega / (4 * Real.pi ^ 2) * (∫ z in Z, k z) ∧
        (∫ z in V, |j z| * |J z|) =
          (∫ p in C, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) * (∫ z in Z, |k z|) := completed_end_data_give_the_proper_source_formula_for_corrected_physical_tubes

end KnotHolonomy.ProofExecution20261113.OriginalCompletedEndDataGiveTheProperSourceFormulaForCorrectedPhysicalTubes
