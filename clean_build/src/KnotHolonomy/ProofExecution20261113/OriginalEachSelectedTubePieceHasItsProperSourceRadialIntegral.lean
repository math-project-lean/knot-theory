import KnotHolonomy.ProofExecution20261113.OriginalCompletedEndDataGiveTheProperSourceFormulaForCorrectedPhysicalTubes
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient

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
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms (LongitudeForm)
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open scoped Classical
open CompletionOrientedNormalFrame ASDGeometry
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open OriginalCompletedEndDataGiveTheProperSourceFormulaForCorrectedPhysicalTubes
open OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalEachSelectedTubePieceHasItsProperSourceRadialIntegral

private theorem curl_eq_on_open
    (A A₀ : Model 2 → Model 2 →L[ℝ] ℝ) (W : Set (Model 2))
    (ho : IsOpen W) (he : EqOn A A₀ W) :
    EqOn (normalCurvatureRead A) (normalCurvatureRead A₀) W := by
  intro x hx
  have h : A =ᶠ[𝓝 x] A₀ := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he hy
  unfold normalCurvatureRead
  rw [h.fderiv_eq (𝕜 := ℝ)]

private theorem replace_density
    (U : Set (Model 4)) (hm : MeasurableSet U)
    (a c ε : Model 4 → ℝ) (he : EqOn c a U) :
    (IntegrableOn (fun z => c z * ε z) U ↔ IntegrableOn (fun z => a z * ε z) U) ∧
    (IntegrableOn (fun z => |c z|) U ↔ IntegrableOn (fun z => |a z|) U) ∧
    (∫ z in U, c z * ε z) = (∫ z in U, a z * ε z) ∧
    (∫ z in U, |c z|) = (∫ z in U, |a z|) := by
  have hs : EqOn (fun z => c z * ε z) (fun z => a z * ε z) U :=
    fun z hz => congrArg (fun x => x * ε z) (he hz)
  have ht : EqOn (fun z => |c z|) (fun z => |a z|) U :=
    fun _ hz => congrArg abs (he hz)
  exact ⟨integrableOn_congr_fun hs hm, integrableOn_congr_fun ht hm,
    setIntegral_congr_fun hm hs, setIntegral_congr_fun hm ht⟩

-- A smaller measurable chart domain can discard all the non-core fibres.
private theorem remove_zero_fibres
    (U Y : Set (Model 4)) (hm : MeasurableSet U) (hy : MeasurableSet Y)
    (hsub : Y ⊆ U) (c ε : Model 4 → ℝ)
    (hz : ∀ z ∈ U, z ∉ Y → c z = 0) :
    (IntegrableOn (fun z => c z * ε z) Y ↔ IntegrableOn (fun z => c z * ε z) U) ∧
    (IntegrableOn (fun z => |c z|) Y ↔ IntegrableOn (fun z => |c z|) U) ∧
    (∫ z in Y, c z * ε z) = (∫ z in U, c z * ε z) ∧
    (∫ z in Y, |c z|) = (∫ z in U, |c z|) := by
  have retain (g : Model 4 → ℝ) (hg : ∀ z ∈ U, z ∉ Y → g z = 0) :
      (IntegrableOn g Y ↔ IntegrableOn g U) ∧ (∫ z in Y, g z) = (∫ z in U, g z) := by
    have he : Y.indicator g = U.indicator g := by
      funext z
      by_cases h : z ∈ Y
      · rw [indicator_of_mem h, indicator_of_mem (hsub h)]
      rw [indicator_of_notMem h]
      by_cases hu : z ∈ U
      · rw [indicator_of_mem hu, hg z hu h]
      rw [indicator_of_notMem hu]
    constructor
    · rw [← integrable_indicator_iff hy, ← integrable_indicator_iff hm, he]
    · rw [← integral_indicator hy, ← integral_indicator hm, he]
  obtain ⟨hi, hs⟩ := retain (fun z => c z * ε z) (by
    intro z hu hn
    rw [hz z hu hn, zero_mul])
  obtain ⟨ha, ht⟩ := retain (fun z => |c z|) (by
    intro z hu hn
    rw [hz z hu hn, abs_zero])
  exact ⟨hi, ha, hs, ht⟩

theorem each_selected_tube_piece_has_its_proper_source_radial_integral :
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
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (omega : ℝ) (e : ℕ → Completion.Surface d),
    (∀ t, IsOpen (W t)) →
    (∀ t, W t ⊆ (surfaceChart d t).source) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let Fcore := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (Fcore p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) Fcore p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let χ := fun n => surfaceChart d (e n)
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
    let C := disjointed Ubase
    let θ := fun n => (χ n).symm ∘ Completion.surfaceCore d
    let B := fun n => D n ∩ χ n ⁻¹' range (Completion.surfaceCore d)
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    let T := fun n x =>
      let χ := surfaceChart d (e n)
      G.surfaceOrientation.topForm (χ x)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (∀ n, MeasurableSet (C n)) →
    (∀ n, C n ⊆ goodCorePatch d (e n) ∧ MeasurableSet (D n) ∧ θ n '' C n = B n) →
    (∀ n, ∀ x ∈ D n, T n x ≠ 0) →
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    (∀ n, IntegrableOn f (C n) μ) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R →
    let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
    let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
    let unitDisk := Metric.closedBall (0 : ℂ) 1
    let μ₀ := μ.prod (volume : Measure ℂ)
    let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
    (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
    (∀ n, (∫ z in U n, |c n z|) = ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
    (∀ n, MeasurableSet (U n)) ∧
    (∀ n, IntegrableOn (fun z => c n z * ε n z) (U n) ↔
      IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, IntegrableOn (fun z => |c n z|) (U n) ↔
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, ∀ z ∈ U n, baseCoordinates z ∉ B n → c n z = 0) ∧
    (∀ n, (∫ z in U n, c n z * ε n z) =
      ((∫ p in C n, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C n, properSourceFormRatio d p (α p) ∂μ)) *
        omega / (4 * Real.pi ^ 2) * (∫ z in unitDisk, radial z)) ∧
    (∀ n, (∫ z in U n, |c n z|) =
      (∫ p in C n, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) *
        (∫ z in unitDisk, |radial z|)) ∧
    (∀ n, |∫ z in U n, c n z * ε n z| ≤ ∫ z in U n, |c n z|) ∧
    (IntegrableOn radial unitDisk → ∀ n,
      IntegrableOn g (C n ×ˢ unitDisk) μ₀ ∧
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀ ∧
      IntegrableOn (fun z => c n z * ε n z) (U n) ∧
      IntegrableOn (fun z => |c n z|) (U n)) ∧
    ∀ n (Y : Set (Model 4)), MeasurableSet Y → Y ⊆ U n →
      (∀ z ∈ U n, baseCoordinates z ∈ B n → z ∈ Y) →
      (IntegrableOn (fun z => c n z * ε n z) Y ↔ IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
      (IntegrableOn (fun z => |c n z|) Y ↔ IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
      (∫ z in Y, c n z * ε n z) = (∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
      (∫ z in Y, |c n z|) = (∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
      ∀ j J : Model 4 → ℝ,
        (∀ z ∈ U n, j z * |J z| = c n z * ε n z) →
        (IntegrableOn (fun z => j z * |J z|) Y ↔
          IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
        (IntegrableOn (fun z => |j z| * |J z|) Y ↔
          IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
        (∫ z in Y, j z * |J z|) = (∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
        (∫ z in Y, |j z| * |J z|) = (∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
        (∀ z ∈ U n, baseCoordinates z ∉ B n → j z = 0 ∨ J z = 0) ∧
        (∀ z ∈ U n, J z ≠ 0 → j z ≠ 0 → z ∈ Y) ∧
        (IntegrableOn radial unitDisk →
          IntegrableOn (fun z => j z * |J z|) Y ∧
          IntegrableOn (fun z => |j z| * |J z|) Y) ∧
        ∀ P Q : ℝ, (∫ p in C n, |f p| ∂μ) ≤ P → (∫ z in unitDisk, |radial z|) ≤ Q →
          |(∫ z in Y, j z * |J z|)| ≤ (∫ z in Y, |j z| * |J z|) ∧
          (∫ z in Y, |j z| * |J z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q := by
  intro K d β ρ Fs G b₀ hρ hβ hFs hb hend
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  obtain ⟨Ω, α, hread, hα, hends, hpiece⟩ :=
    completed_end_data_give_the_proper_source_formula_for_corrected_physical_tubes
      d β ρ Fs b₀ hρ hβ hFs hb hend
  refine ⟨Ω, α, hread, hα, hends, ?_⟩
  intro W L₀ A omega e ho hw hA Fcore bS Db f μ χ V D Ubase C θ B
    L b b' K₀ k T hC hD hT
  have hcurl (t : Completion.Surface d) :
      ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t) := by
    have hchart := corrected_chart_curl_has_its_signed_proper_source_coefficient
      d b₀ hb t (W t) (A t) omega (ho t) (hw t) (hA t)
    refine ⟨hchart.1, ?_⟩
    intro x hx
    have hconn := curl_eq_on_open (A t) (CompletionScalarNormalReadout.chartConnection d t)
      (W t) (ho t) (hA t) hx
    change normalCurvatureRead (b' t) x = K₀ t x - omega * normalCurvatureRead (A t) x
    rw [hconn]
    exact hchart.2.1 hx
  have hsub (n : ℕ) : D n ⊆ W (e n) := fun _ hx => hx.1
  have hrow (R : ℝ) (ψ₀ : ℝ → ℝ) (hR : 0 < R) (n : ℕ) :=
    hpiece (e n) (W (e n)) (A (e n)) omega (ho _) (hw _) (hA _)
      (D n) R ψ₀ (hD n).2.1 (hsub n) hR (hT n) (C n) (hD n).1 (hC n) (hD n).2.2
  refine ⟨hcurl, ?_, ?_⟩
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, hi, _⟩ := hrow 1 (fun _ => 0) one_pos n
    exact hi
  intro R ψ₀ hR U c ε unitDisk μ₀ radial g
  let a := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
    (deriv ψ₀ (normalRadius z) / normalRadius z) *
      normalCurvatureRead (b' (e n)) (baseCoordinates z)
  have he (n : ℕ) : EqOn (c n) (a n) (U n) := by
    intro z hz
    exact congrArg (fun y => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * y)
      ((hcurl (e n)).2 (hsub n hz.1)).symm
  have hm (n : ℕ) : MeasurableSet (U n) := (hrow R ψ₀ hR n).1
  have changeRow (n : ℕ) := replace_density (U n) (hm n) (a n) (c n) (ε n) (he n)
  have hi (n : ℕ) : IntegrableOn (fun z => c n z * ε n z) (U n) ↔
      IntegrableOn g (C n ×ˢ unitDisk) μ₀ :=
    (changeRow n).1.trans (hrow R ψ₀ hR n).2.2.2.1
  have ha (n : ℕ) : IntegrableOn (fun z => |c n z|) (U n) ↔
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀ :=
    (changeRow n).2.1.trans (hrow R ψ₀ hR n).2.2.2.2.1
  have hs (n : ℕ) : (∫ z in U n, c n z * ε n z) =
      ∫ x in C n ×ˢ unitDisk, g x ∂μ₀ :=
    (changeRow n).2.2.1.trans (hrow R ψ₀ hR n).2.2.2.2.2.1
  have ht (n : ℕ) : (∫ z in U n, |c n z|) =
      ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀ :=
    (changeRow n).2.2.2.trans (hrow R ψ₀ hR n).2.2.2.2.2.2.1
  have hz (n : ℕ) (z : Model 4) (hu : z ∈ U n) (hn : baseCoordinates z ∉ B n) :
      c n z = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hzero, _⟩ := hrow R ψ₀ hR n
    have hnot : baseCoordinates z ∉ θ n '' C n := by
      rw [(hD n).2.2]
      exact hn
    exact (he n hu).trans (hzero z hu hnot)
  refine ⟨hs, ht, hm, hi, ha, hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hrow R ψ₀ hR n
    exact (changeRow n).2.2.1.trans hv
  · intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hrow R ψ₀ hR n
    exact (changeRow n).2.2.2.trans hv
  · intro n
    rw [hs n, ht n]
    exact abs_integral_le_integral_abs
  · intro hk n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hint, _⟩ := hrow R ψ₀ hR n
    obtain ⟨h₁, h₂, _⟩ := hint hk
    exact ⟨h₁, h₂, (hi n).mpr h₁, (ha n).mpr h₂⟩
  intro n Y hY hsubY hcore
  have hzero (z : Model 4) (hu : z ∈ U n) (hn : z ∉ Y) : c n z = 0 :=
    hz n z hu (fun h => hn (hcore z hu h))
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    remove_zero_fibres (U n) Y (hm n) hY hsubY (c n) (ε n) hzero
  refine ⟨h₁.trans (hi n), h₂.trans (ha n), h₃.trans (hs n), h₄.trans (ht n), ?_⟩
  intro j J hj
  have hj' (z : Model 4) (hu : z ∈ U n) : j z * |J z| = a n z * ε n z :=
    (hj z hu).trans (congrArg (fun v => v * ε n z) (he n hu))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hint, _, _, hjac⟩ := hrow R ψ₀ hR n
  obtain ⟨_, _, hsU, htU, hbound, _, hsupport, hrestrict⟩ := hjac j J hj'
  have hkeep (z : Model 4) (hu : z ∈ U n) (hx : baseCoordinates z ∈ θ n '' C n) :
      z ∈ Y := by
    rw [(hD n).2.2] at hx
    exact hcore z hu hx
  have hvanish (z : Model 4) (hu : z ∈ U n) (hn : baseCoordinates z ∉ B n) :
      j z = 0 ∨ J z = 0 := by
    have hnot : baseCoordinates z ∉ θ n '' C n := by
      rw [(hD n).2.2]
      exact hn
    exact hsupport z hu hnot
  obtain ⟨hiY, haY, hsY, htY, _⟩ := hrestrict Y hY hsubY hkeep
  refine ⟨hiY, haY, hsY, htY, hvanish, ?_, ?_, ?_⟩
  · intro z hu hJ hjz
    apply hcore z hu
    by_contra hn
    exact (hvanish z hu hn).elim hjz hJ
  · intro hk
    obtain ⟨hg, hgabs, _⟩ := hint hk
    exact ⟨hiY.mpr hg, haY.mpr hgabs⟩
  · intro P Q hP hQ
    have hbnd := hbound P Q hP hQ
    have h₅ : (∫ z in Y, j z * |J z|) = (∫ z in U n, j z * |J z|) :=
      hsY.trans hsU.symm
    have h₆ : (∫ z in Y, |j z| * |J z|) = (∫ z in U n, |j z| * |J z|) :=
      htY.trans htU.symm
    rw [h₅, h₆]
    exact hbnd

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
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (omega : ℝ) (e : ℕ → Completion.Surface d),
    (∀ t, IsOpen (W t)) →
    (∀ t, W t ⊆ (surfaceChart d t).source) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let Fcore := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bS := fun p : PuncturedSource d => (b₀ (Fcore p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) Fcore p)
    let Db := properSourceIntrinsicExteriorDerivative d bS
    let f := fun p => properSourceFormRatio d p (Db p) -
      omega * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    let χ := fun n => surfaceChart d (e n)
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
    let C := disjointed Ubase
    let θ := fun n => (χ n).symm ∘ Completion.surfaceCore d
    let B := fun n => D n ∩ χ n ⁻¹' range (Completion.surfaceCore d)
    let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
    let b := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun t x => b t x - omega • A t x
    let K₀ := fun t => normalCurvatureRead (b t)
    let k := fun t x => K₀ t x - omega * normalCurvatureRead (A t) x
    let T := fun n x =>
      let χ := surfaceChart d (e n)
      G.surfaceOrientation.topForm (χ x)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (∀ n, MeasurableSet (C n)) →
    (∀ n, C n ⊆ goodCorePatch d (e n) ∧ MeasurableSet (D n) ∧ θ n '' C n = B n) →
    (∀ n, ∀ x ∈ D n, T n x ≠ 0) →
    (∀ t, ContDiffOn ℝ ∞ (b' t) (W t) ∧ EqOn (normalCurvatureRead (b' t)) (k t) (W t)) ∧
    (∀ n, IntegrableOn f (C n) μ) ∧
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R →
    let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
    let ε := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
    let unitDisk := Metric.closedBall (0 : ℂ) 1
    let μ₀ := μ.prod (volume : Measure ℂ)
    let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
    (∀ n, (∫ z in U n, c n z * ε n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
    (∀ n, (∫ z in U n, |c n z|) = ∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
    (∀ n, MeasurableSet (U n)) ∧
    (∀ n, IntegrableOn (fun z => c n z * ε n z) (U n) ↔
      IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, IntegrableOn (fun z => |c n z|) (U n) ↔
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
    (∀ n, ∀ z ∈ U n, baseCoordinates z ∉ B n → c n z = 0) ∧
    (∀ n, (∫ z in U n, c n z * ε n z) =
      ((∫ p in C n, properSourceFormRatio d p (Db p) ∂μ) -
        omega * (∫ p in C n, properSourceFormRatio d p (α p) ∂μ)) *
        omega / (4 * Real.pi ^ 2) * (∫ z in unitDisk, radial z)) ∧
    (∀ n, (∫ z in U n, |c n z|) =
      (∫ p in C n, |f p| ∂μ) * |omega| / (4 * Real.pi ^ 2) *
        (∫ z in unitDisk, |radial z|)) ∧
    (∀ n, |∫ z in U n, c n z * ε n z| ≤ ∫ z in U n, |c n z|) ∧
    (IntegrableOn radial unitDisk → ∀ n,
      IntegrableOn g (C n ×ˢ unitDisk) μ₀ ∧
      IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀ ∧
      IntegrableOn (fun z => c n z * ε n z) (U n) ∧
      IntegrableOn (fun z => |c n z|) (U n)) ∧
    ∀ n (Y : Set (Model 4)), MeasurableSet Y → Y ⊆ U n →
      (∀ z ∈ U n, baseCoordinates z ∈ B n → z ∈ Y) →
      (IntegrableOn (fun z => c n z * ε n z) Y ↔ IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
      (IntegrableOn (fun z => |c n z|) Y ↔ IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
      (∫ z in Y, c n z * ε n z) = (∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
      (∫ z in Y, |c n z|) = (∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
      ∀ j J : Model 4 → ℝ,
        (∀ z ∈ U n, j z * |J z| = c n z * ε n z) →
        (IntegrableOn (fun z => j z * |J z|) Y ↔
          IntegrableOn g (C n ×ˢ unitDisk) μ₀) ∧
        (IntegrableOn (fun z => |j z| * |J z|) Y ↔
          IntegrableOn (fun x => |g x|) (C n ×ˢ unitDisk) μ₀) ∧
        (∫ z in Y, j z * |J z|) = (∫ x in C n ×ˢ unitDisk, g x ∂μ₀) ∧
        (∫ z in Y, |j z| * |J z|) = (∫ x in C n ×ˢ unitDisk, |g x| ∂μ₀) ∧
        (∀ z ∈ U n, baseCoordinates z ∉ B n → j z = 0 ∨ J z = 0) ∧
        (∀ z ∈ U n, J z ≠ 0 → j z ≠ 0 → z ∈ Y) ∧
        (IntegrableOn radial unitDisk →
          IntegrableOn (fun z => j z * |J z|) Y ∧
          IntegrableOn (fun z => |j z| * |J z|) Y) ∧
        ∀ P Q : ℝ, (∫ p in C n, |f p| ∂μ) ≤ P → (∫ z in unitDisk, |radial z|) ≤ Q →
          |(∫ z in Y, j z * |J z|)| ≤ (∫ z in Y, |j z| * |J z|) ∧
          (∫ z in Y, |j z| * |J z|) ≤ P * |omega| / (4 * Real.pi ^ 2) * Q := each_selected_tube_piece_has_its_proper_source_radial_integral

end KnotHolonomy.ProofExecution20261113.OriginalEachSelectedTubePieceHasItsProperSourceRadialIntegral
