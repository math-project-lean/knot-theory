import KnotHolonomy.ProofExecution20261113.OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux
import KnotHolonomy.ProofExecution20261113.OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral
import KnotHolonomy.ProofExecution20261113.OriginalTheSameDiagonalRawReferenceHasItsPositiveDoublePointCharge


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 82000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalBasePullbackReadsTheActualAmbientCartanDifference
open ASDGeometry
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open CompletionOrientedNormalFrame
open MeasureTheory
open scoped MeasureTheory Classical
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDNormalConventions (PositiveNormalChartCondition)
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms (LongitudeForm)
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)
open OriginalOneLiteralDiagonalReferenceSuppliesTheAxisAndTheChargeTest
open OriginalTheLiteralReferenceChargeCountsThePositiveDoublePoints

local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open KnotHolonomy.Family
open KnotHolonomy.Dots.Interface
open OriginalSpectralDisksSupplyTheActualRimsAndEveryCorrectedCoreFlux
open OriginalClosedEndCutPreservesItsPhysicalSixCoordinateIntegral
open OriginalTheSameDiagonalRawReferenceHasItsPositiveDoublePointCharge

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge

universe u

private theorem charge_at_cover_degree
    (ν ell : ℕ) (x p k : ℝ)
    (hc : (ν : ℝ) * x = (ell : ℝ))
    (hk : k = 4 * p * x ^ 2) :
    (ν : ℝ) ^ 2 * k = 4 * p * (ell : ℝ) ^ 2 := by
  calc
    _ = 4 * p * ((ν : ℝ) * x) ^ 2 := by
      rw [hk]
      ring
    _ = _ := by rw [hc]

/-- Compute the actual singular charge while retaining the axis calculation
and the core curvature readout for this same disk and the prescribed ends. -/
theorem theSpectralDiagonalReferenceRealizesItsExactDiskCharge :
∀ (m : ℕ) (_hm : 2 ≤ m) (xSpec : ParameterInterval m), xSpec ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * xSpec.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let coords := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let Jdiag := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let Hdiag := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (Jdiag (coords q v))
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G),
    let T := ⋃ t, (D' t).chart.target
    ∀ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T,hT⟩
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (s δ ρ : ℝ) (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    0 < δ → δ < ρ / 2 →
    IsOpen V → closure V ⊆ O δ →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t, IsOpen (W t)) →
    (∀ t, ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t)) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ r : ℝ, 0 < r → ((D' t).chart w ∈ O r ↔ normalRadius w < r))) →
    (∀ t, ContDiff ℝ ∞ (A t)) →
    let baseForm := fun (t : Completion.Surface d) (y : Model 2) =>
      (b₀ (L₀ t y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    (∀ t, ContDiffOn ℝ ∞ (baseForm t) (W t)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1) →
    (∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' t) x hx hn)
        (normalChartVector G (D' t) x hx hn v) =
      χ (normalRadius x) *
        (angularCoefficient x v + A t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (Aref : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η α xSpec.val bd ηe bEnd Abar Aref →
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  range (Completion.surfaceMap d) ⊆ V →
  δ < s / 2 →
  (∀ a : ℝ, 0 < a → a < s / 2 → O a ⊆ T) →
    ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν xSpec.val)
      (g : SmoothMetric (n := 4) (ASDGeometry.Complement G))
      (g₀ : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
    let D : ASDGeometry.MetricData G := ⟨g, D', g₀, A⟩
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ),
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν xSpec.val :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, R, χ, η, Abar, bd⟩
    S.GeometryConditions → S.BoundaryIsFlat →
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    ∀ (β : Bool → LongitudeForm)
      (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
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
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    per true = -(xSpec.val * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (γ : ProperSourceTwoForm d), readsActualCurvature d Ω γ →
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
      (correctionInteger m : ℝ) / 4 + properSourceIntrinsicIntegral d γ / (8 * Real.pi) =
        (positiveDoublePointCount d : ℝ)) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' S.reference ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric μ' S.reference =
        4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2) ∧
    let b := fun t x => baseForm t x - xSpec.val • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - xSpec.val • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    ∀ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
      ∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let w := fun v => normalChartVector G C z hz hn v
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w₀ := fun i : Fin 4 => w (E₄ i)
      let k := normalCurvatureRead (baseForm t) x - xSpec.val * normalCurvatureRead (A t) x
      let L := fun i j => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (FA q ![w₀ i,w₀ j])
      let c := fun i j : Fin 4 => k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)
      ∃ (hR : q.val ∈ R.neighborhood) (H₀ : E.Fiber q →L[ℂ] E.Fiber q),
        H₀ ^ 2 = -1 ∧
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
        (∀ (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          S.reference.val.val σ q (w v) - B.val.val σ q (w v) =
            ξ q (w v) • H₀ (σ q)) ∧
        (∀ (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v)) =
            (-(xSpec.val * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
        (∀ i j, L i j = c i j • H₀) ∧
        (∀ i j, L i j =
          (normalCurvatureRead (b t) x * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
        (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w₀ i,w₀ j] = 0) ∧
        L 0 1 = k • H₀ ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) =
            (ξ q (w v) * (-c i j)) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          L i j (S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v))) =
            ((xSpec.val * angularCoefficient z (ASDGeometry.normalInclusion v)) * c i j) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 → ∀ r : ℝ,
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = r • σ q ↔
            r = ξ q (w v) * (-c i j)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 →
          (L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = 0 ↔
            ξ q (w v) = 0 ∨ FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          σ q ≠ 0 → xSpec.val ≠ 0 →
          angularCoefficient z (ASDGeometry.normalInclusion v) ≠ 0 →
          (L i j (S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v))) = 0 ↔
            FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
        (∀ i j (e : E.Fiber q), e ≠ 0 → (FA q ![w₀ i,w₀ j] = 0 ↔ c i j = 0)) ∧
        ∀ (hR' : q.val ∈ R.neighborhood) (H' : E.Fiber q →L[ℂ] E.Fiber q),
          (∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) →
          H' = H₀ ∧ H' ^ 2 = -1 ∧
          ∀ i j, L i j = c i j • H' := by
  intro m hm xSpec hx ν ell hν hc K d G E coords Jdiag Hdiag D' T hT hsurf U R
    W L₀ P O s δ ρ V b₀ α A χ η hδ hρ hV hsub hα hsmooth
    hW hL hsource hP hA baseForm ha hχ hη bd ηe bEnd Abar Aref hdiag
    hs hwindows hidem hL₀ hends hsurfV hδs hcover atlas g g₀ D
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
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro μ J Dref H DE order weight delta S hgeom hboundary
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.ambientT2
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  intro hpos hread β Fs hβ hFs hb₀ hend period per hout hin
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore⟩ :=
    spectral_disks_supply_the_actual_rims_and_every_corrected_core_flux
      m hm xSpec hx ν ell hν hc d
  have hcurv :
      ∀ (Ω : ∀ q : Completion.Surface d,
          TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (γ : ProperSourceTwoForm d),
        readsActualCurvature d Ω γ →
        properSourceIntrinsicIntegral d γ =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) := by
    intro Ω γ hr
    exact (hcore Ω γ hr).2.2.2.1
  obtain ⟨φ, φ', hφ, hd, hcont, hbox, hlo, hhi, _⟩ :=
    closed_end_cut_preserves_its_physical_six_coordinate_integral
      ((5 : ℝ) / 4) ((7 : ℝ) / 4) (by norm_num) (by norm_num)
  obtain ⟨hint, hk, hvol, haxis⟩ :=
    theSameDiagonalRawReferenceHasItsPositiveDoublePointCharge.{u}
      d D' hT hsurf W L₀ P O s δ ρ V b₀ α A χ η xSpec.val
      hδ hρ hV hsub hα hsmooth hW hL hsource hP hA ha hχ hη
      bd ηe bEnd Abar Aref hdiag hs hwindows hidem hL₀ hends hsurfV hδs hcover
      ν atlas g g₀ order weight delta hgeom hboundary hpos hread
      β Fs hβ hFs hb₀ hend m hout hin hcurv φ φ' hφ hd hcont hbox hlo hhi
  refine ⟨hint, hk, charge_at_cover_degree ν ell xSpec.val _ _ hc hk, ?_, hvol, haxis⟩
  intro Ω γ hr
  obtain ⟨_, hγ, _, hv, hcount, _⟩ := hcore Ω γ hr
  exact ⟨hγ, hv, hcount⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (xSpec : ParameterInterval m), xSpec ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * xSpec.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let G := CompletionGeometryAssembly.geometryData d
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let coords := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let Jdiag := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let Hdiag := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (Jdiag (coords q v))
    ∀ (D' : Completion.Surface d → AdaptedNormalChart G),
    let T := ⋃ t, (D' t).chart.target
    ∀ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T,hT⟩
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    ∀ (W : Completion.Surface d → Set (Model 2))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (s δ ρ : ℝ) (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    0 < δ → δ < ρ / 2 →
    IsOpen V → closure V ⊆ O δ →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t, IsOpen (W t)) →
    (∀ t, ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t)) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ r : ℝ, 0 < r → ((D' t).chart w ∈ O r ↔ normalRadius w < r))) →
    (∀ t, ContDiff ℝ ∞ (A t)) →
    let baseForm := fun (t : Completion.Surface d) (y : Model 2) =>
      (b₀ (L₀ t y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    (∀ t, ContDiffOn ℝ ∞ (baseForm t) (W t)) →
    (∀ r : ℝ, 0 ≤ r → r ≤ ρ / 2 → χ r = 1) →
    (∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' t) x hx hn)
        (normalChartVector G (D' t) x hx hn v) =
      χ (normalRadius x) *
        (angularCoefficient x v + A t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (Aref : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η α xSpec.val bd ηe bEnd Abar Aref →
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  range (Completion.surfaceMap d) ⊆ V →
  δ < s / 2 →
  (∀ a : ℝ, 0 < a → a < s / 2 → O a ⊆ T) →
    ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν xSpec.val)
      (g : SmoothMetric (n := 4) (ASDGeometry.Complement G))
      (g₀ : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
    let D : ASDGeometry.MetricData G := ⟨g, D', g₀, A⟩
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J Aref
    let H := EndGeometryConstruction.endGeometry E
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H Aref
    ∀ (order : ℕ),
    ∀ (weight : ASDGeometry.Complement G → ℝ) (delta : Bool → ℝ),
    let S : ASDSetup.Raw.{u} d ν xSpec.val :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, R, χ, η, Abar, bd⟩
    S.GeometryConditions → S.BoundaryIsFlat →
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    ∀ (β : Bool → LongitudeForm)
      (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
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
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    per true = -(xSpec.val * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2 ∧
    (ν : ℝ) ^ 2 * ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference =
      4 * (positiveDoublePointCount d : ℝ) * (ell : ℝ) ^ 2 ∧
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (γ : ProperSourceTwoForm d), readsActualCurvature d Ω γ →
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) ∧
      (correctionInteger m : ℝ) / 4 + properSourceIntrinsicIntegral d γ / (8 * Real.pi) =
        (positiveDoublePointCount d : ℝ)) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure S.completion,
      ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ' →
      μ' = S.measure ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric μ' S.reference ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric μ' S.reference =
        4 * (positiveDoublePointCount d : ℝ) * xSpec.val ^ 2) ∧
    let b := fun t x => baseForm t x - xSpec.val • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - xSpec.val • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    ∀ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA →
      ∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let w := fun v => normalChartVector G C z hz hn v
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w₀ := fun i : Fin 4 => w (E₄ i)
      let k := normalCurvatureRead (baseForm t) x - xSpec.val * normalCurvatureRead (A t) x
      let L := fun i j => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (FA q ![w₀ i,w₀ j])
      let c := fun i j : Fin 4 => k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)
      ∃ (hR : q.val ∈ R.neighborhood) (H₀ : E.Fiber q →L[ℂ] E.Fiber q),
        H₀ ^ 2 = -1 ∧
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
        (∀ (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          S.reference.val.val σ q (w v) - B.val.val σ q (w v) =
            ξ q (w v) • H₀ (σ q)) ∧
        (∀ (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v)) =
            (-(xSpec.val * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
        (∀ i j, L i j = c i j • H₀) ∧
        (∀ i j, L i j =
          (normalCurvatureRead (b t) x * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
        (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w₀ i,w₀ j] = 0) ∧
        L 0 1 = k • H₀ ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) =
            (ξ q (w v) * (-c i j)) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          L i j (S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v))) =
            ((xSpec.val * angularCoefficient z (ASDGeometry.normalInclusion v)) * c i j) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 → ∀ r : ℝ,
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = r • σ q ↔
            r = ξ q (w v) * (-c i j)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 →
          (L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = 0 ↔
            ξ q (w v) = 0 ∨ FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          σ q ≠ 0 → xSpec.val ≠ 0 →
          angularCoefficient z (ASDGeometry.normalInclusion v) ≠ 0 →
          (L i j (S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v))) = 0 ↔
            FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
        (∀ i j (e : E.Fiber q), e ≠ 0 → (FA q ![w₀ i,w₀ j] = 0 ↔ c i j = 0)) ∧
        ∀ (hR' : q.val ∈ R.neighborhood) (H' : E.Fiber q →L[ℂ] E.Fiber q),
          (∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) →
          H' = H₀ ∧ H' ^ 2 = -1 ∧
          ∀ i j, L i j = c i j • H' := theSpectralDiagonalReferenceRealizesItsExactDiskCharge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSpectralDiagonalReferenceRealizesItsExactDiskCharge
