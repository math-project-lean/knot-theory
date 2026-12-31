import KnotHolonomy.ProofExecution20261113.OriginalOneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux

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

open scoped Bundle
open KnotHolonomy.FullContracts20261013.ASDSectors
open ASDNormalConventions
open OriginalOneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells
open OriginalOnePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLiteralReferenceChargeCountsThePositiveDoublePoints

universe u

theorem theLiteralReferenceChargeCountsThePositiveDoublePoints :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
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
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ),
    per true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      properSourceIntrinsicIntegral d α =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ))) →
    ∀ (ν : ℕ) (E : ASDSectors.FramedSU2Bundle.{u} d G)
      (J : ASDAdjoint.Geometry E)
      (H : ASDWeightedGauge.EndGeometry E)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (data : ASDGeometry.MetricData G)
      (vol : ASDGeometry.VolumeMeasure G)
      (ref : ASDConfiguration.SmoothSU2Connection E)
      (adj : ASDAdjoint.NativeAdjointConnection E J ref.val.val)
      (endConn : ASDWeightedGauge.NativeEndConnection E H ref.val.val)
      (order : ℕ) (weight : ASDGeometry.Complement G → ℝ)
      (delta : Bool → ℝ) (Red : ASDReference.NormalReduction E)
      (cut : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (bd : ASDReference.BoundaryConnections (K := K)),
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, data, vol, ref, adj, endConn, order, weight, delta,
       Red, cut, η, Abar, bd⟩
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let M := Completion.Ambient d
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (P : M → M) (O : ℝ → Set M)
      (L₀ : Completion.Surface d → Model 2 → M),
    let Tube := ⋃ t, (D' t).chart.target
    0 < s →
    (∀ t, IsOpen (W t)) →
    (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
    (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let sigmaSet := range (Completion.surfaceMap d)
    S.BoundaryIsFlat →
    let Ref := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (α : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Y : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, Ref.val.val σ q v = B.val.val σ q v + α q v • Y q (σ q)) →
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    ∀ (Vlow : Set M), IsOpen Vlow → sigmaSet ⊆ Vlow → Vlow ⊆ Tube →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let baseForm := fun (t : Completion.Surface d) (x : Model 2) =>
      (b₀ (L₀ t x)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun t y => baseForm t y - omega • A t y
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ Vlow →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ∃ hR : q.val ∈ Red.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E Red ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E Red ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure Ref ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure Ref =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 := by
  intro K d β ρ Fs G b₀ hρ hβ hFs hb hend period per m omega hout hin
    hcurv ν E J H atlas data vol ref adj endConn order weight delta Red cut η Abar bd
    S D' A M W s P O L₀ Tube hs ho hw hid hL hsrc hproj hpos haxis hA X
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ : MeasurableSpace X := borel X
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hG φ φ' hφ hd hc hbox hlo hhi sigmaSet hB Ref B hFB α Y hsec
    houter Vlow hv hzV hvTube ε hε hcut baseForm b hAreg hdata
  obtain ⟨e, R₀, f, q₀, hf, hflux, _, hreg, hbase, hcov, _, _, _, _,
      _, _, _, hradius, _, _, hparts⟩ :=
    oneLiteralRawTubeReadsTheSignedDoublePointFluxOnAllShells
      d β ρ Fs b₀ hρ hβ hFs hb hend m omega hout hin hcurv
      ν E J H atlas data vol ref adj endConn order weight delta Red cut η Abar bd
      W s P O L₀ hs ho hw hid hL hsrc hproj hpos haxis hA
  let L := fun t => Completion.surfaceMap d ∘ surfaceChart d t
  let a₀ := fun (t : Completion.Surface d) (x : Model 2) =>
    (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
  have ha : baseForm = a₀ := by
    funext t
    dsimp only [baseForm, a₀, L]
    rw [hL t]
  have hregular (t : Completion.Surface d) (z : Model 4)
      (hz : z ∈ (D' t).chart.source) :
      ContDiffAt ℝ ∞ (baseForm t) (baseCoordinates z) := by
    rw [ha]
    exact hreg t (hAreg t) z hz
  have hframes :
    ∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ Vlow →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (baseForm t) x ∧
      ∃ hR : q.val ∈ Red.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E Red ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E Red ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q) := by
    intro t C z hz hn hy x q Kraw E₄ w
    exact ⟨hregular t z hz, hdata t z hz hn hy⟩
  let ι := fun q : X => q.val
  let χ := fun n => surfaceChart d (e n)
  let V := fun n => L₀ (e n) '' W (e n)
  let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  let Ubase := fun n => Completion.surfaceCore d ⁻¹' (χ n '' W (e n))
  let C := disjointed Ubase
  let μ := properSourceAreaMeasure d
  let unitDisk := Metric.closedBall (0 : ℂ) 1
  let μ₀ := μ.prod (volume : Measure ℂ)
  let k := fun t x => normalCurvatureRead (baseForm t) x - omega * normalCurvatureRead (A t) x
  let k₀ := fun t x => normalCurvatureRead (a₀ t) x - omega * normalCurvatureRead (A t) x
  have hk : k = k₀ := by
    dsimp only [k, k₀]
    rw [ha]
  let Shell := fun R : ℝ => {q : X | ι q ∈ Tube ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
  have hpartition :
    ∀ (R : ℝ) (ψ₀ : ℝ → ℝ), 0 < R → R < s / 2 →
    ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) → ψ₀ R = 1 →
    let Z := fun n => {z : Model 4 | z ∈ (D' (e n)).chart.source ∧
      ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ := fun (n : ℕ) (z : Model 4) =>
      if h : z ∈ Z n then normalChartPoint G (D' (e n)) z h.1 h.2 else q₀
    let U := fun n => {z : Model 4 | baseCoordinates z ∈ D n ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    let T := fun n x =>
      let χ := surfaceChart d (e n)
      G.surfaceOrientation.topForm (χ x)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let c := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k (e n) (baseCoordinates z)
    let sign := fun n (z : Model 4) => Real.sign (T n (baseCoordinates z))
    let radial := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let g := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * radial x.2
    ∃ F : ℕ → Set X,
    Pairwise (AEDisjoint S.measure on F) ∧
    (⋃ n, F n) = Shell R ∧
    (∀ n, MeasurableSet (U n)) ∧
    (∀ n, τ n '' U n = F n) ∧
    (∀ n, U n ⊆ Z n) ∧
    (∀ n, (∫ z in U n, c n z * sign n z) = ∫ x in C n ×ˢ unitDisk, g x ∂μ₀) := by
    intro R ψ₀ hR hrs _hψ _hz _htop Z τ U T c sign radial g
    let targets := fun n => (D' (e n)).chart.target
    let F := fun n => (ι ⁻¹' disjointed targets n) ∩ Shell R
    obtain ⟨_, _, _, _, hpair, hall, hU, him, hsub, _, _, hsigned, _⟩ :=
      hparts R ψ₀ hR hrs
    refine ⟨F, hpair, hall, hU, him, hsub, ?_⟩
    let c₀ := fun n (z : Model 4) => omega / (4 * Real.pi ^ 2) *
      (deriv ψ₀ (normalRadius z) / normalRadius z) * k₀ (e n) (baseCoordinates z)
    have hc₀ : c = c₀ := by
      dsimp only [c, c₀]
      rw [hk]
    rw [hc₀]
    exact hsigned
  obtain ⟨hint, _, hκ⟩ :=
    onePhysicalTestDeterminesTheReferenceChargeFromTheSourceFlux
      S hG φ φ' hφ hd hc hbox hlo hhi hB B hFB α Y hsec
      W s P O L₀ hs hw hid hL hsrc hproj houter Vlow hv hzV hvTube ε hε hcut
      baseForm hAreg hframes rfl ho hpos haxis e q₀ D R₀ Ubase f
      (positiveDoublePointCount d : ℝ) hradius hbase hcov hf hflux hpartition
  exact ⟨hint, hκ⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.ambientT2
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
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
    let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    let per := fun e : Bool => ∫ θ in Icc (-Real.pi) Real.pi, period e θ
    ∀ (m : ℕ) (omega : ℝ),
    per true = -(omega * (2 * Real.pi)) * (correctionInteger m : ℝ) →
    per false = 0 →
    (∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
      properSourceIntrinsicIntegral d α =
        2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ))) →
    ∀ (ν : ℕ) (E : ASDSectors.FramedSU2Bundle.{u} d G)
      (J : ASDAdjoint.Geometry E)
      (H : ASDWeightedGauge.EndGeometry E)
      (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (data : ASDGeometry.MetricData G)
      (vol : ASDGeometry.VolumeMeasure G)
      (ref : ASDConfiguration.SmoothSU2Connection E)
      (adj : ASDAdjoint.NativeAdjointConnection E J ref.val.val)
      (endConn : ASDWeightedGauge.NativeEndConnection E H ref.val.val)
      (order : ℕ) (weight : ASDGeometry.Complement G → ℝ)
      (delta : Bool → ℝ) (Red : ASDReference.NormalReduction E)
      (cut : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (bd : ASDReference.BoundaryConnections (K := K)),
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, data, vol, ref, adj, endConn, order, weight, delta,
       Red, cut, η, Abar, bd⟩
    let D' := S.metricData.normalCharts
    let A := S.metricData.normalConnections
    let M := Completion.Ambient d
    ∀ (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (P : M → M) (O : ℝ → Set M)
      (L₀ : Completion.Surface d → Model 2 → M),
    let Tube := ⋃ t, (D' t).chart.target
    0 < s →
    (∀ t, IsOpen (W t)) →
    (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
    (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
    (∀ t, PositiveNormalChartCondition G (D' t)) →
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) →
    (∀ t, EqOn (A t) (CompletionScalarNormalReadout.chartConnection d t) (W t)) →
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let sigmaSet := range (Completion.surfaceMap d)
    S.BoundaryIsFlat →
    let Ref := S.reference
    ∀ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (α : (q : X) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Y : (q : X) → S.bundle.Fiber q → S.bundle.Fiber q),
    (∀ q v σ, Ref.val.val σ q v = B.val.val σ q v + α q v • Y q (σ q)) →
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    ∀ (Vlow : Set M), IsOpen Vlow → sigmaSet ⊆ Vlow → Vlow ⊆ Tube →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let baseForm := fun (t : Completion.Surface d) (x : Model 2) =>
      (b₀ (L₀ t x)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L₀ t) x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun t y => baseForm t y - omega • A t y
    (∀ t, ContDiff ℝ ∞ (A t)) →
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ Vlow →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ∃ hR : q.val ∈ Red.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E Red ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E Red ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) →
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure Ref ∧
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure Ref =
      4 * (positiveDoublePointCount d : ℝ) * omega ^ 2 := theLiteralReferenceChargeCountsThePositiveDoublePoints.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLiteralReferenceChargeCountsThePositiveDoublePoints
