import KnotHolonomy.ProofExecution20261113.OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame
import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs
import KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase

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
open OriginalTheShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame
open ASDNormalConventions (axisCoordinates)
open OriginalOnePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs
open OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLiteralDiagonalReferenceSuppliesTheAxisAndTheChargeTest

universe u

/-- Recover the actual zero section from the tube projection. The global flat
connection and the local curvature and difference formulas use one witness. -/
theorem oneLiteralDiagonalReferenceSuppliesTheAxisAndTheChargeTest :
∀ {K : Representative} (d : ImmersedDisk K),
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
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
      (omega : ℝ),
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
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η α omega bd ηe bEnd Abar Aref →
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
    ∀ (ν : ℕ) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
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
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, R, χ, η, Abar, bd⟩
    S.GeometryConditions → S.BoundaryIsFlat →
    let b := fun t x => baseForm t x - omega • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) ∧
    IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ V ⊆ T ∧
    0 < ρ / 2 ∧ (∀ r : ℝ, 0 ≤ r → r < ρ / 2 → S.cutoff r = 1) ∧
    (∀ t, ContDiff ℝ ∞ (S.metricData.normalConnections t)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ∃ hR : q.val ∈ R.neighborhood,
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
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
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
      let k := normalCurvatureRead (baseForm t) x - omega * normalCurvatureRead (A t) x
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
            (-(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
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
            ((omega * angularCoefficient z (ASDGeometry.normalInclusion v)) * c i j) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 → ∀ r : ℝ,
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = r • σ q ↔
            r = ξ q (w v) * (-c i j)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 →
          (L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = 0 ↔
            ξ q (w v) = 0 ∨ FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          σ q ≠ 0 → omega ≠ 0 →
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
  intro K d G E coords Jdiag Hdiag D' T hT hsurf U R
    W L₀ P O s δ ρ V b₀ α A χ η omega hδ hρ hV hsub hα hsmooth
    hW hL hsource hP hA baseForm ha hχ hη bd ηe bEnd Abar Aref hdiag
    hs hwindows hidem hL₀ hends hsurfV hδs hcover ν atlas g g₀ D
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
  intro μ J Dref H DE order weight delta S hgeom hboundary b ξ F
  let _ := G.ambientT2
  obtain ⟨B, _, _, hflat, hline, _, _, _, hs₁, hw₁, hid₁, hL₁, hsrc₁, hP₁,
      _, _, _, hv, hzV, hvT, hhalf, hone, hreg, _, _, hlocal, hfull⟩ :=
    onePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs.{u}
      d D' hT hsurf W L₀ P O s δ ρ V b₀ α A χ η omega
      hδ hρ hV hsub hα hsmooth hW hL hsource hP hA ha hχ hη
      bd ηe bEnd Abar Aref hdiag hs hwindows hidem hL₀ hends hsurfV hδs hcover
      ν atlas g g₀ order weight delta hgeom hboundary
  obtain ⟨_, _, _, hcharts, _, _⟩ :=
    theTubeProjectionFixesTheActualSurfaceAndReadsEachBase
      G D' W s P O L₀ hs₁ hw₁ hid₁ hL₁ hsrc₁ hP₁
  have haxis : ∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x) := by
    intro t x hx
    have hbase := ((hcharts t).2.1 x hx).2.1
    exact hbase.trans (congrFun (hL₁ t) x)
  refine ⟨B, hflat, hline, haxis, hv, hzV, hvT, hhalf, hone, hreg, ?_, ?_⟩
  · intro t C z hz hn hy x q K₀ E₄ w
    obtain ⟨_, _, hR, hcurv, hdiff⟩ := hlocal t z hz hn hy
    exact ⟨hR, hcurv, hdiff⟩
  intro FA hFA t C z hz hn hy x q w E₄ w₀ k L c
  obtain ⟨hbase, hplateau, hR, hamb, _⟩ := hlocal t z hz hn hy
  obtain ⟨_, _, _, _, _, H₀, hsq, hres, hcoef, hshift, hzero, h01, hcompose,
      _, hcomm, hdetect, _, hunique, _⟩ :=
    theShiftedBaseCurvatureReadsBothOrdersOfTheReferenceFrame S hgeom FA hFA t
      (baseForm t) z hz hn hbase (hA t).contDiffAt hplateau hR hamb
  obtain ⟨_, hvξ, hvn, heq⟩ := hfull t z hz hn hy
  obtain ⟨hconn, hnorm, _⟩ := heq H₀ hres
  have hξconn : ∀ (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
      S.reference.val.val σ q (w v) - B.val.val σ q (w v) =
        ξ q (w v) • H₀ (σ q) := by
    intro σ v
    exact (hconn σ v).trans (congrArg (fun r : ℝ => r • H₀ (σ q)) (hvξ v).symm)
  have hcontract : ∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
      L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) =
        (ξ q (w v) * (-c i j)) • σ q := by
    intro i j σ v
    have heval : L i j (H₀ (σ q)) = (-c i j) • σ q := hcompose i j (σ q)
    rw [hξconn, ContinuousLinearMap.map_smul_of_tower, heval, smul_smul]
  have hread : ∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
      σ q ≠ 0 → ∀ r : ℝ,
      L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = r • σ q ↔
        r = ξ q (w v) * (-c i j) := by
    intro i j σ v hσ r
    rw [hcontract]
    constructor
    · intro h
      exact (smul_left_injective ℝ hσ h).symm
    · intro h
      rw [h]
  have hvanish : ∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
      σ q ≠ 0 →
      (L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = 0 ↔
        ξ q (w v) = 0 ∨ FA q ![w₀ i,w₀ j] = 0) := by
    intro i j σ v hσ
    have htest := hread i j σ v hσ 0
    have hscalar : (0 : ℝ) = ξ q (w v) * (-c i j) ↔
        ξ q (w v) = 0 ∨ c i j = 0 := by
      constructor
      · intro hh
        rcases mul_eq_zero.mp hh.symm with hξ | hc
        · exact Or.inl hξ
        · exact Or.inr (neg_eq_zero.mp hc)
      · rintro (hξ | hc)
        · rw [hξ, zero_mul]
        · rw [hc, neg_zero, mul_zero]
    rw [zero_smul, hscalar] at htest
    have hz : FA q ![w₀ i,w₀ j] = 0 ↔ c i j = 0 := hdetect i j (σ q) hσ
    rw [hz]
    exact htest
  refine ⟨hR, H₀, hsq, hres, hξconn, hnorm, hcoef, hshift, hzero, h01,
    hcontract, ?_, hread, hvanish, ?_, hcomm, hdetect, hunique⟩
  · intro i j σ v
    have hv : ξ q (w (ASDGeometry.normalInclusion v)) =
        -(omega * angularCoefficient z (ASDGeometry.normalInclusion v)) := hvn v
    rw [hcontract, hv, neg_mul_neg]
  · intro i j σ v hσ hω hang
    have hv : ξ q (w (ASDGeometry.normalInclusion v)) ≠ 0 := by
      have hh : ξ q (w (ASDGeometry.normalInclusion v)) =
          -(omega * angularCoefficient z (ASDGeometry.normalInclusion v)) := hvn v
      rw [hh]
      exact neg_ne_zero.mpr (mul_ne_zero hω hang)
    rw [hvanish i j σ _ hσ, or_iff_right hv]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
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
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
      (omega : ℝ),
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
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η α omega bd ηe bEnd Abar Aref →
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
    ∀ (ν : ℕ) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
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
    let S : ASDSetup.Raw.{u} d ν omega :=
      ⟨G, E, J, H, atlas, D, μ, Aref, Dref, DE, order, weight, delta, R, χ, η, Abar, bd⟩
    S.GeometryConditions → S.BoundaryIsFlat →
    let b := fun t x => baseForm t x - omega • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    (∀ t, ∀ x ∈ W t,
      (D' t).chart (axisCoordinates x) = Completion.surfaceMap d (surfaceChart d t x)) ∧
    IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ V ⊆ T ∧
    0 < ρ / 2 ∧ (∀ r : ℝ, 0 ≤ r → r < ρ / 2 → S.cutoff r = 1) ∧
    (∀ t, ContDiff ℝ ∞ (S.metricData.normalConnections t)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ∃ hR : q.val ∈ R.neighborhood,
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
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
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
      let k := normalCurvatureRead (baseForm t) x - omega * normalCurvatureRead (A t) x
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
            (-(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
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
            ((omega * angularCoefficient z (ASDGeometry.normalInclusion v)) * c i j) • σ q) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 → ∀ r : ℝ,
          L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = r • σ q ↔
            r = ξ q (w v) * (-c i j)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 4),
          σ q ≠ 0 →
          (L i j (S.reference.val.val σ q (w v) - B.val.val σ q (w v)) = 0 ↔
            ξ q (w v) = 0 ∨ FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j (σ : ASDAdjoint.OriginalSection E) (v : Model 2),
          σ q ≠ 0 → omega ≠ 0 →
          angularCoefficient z (ASDGeometry.normalInclusion v) ≠ 0 →
          (L i j (S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v))) = 0 ↔
            FA q ![w₀ i,w₀ j] = 0)) ∧
        (∀ i j m n, (L i j).comp (L m n) = (L m n).comp (L i j)) ∧
        (∀ i j (e : E.Fiber q), e ≠ 0 → (FA q ![w₀ i,w₀ j] = 0 ↔ c i j = 0)) ∧
        ∀ (hR' : q.val ∈ R.neighborhood) (H' : E.Fiber q →L[ℂ] E.Fiber q),
          (∀ e : E.Fiber q, H' e = ASDReference.residueAction E R ⟨q.val,hR'⟩ e) →
          H' = H₀ ∧ H' ^ 2 = -1 ∧
          ∀ i j, L i j = c i j • H' := oneLiteralDiagonalReferenceSuppliesTheAxisAndTheChargeTest.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLiteralDiagonalReferenceSuppliesTheAxisAndTheChargeTest
