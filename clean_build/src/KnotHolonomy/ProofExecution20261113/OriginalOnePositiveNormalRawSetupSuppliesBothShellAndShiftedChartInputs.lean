import KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau
import KnotHolonomy.ProofExecution20261113.EndGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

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
open OriginalOneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs

universe u

/-- Read the two shell inputs on the literal raw setup. Both use the same
flat connection, normal reduction, plateau and ambient coefficient. -/
theorem onePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs :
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
    let K₀ := fun t x => normalCurvatureRead (baseForm t) x
    let b := fun t x => baseForm t x - omega • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    S.GeometryConditions ∧ S.BoundaryIsFlat ∧
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    S.normalReduction.neighborhood = U ∧
    ASDReference.NormalReferenceEquation S.bundle S.normalReduction omega S.angularForm S.ambientReference S.reference ∧
    (ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
       (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => ξ t.proj t.2) ∧
     ∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
       ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
         (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
       ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ξ p (X p)) q) ∧
  0 < s ∧
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) ∧
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) ∧
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    range (Completion.surfaceMap d) ⊆ T ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) ∧
    IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ V ⊆ T ∧
    0 < ρ / 2 ∧ (∀ r : ℝ, 0 ≤ r → r < ρ / 2 → S.cutoff r = 1) ∧
    (∀ t, ContDiff ℝ ∞ (S.metricData.normalConnections t)) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : S.bundle.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction S.bundle S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (_hz : z ∈ C.chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      ContDiffAt ℝ ∞ (b t) x ∧
      normalCurvatureRead (b t) x = K₀ t x - omega * normalCurvatureRead (A t) x ∧
      0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (baseForm t) x ∧
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : S.bundle.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction S.bundle S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
        (∀ e : S.bundle.Fiber q, H₀ e = ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
    ∀ t : Completion.Surface d,
      let C := S.metricData.normalCharts t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let w := fun v => normalChartVector G C z hz hn v
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w₀ := fun i : Fin 4 => w (E₄ i)
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      (∀ v : Model 4, ξ q (w v) = b t x (baseCoordinates v) - omega * angularCoefficient z v) ∧
      (∀ v : Model 2, ξ q (w (ASDGeometry.normalInclusion v)) =
        -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
        (∀ e : S.bundle.Fiber q, H₀ e = ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) →
        (∀ (σ : ASDAdjoint.OriginalSection S.bundle) (v : Model 4),
          S.reference.val.val σ q (w v) - B.val.val σ q (w v) =
            (b t x (baseCoordinates v) - omega * angularCoefficient z v) • H₀ (σ q)) ∧
        (∀ (σ : ASDAdjoint.OriginalSection S.bundle) (v : Model 2),
          S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v)) =
            (-(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
        ∀ FA : ASDClosedGraph.TwoForm S.bundle,
          (∀ i j : Fin 4, i < j →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
              ((K₀ t x - omega * normalCurvatureRead (A t) x) *
                ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
          ∀ i j : Fin 4, i < j →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
              (normalCurvatureRead (b t) x *
                ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀ := by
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
  intro μ J Dref H DE order weight delta S hgeom hboundary K₀ b ξ F
  obtain ⟨hU, hnormal, hξ, hambient, hshift, B, hflat, _hrestrict, href, hlocal, hfull⟩ :=
    oneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau.{u}
      d D' hT hsurf W L₀ P O s δ ρ V b₀ α A χ η omega
      hδ hρ hV hsub hα hsmooth hW hL hsource hP hA ha hχ hη
      bd ηe bEnd Abar Aref hdiag
  have hVT : V ⊆ T :=
    subset_closure.trans (hsub.trans (hcover δ hδ hδs))
  have hcut : ∀ r : ℝ, 0 ≤ r → r < ρ / 2 → S.cutoff r = 1 :=
    fun r hr hlt => hχ r hr hlt.le
  have hrad : ∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a) :=
    fun t w hw => (hP t w hw).2
  have hline : ∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q) :=
    fun q v σ => href σ q v
  refine ⟨B, hgeom, hboundary, hflat, hline, hU, hnormal, hξ,
    hs, hwindows, hidem, hL₀, hsource, hP, hends, hsurf, hrad,
    hV, hsurfV, hVT, lt_trans hδ hρ, hcut, hA, hambient, hshift, hlocal, ?_⟩
  intro t C z hz hn hv x q w E₄ w₀
  obtain ⟨hR, hpoint⟩ := hfull t z hz hn hv
  obtain ⟨_hpos, _hr, _hlt, _hgerm, _hone, _hshift, _hK, _hpoint, _hφ, _hPy,
    _has, _hloc, _hder, _hvanish, _hzero, _hcurv, _hbar, _hsub, _hraw, hcoeff,
    haxis, _hfull, hbase, _hang, hres, hread⟩ := hpoint
  refine ⟨hR, hcoeff, haxis, ?_⟩
  intro H₀ hH
  have hdiagV : ∀ e : S.bundle.Fiber q, H₀ e = F q e :=
    fun e => (hH e).trans (hres e)
  refine ⟨?_, ?_, (hread H₀ hH).1⟩
  · intro σ v
    rw [hdiagV]
    exact hbase σ v
  · intro σ v
    have hnormalV : ξ q (w (ASDGeometry.normalInclusion v)) =
        -(omega * angularCoefficient z (ASDGeometry.normalInclusion v)) := haxis v
    rw [hdiagV, ← hnormalV, hline, add_sub_cancel_left]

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
    let K₀ := fun t x => normalCurvatureRead (baseForm t) x
    let b := fun t x => baseForm t x - omega • A t x
    let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • S.angularForm q
    let F := fun (q : ASDGeometry.Complement G) (v : S.bundle.Fiber q) =>
      (show S.bundle.Fiber q from Hdiag q.val v)
    ∃ B : ASDConfiguration.SmoothSU2Connection S.bundle,
    S.GeometryConditions ∧ S.BoundaryIsFlat ∧
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 ∧
    (∀ q v σ, S.reference.val.val σ q v = B.val.val σ q v + ξ q v • F q (σ q)) ∧
    S.normalReduction.neighborhood = U ∧
    ASDReference.NormalReferenceEquation S.bundle S.normalReduction omega S.angularForm S.ambientReference S.reference ∧
    (ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
       (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => ξ t.proj t.2) ∧
     ∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
       ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
         (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
       ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ξ p (X p)) q) ∧
  0 < s ∧
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) ∧
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) ∧
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    range (Completion.surfaceMap d) ⊆ T ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) ∧
    IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ V ⊆ T ∧
    0 < ρ / 2 ∧ (∀ r : ℝ, 0 ≤ r → r < ρ / 2 → S.cutoff r = 1) ∧
    (∀ t, ContDiff ℝ ∞ (S.metricData.normalConnections t)) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : S.bundle.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction S.bundle S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (_hz : z ∈ C.chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      ContDiffAt ℝ ∞ (b t) x ∧
      normalCurvatureRead (b t) x = K₀ t x - omega * normalCurvatureRead (A t) x ∧
      0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let K₀ := normalCurvatureRead (baseForm t) x
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
      ContDiffAt ℝ ∞ (baseForm t) x ∧
      (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : S.bundle.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction S.bundle S.ambientReference
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
        (∀ e : S.bundle.Fiber q, H₀ e = ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
          S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
    ∀ t : Completion.Surface d,
      let C := S.metricData.normalCharts t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      let q := normalChartPoint G C z hz hn
      let w := fun v => normalChartVector G C z hz hn v
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let w₀ := fun i : Fin 4 => w (E₄ i)
      ∃ hR : q.val ∈ S.normalReduction.neighborhood,
      (∀ v : Model 4, ξ q (w v) = b t x (baseCoordinates v) - omega * angularCoefficient z v) ∧
      (∀ v : Model 2, ξ q (w (ASDGeometry.normalInclusion v)) =
        -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
        (∀ e : S.bundle.Fiber q, H₀ e = ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ e) →
        (∀ (σ : ASDAdjoint.OriginalSection S.bundle) (v : Model 4),
          S.reference.val.val σ q (w v) - B.val.val σ q (w v) =
            (b t x (baseCoordinates v) - omega * angularCoefficient z v) • H₀ (σ q)) ∧
        (∀ (σ : ASDAdjoint.OriginalSection S.bundle) (v : Model 2),
          S.reference.val.val σ q (w (ASDGeometry.normalInclusion v)) -
            B.val.val σ q (w (ASDGeometry.normalInclusion v)) =
            (-(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) • H₀ (σ q)) ∧
        ∀ FA : ASDClosedGraph.TwoForm S.bundle,
          (∀ i j : Fin 4, i < j →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
              ((K₀ t x - omega * normalCurvatureRead (A t) x) *
                ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
          ∀ i j : Fin 4, i < j →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
              (normalCurvatureRead (b t) x *
                ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀ := onePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePositiveNormalRawSetupSuppliesBothShellAndShiftedChartInputs
