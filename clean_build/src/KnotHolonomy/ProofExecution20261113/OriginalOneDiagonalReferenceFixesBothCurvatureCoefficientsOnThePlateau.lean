import KnotHolonomy.ProofExecution20261113.OriginalTheDiagonalIntegralReferenceSuppliesThePlateauCurvatureAndNativeDifference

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
open OriginalTheDiagonalIntegralReferenceSuppliesThePlateauCurvatureAndNativeDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau

universe u

/-- Fix the ambient coefficient before selecting a flat comparison. The same
chart then reads the shifted form for every representative of the residue. -/
theorem oneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau :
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
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (coords q v))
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
    let K₀ := fun t x => normalCurvatureRead (baseForm t) x
    let b := fun t x => baseForm t x - omega • A t x
    R.neighborhood = U ∧
    ASDReference.NormalReferenceEquation E R omega η Abar Aref ∧
    (let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
     ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
       (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => ξ t.proj t.2) ∧
     ∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
       ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
         (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
       ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ξ p (X p)) q) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ R.neighborhood,
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E Abar
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E R ⟨q.val,hR⟩ e)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (_hz : z ∈ C.chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      ContDiffAt ℝ ∞ (b t) x ∧
      normalCurvatureRead (b t) x = K₀ t x - omega * normalCurvatureRead (A t) x ∧
      0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2) ∧
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
    (∀ σ q v, Aref.val.val σ q v = B.val.val σ q v +
      ((α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q) v •
        (show E.Fiber q from H q.val (σ q))) ∧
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
      (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E Abar
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          Aref.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
    ∀ (t : Completion.Surface d),
    let C := D' t
    let a := baseForm t
    let L := L₀ t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A t (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    let ξ := (α q.val).comp inc - omega • η q
    0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2 ∧
    (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧ χ (normalRadius z) = 1 ∧
    ContDiffAt ℝ ∞ (fun y => a y - omega • A t y) (baseCoordinates z) ∧
    normalCurvatureRead (fun y => a y - omega • A t y) (baseCoordinates z) =
      K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A t (baseCoordinates z) (baseCoordinates u) =
        b' (baseCoordinates u)) ∧
    (∀ u : Model 2, α q.val (inc (w (ASDGeometry.normalInclusion u))) = 0) ∧
    FB q = 0 ∧
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E Abar
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) =
        (b' (ASDGeometry.baseCoordinates (E₄ i)) +
          omega * A t (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A t (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) ∧
    (∀ u : Model 4, ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    (∀ v : Model 2, ξ (w (ASDGeometry.normalInclusion v)) =
      -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
      Aref.val.val σ q (w u) - B.val.val σ q (w u) =
        (b' (baseCoordinates u) - omega * angularCoefficient z u) •
          (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q (w₀ i)) =
        (omega * (angularCoefficient z (E₄ i) +
          A t (baseCoordinates z) (baseCoordinates (E₄ i)))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ e : E.Fiber q, ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e) ∧
    ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
      (∀ (FA : ASDClosedGraph.TwoForm E),
        (∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            ((K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z)) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
        ∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            (normalCurvatureRead (fun x => a x - omega • A t x) (baseCoordinates z) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        Aref.val.val σ q (w₀ i) - B.val.val σ q (w₀ i) =
          ((b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • H₀)
            (σ q) := by
  intro K d G E coords J H D' T hT hsurf U R
    W L₀ P O s δ ρ V b₀ α A χ η omega hδ hρ hV hsub hα hsmooth
    hW hL hsource hP hA baseForm ha hχ hη bd ηe bEnd Abar Aref hdiag K₀ b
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
  obtain ⟨hU, hnormal, hξ, _hfree, B, hflat, hrestrict, href, hcharts⟩ :=
    theDiagonalIntegralReferenceSuppliesThePlateauCurvatureAndNativeDifference.{u}
      d D' hT hsurf W L₀ P O s δ ρ V b₀ α A χ η omega
      hδ hρ hV hsub hα hsmooth hW hL hsource hP hA ha hχ hη
      bd ηe bEnd Abar Aref hdiag
  refine ⟨hU, hnormal, hξ, ?_, ?_, B, hflat, hrestrict, href, ?_, hcharts⟩
  · intro t C z hz hn hv q
    obtain ⟨hR, hlocal⟩ := hcharts t z hz hn hv
    obtain ⟨_hpos, _hr, _hlt, _hgerm, _hone, _hshift, _hK, _hpoint, _hφ, _hPy,
      _has, _hloc, _hder, _hnormal, _hzero, hcurv, _hdiff⟩ := hlocal
    exact ⟨hR, hcurv⟩
  · intro t C z hz hn hv x
    obtain ⟨_hR, hlocal⟩ := hcharts t z hz hn hv
    obtain ⟨hpos, hr, hlt, _hgerm, _hone, hshift, hK, _hrest⟩ := hlocal
    exact ⟨hshift, hK, hpos, hr, hlt⟩
  · intro t C z hz hn hv x q Kbase E₄ w
    obtain ⟨hR, hlocal⟩ := hcharts t z hz hn hv
    obtain ⟨_hpos, _hr, _hlt, hgerm, _hone, _hshift, _hK, _hpoint, _hφ, _hPy,
      has, _hloc, _hder, _hvanish, _hzero, hcurv, _hbar, _hsub, _hraw, _hcoeff,
      _haxis, _hfull, _hbase, _hang, _hres, hread⟩ := hlocal
    refine ⟨has, hgerm, hR, hcurv, ?_⟩
    intro H₀ hH
    exact (hread H₀ hH).2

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
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (coords q v))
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
    let K₀ := fun t x => normalCurvatureRead (baseForm t) x
    let b := fun t x => baseForm t x - omega • A t x
    R.neighborhood = U ∧
    ASDReference.NormalReferenceEquation E R omega η Abar Aref ∧
    (let ξ := fun q : ASDGeometry.Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
     ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
       (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => ξ t.proj t.2) ∧
     ∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
       ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
         (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
       ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ξ p (X p)) q) ∧
    (∀ (t : Completion.Surface d),
      let C := D' t
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let q := normalChartPoint G C z hz hn
      ∃ hR : q.val ∈ R.neighborhood,
      let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E Abar
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ t (baseCoordinates z) * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E R ⟨q.val,hR⟩ e)) ∧
    (∀ t : Completion.Surface d,
      let C := D' t
      ∀ (z : Model 4) (_hz : z ∈ C.chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      C.chart z ∈ V →
      let x := baseCoordinates z
      ContDiffAt ℝ ∞ (b t) x ∧
      normalCurvatureRead (b t) x = K₀ t x - omega * normalCurvatureRead (A t) x ∧
      0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2) ∧
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
    (∀ σ q v, Aref.val.val σ q v = B.val.val σ q v +
      ((α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q) v •
        (show E.Fiber q from H q.val (σ q))) ∧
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
      (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧
      ∃ hR : q.val ∈ R.neighborhood,
      (∀ i j : Fin 4, i < j →
        let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
        let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
        ∀ e : E.AmbientFiber q.val,
          ASDCharacteristicNumbers.ambientCurvatureAction E Abar
            (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
            (FiberBundle.extend SU2Model e) q.val =
            (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
              ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
      ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
        (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
        ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
          ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
          Aref.val.val σ q (w i) - B.val.val σ q (w i) =
            ((b t x (baseCoordinates (E₄ i)) -
              omega * angularCoefficient z (E₄ i)) • H₀) (σ q)) ∧
    ∀ (t : Completion.Surface d),
    let C := D' t
    let a := baseForm t
    let L := L₀ t
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A t (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    let ξ := (α q.val).comp inc - omega • η q
    0 < normalRadius z ∧ normalRadius z < δ ∧ normalRadius z < ρ / 2 ∧
    (∀ᶠ r in 𝓝 (normalRadius z), χ r = 1) ∧ χ (normalRadius z) = 1 ∧
    ContDiffAt ℝ ∞ (fun y => a y - omega • A t y) (baseCoordinates z) ∧
    normalCurvatureRead (fun y => a y - omega • A t y) (baseCoordinates z) =
      K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A t (baseCoordinates z) (baseCoordinates u) =
        b' (baseCoordinates u)) ∧
    (∀ u : Model 2, α q.val (inc (w (ASDGeometry.normalInclusion u))) = 0) ∧
    FB q = 0 ∧
    (∀ i j : Fin 4, i < j →
      let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
      let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
      ∀ e : E.AmbientFiber q.val,
        ASDCharacteristicNumbers.ambientCurvatureAction E Abar
          (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
          (FiberBundle.extend SU2Model e) q.val =
          (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
            ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) =
        (b' (ASDGeometry.baseCoordinates (E₄ i)) +
          omega * A t (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A t (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) ∧
    (∀ u : Model 4, ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    (∀ v : Model 2, ξ (w (ASDGeometry.normalInclusion v)) =
      -(omega * angularCoefficient z (ASDGeometry.normalInclusion v))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A t (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
      Aref.val.val σ q (w u) - B.val.val σ q (w u) =
        (b' (baseCoordinates u) - omega * angularCoefficient z u) •
          (show E.Fiber q from H q.val (σ q))) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from Aref.val.val (fun p => σ p.val) q (w₀ i)) =
        (omega * (angularCoefficient z (E₄ i) +
          A t (baseCoordinates z) (baseCoordinates (E₄ i)))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ e : E.Fiber q, ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e) ∧
    ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
      (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
      (∀ (FA : ASDClosedGraph.TwoForm E),
        (∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            ((K₀ - omega * normalCurvatureRead (A t) (baseCoordinates z)) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) →
        ∀ i j : Fin 4, i < j →
          ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w₀ i,w₀ j]) =
            (normalCurvatureRead (fun x => a x - omega • A t x) (baseCoordinates z) *
              ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
      ∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection E),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        Aref.val.val σ q (w₀ i) - B.val.val σ q (w₀ i) =
          ((b' (baseCoordinates (E₄ i)) - omega * angularCoefficient z (E₄ i)) • H₀)
            (σ q) := oneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalReferenceFixesBothCurvatureCoefficientsOnThePlateau
