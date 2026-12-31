import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientPlateauReadsTheBaseFormInEveryAdaptedChart
import KnotHolonomy.ProofExecution20261113.OriginalDiagonalTubeSuppliesTheActualAmbientCurvatureAndFlatDifference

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

open OriginalTheAmbientPlateauReadsTheBaseFormInEveryAdaptedChart
open OriginalDiagonalTubeSuppliesTheActualAmbientCurvatureAndFlatDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualPlateauGivesBothNormalCurvatureAndReferenceDifferences

universe u

-- Keep the normalization of the angular term explicit. The cutoff scales
-- both summands, but only the connection summand enters the base shift.
private theorem angular_correction
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {J : Type*} [AddCommGroup J] [Module ℝ J] [TopologicalSpace J]
    (w : Model 4 → F) (inc : F →L[ℝ] J)
    (α : J →L[ℝ] ℝ) (η : F →L[ℝ] ℝ)
    (z : Model 4) (a A : Model 2 →L[ℝ] ℝ)
    (omega c : ℝ)
    (hα : ∀ u, α (inc (w u)) = a (baseCoordinates u))
    (hη : ∀ u, η (w u) = c * (angularCoefficient z u + A (baseCoordinates u))) :
    let ξ := α.comp inc - omega • η
    let b' := a - omega • A
    (∀ u, ξ (w u) = a (baseCoordinates u) -
      omega * (c * (angularCoefficient z u + A (baseCoordinates u)))) ∧
    (c = 1 → ∀ u, ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) := by
  intro ξ b'
  have hread (u : Model 4) :
      ξ (w u) = a (baseCoordinates u) -
        omega * (c * (angularCoefficient z u + A (baseCoordinates u))) := by
    unfold ξ
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, smul_eq_mul, hα u, hη u]
  refine ⟨hread, ?_⟩
  intro hc u
  have hshift : b' (baseCoordinates u) =
      a (baseCoordinates u) - omega * A (baseCoordinates u) := by
    unfold b'
    rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [hread u, hc, one_mul, mul_add, hshift, sub_sub,
    add_comm (omega * angularCoefficient z u)]

-- Subtract in the actual ambient fiber, after the restriction has been
-- evaluated. No choice of frame is needed for this cancellation.
private theorem remove_connection_term
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {x y : F} (v : F) (s t : ℝ)
    (h : x - y = (s + t) • v) :
    x - y - t • v = s • v := by
  rw [h, add_smul, add_sub_cancel_right]

private theorem read_reference_term
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {x y : F} (v : F) {s t : ℝ}
    (h : x = y + s • v) (he : s = t) :
    x - y = t • v := by
  rw [h, add_sub_cancel_left, he]

/-- The chart target lies in the union defining the reduction, so the
curvature and restriction formulas apply at the same off-axis point.
The last clauses use just the local angular reading and the pointwise
reference equation. They do not require a second flat connection. -/
theorem theActualPlateauGivesBothNormalCurvatureAndReferenceDifferences :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
    R.neighborhood = U →
    ∀ (t : Completion.Surface d),
    let C := D' t
    ∀ (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    IsOpen V →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ContDiffOn ℝ ∞ a W →
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => α p (X p)) q) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      α q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ (omega : ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
      (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    (ContDiff ℝ ∞ A →
      ContDiffAt ℝ ∞ (fun x => a x - omega • A x) (baseCoordinates z)) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A (baseCoordinates z) (baseCoordinates u) =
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
          omega * A (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    ∀ (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    (∀ u : Model 4, η q (w u) = χ (normalRadius z) *
      (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u))) →
    let ξ := (α q.val).comp inc - omega • η q
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)))) ∧
    (χ (normalRadius z) = 1 → ∀ u : Model 4,
      ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    ∀ Aref : ASDConfiguration.SmoothSU2Connection E,
      (∀ σ v, Aref.val.val σ q v = B.val.val σ q v +
        ξ v • (show E.Fiber q from H q.val (σ q))) →
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
      (χ (normalRadius z) = 1 →
        ∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
          Aref.val.val σ q (w u) - B.val.val σ q (w u) =
            (b' (baseCoordinates u) - omega * angularCoefficient z u) •
              (show E.Fiber q from H q.val (σ q))) := by
  intro K d G E coords J H D' T hT hsurf U R hU t C
    W L P V b₀ α hW hL hbase hP hV hα a ha hfield Abar hbar B hflat hrestrict
    omega A z hz hn hv q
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
  have htarget : q.val ∈ (D' t).chart.target := C.chart.map_source hz
  have hR : q.val ∈ R.neighborhood := by
    rw [hU]
    change q.val ∈ ⋃ s, (D' s).chart.target
    exact mem_iUnion.mpr ⟨t, htarget⟩
  refine ⟨hR, ?_⟩
  intro φ w inc FB K₀ b' E₄ w₀
  have hplateau := theAmbientPlateauReadsTheBaseFormInEveryAdaptedChart
    G C W L P V b₀ α hW hL hbase hP hV hα ha
  obtain ⟨_hwindow, has, hloc, hd, hpush, hnormal, _hcartan⟩ :=
    hplateau.2.2 z hz hv
  have hφ : φ q.val = baseCoordinates z :=
    congrArg baseCoordinates (C.chart.left_inv hz)
  have hcomponent (u : Model 4) :
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) :=
    (hpush hn u).2
  have hshift (u : Model 4) :
      α q.val (inc (w u)) - omega * A (baseCoordinates z) (baseCoordinates u) =
        b' (baseCoordinates u) := by
    unfold b'
    rw [hcomponent, _root_.sub_apply, _root_.smul_apply,
      smul_eq_mul]
  obtain ⟨hzero, hcurv, hdiff⟩ :=
    diagonal_tube_supplies_the_actual_ambient_curvature_and_flat_difference.{u}
      G U hsurf α hfield Abar hbar B hflat hrestrict C z hz hn hR omega A a has hloc
  have hsmooth (hA : ContDiff ℝ ∞ A) :
      ContDiffAt ℝ ∞ (fun x => a x - omega • A x) (baseCoordinates z) :=
    has.sub ((contDiffAt_const (c := omega)).smul hA.contDiffAt)
  refine ⟨hsmooth, rfl, hφ, hP z hz, has, hloc, ?_, ?_, hzero, hcurv, hdiff, ?_, ?_⟩
  · intro u
    refine ⟨?_, hcomponent u, hshift u⟩
    exact (congrArg (mvfderiv (𝓡 4) φ q.val) (hpush hn u).1).trans (hd u).1
  · intro u
    exact (congrArg (α q.val) (hpush hn (ASDGeometry.normalInclusion u)).1).trans
      (hnormal u)
  · intro i σ hσ
    exact remove_connection_term
      (ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val))
      (b' (baseCoordinates (E₄ i)))
      (omega * A (baseCoordinates z) (baseCoordinates (E₄ i))) (hdiff i σ hσ)
  · intro χ η hη ξ
    obtain ⟨hfull, hone⟩ :=
      angular_correction w inc (α q.val) (η q) z
        (a (baseCoordinates z)) (A (baseCoordinates z)) omega (χ (normalRadius z))
        hcomponent hη
    refine ⟨hfull, hone, ?_⟩
    intro Aref href
    constructor
    · intro σ u
      exact read_reference_term (show E.Fiber q from H q.val (σ q))
        (href σ (w u)) (hfull u)
    · intro hc σ u
      exact read_reference_term (show E.Fiber q from H q.val (σ q))
        (href σ (w u)) (hone hc u)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
    R.neighborhood = U →
    ∀ (t : Completion.Surface d),
    let C := D' t
    ∀ (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    IsOpen V →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ContDiffOn ℝ ∞ a W →
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => α p (X p)) q) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      α q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ (omega : ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
      (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    let q := normalChartPoint G C z hz hn
    ∃ hR : q.val ∈ R.neighborhood,
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let w := fun u => normalChartVector G C z hz hn u
    let inc := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • A (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
    (ContDiff ℝ ∞ A →
      ContDiffAt ℝ ∞ (fun x => a x - omega • A x) (baseCoordinates z)) ∧
    q.val = C.chart z ∧
    φ q.val = baseCoordinates z ∧
    P q.val = L (baseCoordinates z) ∧
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 q.val, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u : Model 4,
      mvfderiv (𝓡 4) φ q.val (inc (w u)) = baseCoordinates u ∧
      α q.val (inc (w u)) = a (baseCoordinates z) (baseCoordinates u) ∧
      α q.val (inc (w u)) - omega * A (baseCoordinates z) (baseCoordinates u) =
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
          omega * A (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    (∀ (i : Fin 4) (σ : (p : Completion.Ambient d) → E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      Abar σ q.val (inc (w₀ i)) -
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q (w₀ i)) -
        (omega * A (baseCoordinates z) (baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val) =
        b' (baseCoordinates (E₄ i)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) ∧
    ∀ (χ : ℝ → ℝ)
      (η : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    (∀ u : Model 4, η q (w u) = χ (normalRadius z) *
      (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u))) →
    let ξ := (α q.val).comp inc - omega • η q
    (∀ u : Model 4,
      ξ (w u) = a (baseCoordinates z) (baseCoordinates u) -
        omega * (χ (normalRadius z) *
          (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)))) ∧
    (χ (normalRadius z) = 1 → ∀ u : Model 4,
      ξ (w u) = b' (baseCoordinates u) - omega * angularCoefficient z u) ∧
    ∀ Aref : ASDConfiguration.SmoothSU2Connection E,
      (∀ σ v, Aref.val.val σ q v = B.val.val σ q v +
        ξ v • (show E.Fiber q from H q.val (σ q))) →
      (∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
        Aref.val.val σ q (w u) - B.val.val σ q (w u) =
          (a (baseCoordinates z) (baseCoordinates u) -
            omega * (χ (normalRadius z) *
              (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)))) •
            (show E.Fiber q from H q.val (σ q))) ∧
      (χ (normalRadius z) = 1 →
        ∀ (σ : ∀ p, E.Fiber p) (u : Model 4),
          Aref.val.val σ q (w u) - B.val.val σ q (w u) =
            (b' (baseCoordinates u) - omega * angularCoefficient z u) •
              (show E.Fiber q from H q.val (σ q))) := theActualPlateauGivesBothNormalCurvatureAndReferenceDifferences.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualPlateauGivesBothNormalCurvatureAndReferenceDifferences
