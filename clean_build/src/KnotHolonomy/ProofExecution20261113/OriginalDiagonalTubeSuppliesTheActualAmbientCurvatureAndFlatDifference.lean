import KnotHolonomy.ProofExecution20261113.OriginalBasePullbackReadsTheActualAmbientCartanDifference
import KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalConnectionHasItsActualCurvatureAction
import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.FullContracts20261013.ASDClosedGraph

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open KnotHolonomy.ProofExecution20261113.OriginalBasePullbackReadsTheActualAmbientCartanDifference
open KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalConnectionHasItsActualCurvatureAction
open KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagonalTubeSuppliesTheActualAmbientCurvatureAndFlatDifference

universe u

-- The coefficient determines the entire covariant derivative on ambient
-- sections, so the Cartan formula transfers to the specified connection.
-- This argument needs no extension of the complement connection across the axis.
private theorem ambient_readings :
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
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ (q : ASDGeometry.Complement G) (hR : q.val ∈ R.neighborhood),
    (∀ (uA vA : TangentSpace (𝓡 4) q.val) (e : E.AmbientFiber q.val),
      let X := FiberBundle.extend (Model 4) uA
      let Y := FiberBundle.extend (Model 4) vA
      ASDCharacteristicNumbers.ambientCurvatureAction E Abar X Y
        (FiberBundle.extend SU2Model e) q.val =
        (mvfderiv (𝓡 4) (fun y => b y (Y y)) q.val (X q.val) -
          mvfderiv (𝓡 4) (fun y => b y (X y)) q.val (Y q.val) -
          b q.val (_root_.VectorField.mlieBracket (𝓡 4) X Y q.val)) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ v : TangentSpace (𝓡 4) q,
        let w := mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v
        Abar σ q.val w -
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          b q.val w • ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) := by
  intro K d G E coords J H U hU R b hb Abar hA B hB q hR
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
  obtain ⟨A, _, hA', _, _, _, _, hcurv⟩ :=
    ambient_diagonal_connection_has_its_actual_curvature_action.{u} G U hU b hb
  have heq : A = Abar := by
    apply CovariantDerivative.ext
    funext σ y
    apply ContinuousLinearMap.ext
    intro v
    exact (hA' σ y v).trans (hA σ y v).symm
  have hgen := trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  have hres (e : E.AmbientFiber q.val) :
      ASDReference.residueAction E R ⟨q.val,hR⟩ e = H q.val e :=
    hgen.2.2.1 ⟨q.val, hR⟩ e
  constructor
  · intro uA vA e X Y
    let σ := FiberBundle.extend SU2Model e
    have hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q.val :=
      FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) uA
    have hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q.val :=
      FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) vA
    have hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q.val :=
      FiberBundle.contMDiffAt_extend (𝓡 4) SU2Model e
    have hvalue : σ q.val = e := FiberBundle.extend_apply_self _ _
    have hr := hcurv σ X Y q.val hX hY hσ
    rw [heq, hvalue] at hr
    rw [hres e]
    exact hr
  · intro σ hσ v w
    rw [hB σ hσ q v, hA σ q.val w, hres]
    exact add_sub_cancel_left _ _

-- The complementary tangent is defined using the inverse derivative.
-- Both directions here use the charts induced on the actual open subtype.
private theorem inclusion_normal_vector
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := ASDGeometry.normalChartPoint G C z hz hn
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
      (ASDGeometry.normalChartVector G C z hz hn u) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) := by
  intro q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let uA : TangentSpace (𝓡 4) q.val :=
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hd : (mfderiv (𝓡 4) (𝓡 4) inc q : Model 4 →L[ℝ] Model 4) =
      ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G q
  have hi : (ASDGeometry.inclusionDerivativeInverse G q uA : Model 4) = uA :=
    original_complement_inclusion_inverse_is_identity G q uA
  change (mfderiv (𝓡 4) (𝓡 4) inc q : Model 4 →L[ℝ] Model 4)
    (ASDGeometry.inclusionDerivativeInverse G q uA) = uA
  rw [hd]
  exact hi

-- Keep the two real readings together at the same point. The base
-- coefficient is shifted by omega • α before the angular term is removed.
private theorem normal_scalar_readings :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let q := ASDGeometry.normalChartPoint G C z hz hn
    ∀ (omega : ℝ) (α a : Model 2 → Model 2 →L[ℝ] ℝ),
    let φ := fun y : Completion.Ambient d => ASDGeometry.baseCoordinates (C.chart.symm y)
    ContDiffAt ℝ ∞ a (ASDGeometry.baseCoordinates z) →
    (∀ᶠ y in 𝓝 q.val, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w)) →
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • α (ASDGeometry.baseCoordinates z)
    ∀ u v : Model 4,
    let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    let X := FiberBundle.extend (Model 4) uA
    let Y := FiberBundle.extend (Model 4) vA
    let w := ASDGeometry.normalChartVector G C z hz hn u
    (mvfderiv (𝓡 4) (fun y => b y (Y y)) q.val (X q.val) -
      mvfderiv (𝓡 4) (fun y => b y (X y)) q.val (Y q.val) -
      b q.val (_root_.VectorField.mlieBracket (𝓡 4) X Y q.val) =
        K₀ * (u 0 * v 1 - u 1 * v 0)) ∧
    b q.val (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q w) =
      b' (ASDGeometry.baseCoordinates u) +
        omega * α (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) := by
  intro K d G b C z hz hn q omega α a φ ha hloc K₀ b' u v uA vA X Y w
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨_, hvalue, hcartan⟩ :=
    base_pullback_reads_the_actual_ambient_cartan_difference G C z hz b a ha hloc u v
  have hpush :
      mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q w = uA :=
    inclusion_normal_vector G C z hz hn u
  have hshift (t : Model 2) :
      b' t + omega * α (ASDGeometry.baseCoordinates z) t = a (ASDGeometry.baseCoordinates z) t := by
    exact sub_add_cancel _ _
  refine ⟨hcartan, ?_⟩
  rw [hpush, hshift]
  exact hvalue

/-- On every off-axis point of the specified reduction neighborhood, the
same ambient diagonal connection and the same flat complement connection
supply both readings on the ordered adapted frame. -/
theorem diagonal_tube_supplies_the_actual_ambient_curvature_and_flat_difference :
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
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let q := ASDGeometry.normalChartPoint G C z hz hn
    ∀ (hR : q.val ∈ R.neighborhood) (omega : ℝ)
      (α a : Model 2 → Model 2 →L[ℝ] ℝ),
    let φ := fun y : Completion.Ambient d => ASDGeometry.baseCoordinates (C.chart.symm y)
    ContDiffAt ℝ ∞ a (ASDGeometry.baseCoordinates z) →
    (∀ᶠ y in 𝓝 q.val, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w)) →
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • α (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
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
          omega * α (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) := by
  intro K d G E coords J H U hU R b hb Abar hA B _hB0 hB C z hz hn q hR omega α a φ ha hloc FB K₀ b' E₄ w₀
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
  obtain ⟨hcurv, hdiff⟩ := ambient_readings.{u} G U hU b hb Abar hA B hB q hR
  have hscalar := normal_scalar_readings G b C z hz hn omega α a ha hloc
  refine ⟨rfl, ?_, ?_⟩
  · intro i j _hij uA vA e
    let X := FiberBundle.extend (Model 4) uA
    let Y := FiberBundle.extend (Model 4) vA
    have hcartan :
        mvfderiv (𝓡 4) (fun y => b y (Y y)) q.val (X q.val) -
          mvfderiv (𝓡 4) (fun y => b y (X y)) q.val (Y q.val) -
          b q.val (_root_.VectorField.mlieBracket (𝓡 4) X Y q.val) =
        K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0) :=
      (hscalar (E₄ i) (E₄ j)).1
    exact (hcurv uA vA e).trans (congrArg
      (fun t : ℝ => t • ASDReference.residueAction E R ⟨q.val,hR⟩ e) hcartan)
  · intro i σ hσ
    have hvalue :
        b q.val (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q (w₀ i)) =
        b' (ASDGeometry.baseCoordinates (E₄ i)) +
          omega * α (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i)) :=
      (hscalar (E₄ i) (E₄ i)).2
    exact (hdiff σ hσ (w₀ i)).trans (congrArg
      (fun t : ℝ => t • ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) hvalue)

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
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (Abar : ASDReference.AmbientConnection E),
    (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) →
    ∀ (B : ASDConfiguration.SmoothSU2Connection E),
    ASDClosedGraph.CurvatureRepresents E B.val.val 0 →
    (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
          TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
            (mfderiv (𝓡 4) (𝓡 4)
              (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) →
    ∀ (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    let q := ASDGeometry.normalChartPoint G C z hz hn
    ∀ (hR : q.val ∈ R.neighborhood) (omega : ℝ)
      (α a : Model 2 → Model 2 →L[ℝ] ℝ),
    let φ := fun y : Completion.Ambient d => ASDGeometry.baseCoordinates (C.chart.symm y)
    ContDiffAt ℝ ∞ a (ASDGeometry.baseCoordinates z) →
    (∀ᶠ y in 𝓝 q.val, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w)) →
    let FB : ASDClosedGraph.TwoForm E := 0
    let K₀ := normalCurvatureRead a (ASDGeometry.baseCoordinates z)
    let b' := a (ASDGeometry.baseCoordinates z) - omega • α (ASDGeometry.baseCoordinates z)
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w₀ := fun i : Fin 4 => ASDGeometry.normalChartVector G C z hz hn (E₄ i)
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
          omega * α (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates (E₄ i))) •
          ASDReference.residueAction E R ⟨q.val,hR⟩ (σ q.val)) := diagonal_tube_supplies_the_actual_ambient_curvature_and_flat_difference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDiagonalTubeSuppliesTheActualAmbientCurvatureAndFlatDifference
