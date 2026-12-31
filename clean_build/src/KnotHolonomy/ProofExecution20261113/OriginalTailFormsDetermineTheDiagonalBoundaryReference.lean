import KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceRealizesBothActualBoundaryConnections
import KnotHolonomy.ProofExecution20261113.CompletionGeometryAssembly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry

open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalTailFormsDetermineTheDiagonalBoundaryReference

universe u

variable {K : Representative} {d : ImmersedDisk K}

/-- Cancel the inverse in the definition of the actual end vector with
the differential that enters the complement pullback. -/
private theorem includeEndVector (G : Completion.Geometry d)
    (e : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts
    mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
        (endPoint G e p hp) (endVector G e p hp v) =
      mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let q := endPoint G e p hp
  let w := mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v
  calc
    _ = endVector G e p hp v :=
      congrArg (fun L : Model 4 →L[ℝ] Model 4 => L (endVector G e p hp v))
        (original_complement_inclusion_derivative_is_identity G q)
    _ = w := original_complement_inclusion_inverse_is_identity G q w

/-- Pull back only where the ambient and angular restrictions coexist. -/
private theorem restrictAmbientForm (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      b (openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    ∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (v : TangentSpace Completion.ambientEndModel p),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp v)) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro b bEnd htail e p hp ht v q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  calc
    _ = b (openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) :=
      congrArg (b q.val) (includeEndVector G e p hp v)
    _ = bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) :=
      htail e p hp ht v

/-- Both the scalar and matrix restrictions use the same subtraction
and the same value of omega. The angular restriction is only used for
times strictly greater than one. -/
private theorem subtractAngularForm (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ),
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (v : TangentSpace Completion.ambientEndModel p),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp v)) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ e y w, (bd e).val y w = (bEnd e y w - omega * ηe e y w) • BoundaryModel.generator) →
    let ξ := fun (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement
      (endKnot (K := K) e)) => bEnd e y - omega • ηe e y
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        a (endPoint G side p hp) (endVector G side p hp v) =
          ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) ∧
    (∀ e y w, (bd e).val y w = ξ e y w • BoundaryModel.generator) ∧
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        (bd e).val (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) =
          a (endPoint G e p hp) (endVector G e p hp v) • BoundaryModel.generator) := by
  intro b η omega a bd ηe bEnd hbase hη hbd ξ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have ha :
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        a (endPoint G side p hp) (endVector G side p hp v) =
          ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) := by
    intro e p ht hp v
    let q := endPoint G e p hp
    let y := endBoundaryPoint G e p hp
    let V := endVector G e p hp v
    let W := endSpatialVector G e p hp v
    change b q.val (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q V) -
        omega * η q V = bEnd e y W - omega * ηe e y W
    exact congrArg₂ (fun x z : ℝ => x - omega * z)
      (hbase e p hp ht v) (hη e p ht hp v)
  have hm : ∀ e y w, (bd e).val y w = ξ e y w • BoundaryModel.generator := by
    intro e y w
    exact hbd e y w
  refine ⟨ha, hm, ?_⟩
  intro e p ht hp v
  exact (hm e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)).trans
    (congrArg (fun z : ℝ => z • BoundaryModel.generator) (ha e p ht hp v).symm)

/-- The ambient and angular restrictions give the coefficient used in
the actual boundary connection. Evaluate the covariant derivative on
all end directions, including pure time and lifted spatial directions. -/
theorem tailFormsDetermineTheDiagonalBoundaryReference :
∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ),
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      b (openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ e y w, (bd e).val y w = (bEnd e y w - omega * ηe e y w) • BoundaryModel.generator) →
    let ξ := fun (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement
      (endKnot (K := K) e)) => bEnd e y - omega • ηe e y
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E),
    (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (v : TangentSpace Completion.ambientEndModel p),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp v)) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) ∧
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (t : ℝ),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp (0, t))) = 0) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        a (endPoint G side p hp) (endVector G side p hp v) =
          ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) ∧
    (∀ e y w, (bd e).val y w = ξ e y w • BoundaryModel.generator) ∧
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        (bd e).val (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) =
          a (endPoint G e p hp) (endVector G e p hp v) • BoundaryModel.generator) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (σ : ∀ p, E.Fiber p)
        (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p),
      let q := endPoint G side p hp
      let y := endBoundaryPoint G side p hp
      let D := Co (fun z => A.val.val σ z (X z)) q
      (∀ v : TangentSpace Completion.ambientEndModel p,
        X q = endVector G side p hp v →
          D = mvfderiv (𝓡 4) (Co σ) q (X q) +
            ξ side y (endSpatialVector G side p hp v) • J (Co σ q)) ∧
      (∀ t : ℝ, X q = endVector G side p hp (0, t) →
        D = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ∀ u : TangentSpace (𝓡 3) y,
        let w : TangentSpace Completion.ambientEndModel p :=
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
              (endKnot (K := K) side) → UnitS3) y u, 0)
        X q = endVector G side p hp w →
          D = mvfderiv (𝓡 4) (Co σ) q (X q) + ξ side y u • J (Co σ q)) ∧
    ASDReference.EndReferenceCondition E bd A ∧
    BoundaryModel.generator = !![Complex.I, 0; 0, -Complex.I] ∧
    ∀ (side : Bool) (σ : ASDConfiguration.Section E),
    ASDConfiguration.SmoothSection E σ →
    ∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    ∀ hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
      let q := endPoint G side p hp
      let b := endBoundaryPoint G side p hp
      let s := ASDReference.endSection E side σ
      let D := fun v : TangentSpace Completion.ambientEndModel p =>
        ASDReference.endCoefficient E side q (A.val.val σ q (endVector G side p hp v))
      (∀ v : TangentSpace Completion.ambientEndModel p,
        D v = mvfderiv Completion.ambientEndModel s p v +
          ξ side b (endSpatialVector G side p hp v) • J (s p)) ∧
      (∀ t : ℝ,
        a q (endVector G side p hp (0, t)) = 0 ∧
        D (0, t) = mvfderiv Completion.ambientEndModel s p (0, t)) ∧
      ∀ u : TangentSpace (𝓡 3) b,
        let w : TangentSpace Completion.ambientEndModel p :=
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
              (endKnot (K := K) side) → UnitS3) b u, 0)
        endSpatialVector G side p hp w = u ∧
        a q (endVector G side p hp w) = ξ side b u ∧
        D w = mvfderiv Completion.ambientEndModel s p w + ξ side b u • J (s p) := by
  intro K d G b η omega a bd ηe bEnd htail hη hbd ξ E Co J A hA
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hbase := restrictAmbientForm G b bEnd htail
  obtain ⟨ha, hm, hmatrix⟩ :=
    subtractAngularForm G b η omega bd ηe bEnd hbase hη hbd
  have htime :
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (t : ℝ),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp (0, t))) = 0) := by
    intro e p hp ht t q
    have hz : endSpatialVector G e p hp (0, t) = 0 :=
      same_original_end_spatial_tangent_is_the_actual_product_projection G e p hp (0, t)
    calc
      _ = bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp (0, t)) :=
        hbase e p hp ht (0, t)
      _ = bEnd e (endBoundaryPoint G e p hp) 0 :=
        congrArg (bEnd e (endBoundaryPoint G e p hp)) hz
      _ = 0 := map_zero _
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  -- Evaluate hA before pulling the section back. This works for arbitrary
  -- sections and fields whose value at q is the indicated end vector.
  have hfield :
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
          (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
        1 < p.2.val → ∀ (σ : ∀ p, E.Fiber p)
          (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p),
        let q := endPoint G side p hp
        let y := endBoundaryPoint G side p hp
        let D := Co (fun z => A.val.val σ z (X z)) q
        (∀ v : TangentSpace Completion.ambientEndModel p,
          X q = endVector G side p hp v →
            D = mvfderiv (𝓡 4) (Co σ) q (X q) +
              ξ side y (endSpatialVector G side p hp v) • J (Co σ q)) ∧
        (∀ t : ℝ, X q = endVector G side p hp (0, t) →
          D = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
        ∀ u : TangentSpace (𝓡 3) y,
          let w : TangentSpace Completion.ambientEndModel p :=
            (mfderiv (𝓡 3) (𝓡 3)
              (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
                (endKnot (K := K) side) → UnitS3) y u, 0)
          X q = endVector G side p hp w →
            D = mvfderiv (𝓡 4) (Co σ) q (X q) + ξ side y u • J (Co σ q)) := by
    intro side p hp ht σ X q y D
    have hread : ∀ v : TangentSpace Completion.ambientEndModel p,
        X q = endVector G side p hp v →
          D = mvfderiv (𝓡 4) (Co σ) q (X q) +
            ξ side y (endSpatialVector G side p hp v) • J (Co σ q) := by
      intro v hv
      have hcoeff : a q (X q) = ξ side y (endSpatialVector G side p hp v) :=
        (congrArg (a q) hv).trans (ha side p ht hp v)
      exact (hA σ X q).trans
        (congrArg (fun r : ℝ => mvfderiv (𝓡 4) (Co σ) q (X q) + r • J (Co σ q)) hcoeff)
    refine ⟨hread, ?_, ?_⟩
    · intro t hv
      have hz : endSpatialVector G side p hp (0, t) = 0 :=
        same_original_end_spatial_tangent_is_the_actual_product_projection G side p hp (0, t)
      have hzero : ξ side y (endSpatialVector G side p hp (0, t)) = 0 :=
        (congrArg (ξ side y) hz).trans (map_zero _)
      calc
        D = mvfderiv (𝓡 4) (Co σ) q (X q) +
            ξ side y (endSpatialVector G side p hp (0, t)) • J (Co σ q) :=
          hread (0, t) hv
        _ = mvfderiv (𝓡 4) (Co σ) q (X q) + (0 : ℝ) • J (Co σ q) :=
          congrArg (fun r : ℝ => mvfderiv (𝓡 4) (Co σ) q (X q) + r • J (Co σ q)) hzero
        _ = mvfderiv (𝓡 4) (Co σ) q (X q) := by rw [zero_smul, add_zero]
    · intro u w hw
      -- Transport the lifted vector through the actual knot complement inclusion.
      have hwproj : endSpatialVector G side p hp w = u := by
        rw [same_original_end_spatial_tangent_is_the_actual_product_projection]
        change mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (endKnot (K := K) side) → UnitS3) y u = u
        exact congrArg (fun L => L u)
          (same_original_boundary_inclusion_derivative_is_identity (endKnot (K := K) side) y)
      exact (hread w hw).trans
        (congrArg (fun z : TangentSpace (𝓡 3) y =>
          mvfderiv (𝓡 4) (Co σ) q (X q) + ξ side y z • J (Co σ q)) hwproj)
  exact ⟨hbase, htime, ha, hm, hmatrix, hfield,
    OriginalDiagonalReferenceRealizesBothActualBoundaryConnections.diagonalReferenceEnds.{u}
      G A a bd ξ hA ha hm⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ),
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ v : TangentSpace Completion.ambientEndModel p,
      b (openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    (∀ e y w, (bd e).val y w = (bEnd e y w - omega * ηe e y w) • BoundaryModel.generator) →
    let ξ := fun (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement
      (endKnot (K := K) e)) => bEnd e y - omega • ηe e y
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E),
    (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (v : TangentSpace Completion.ambientEndModel p),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp v)) =
          bEnd e (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) ∧
    (∀ e (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (t : ℝ),
      let q := endPoint G e p hp
      b q.val (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
        (endVector G e p hp (0, t))) = 0) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        a (endPoint G side p hp) (endVector G side p hp v) =
          ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) ∧
    (∀ e y w, (bd e).val y w = ξ e y w • BoundaryModel.generator) ∧
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        (bd e).val (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) =
          a (endPoint G e p hp) (endVector G e p hp v) • BoundaryModel.generator) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → ∀ (σ : ∀ p, E.Fiber p)
        (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p),
      let q := endPoint G side p hp
      let y := endBoundaryPoint G side p hp
      let D := Co (fun z => A.val.val σ z (X z)) q
      (∀ v : TangentSpace Completion.ambientEndModel p,
        X q = endVector G side p hp v →
          D = mvfderiv (𝓡 4) (Co σ) q (X q) +
            ξ side y (endSpatialVector G side p hp v) • J (Co σ q)) ∧
      (∀ t : ℝ, X q = endVector G side p hp (0, t) →
        D = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ∀ u : TangentSpace (𝓡 3) y,
        let w : TangentSpace Completion.ambientEndModel p :=
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
              (endKnot (K := K) side) → UnitS3) y u, 0)
        X q = endVector G side p hp w →
          D = mvfderiv (𝓡 4) (Co σ) q (X q) + ξ side y u • J (Co σ q)) ∧
    ASDReference.EndReferenceCondition E bd A ∧
    BoundaryModel.generator = !![Complex.I, 0; 0, -Complex.I] ∧
    ∀ (side : Bool) (σ : ASDConfiguration.Section E),
    ASDConfiguration.SmoothSection E σ →
    ∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    ∀ hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
      let q := endPoint G side p hp
      let b := endBoundaryPoint G side p hp
      let s := ASDReference.endSection E side σ
      let D := fun v : TangentSpace Completion.ambientEndModel p =>
        ASDReference.endCoefficient E side q (A.val.val σ q (endVector G side p hp v))
      (∀ v : TangentSpace Completion.ambientEndModel p,
        D v = mvfderiv Completion.ambientEndModel s p v +
          ξ side b (endSpatialVector G side p hp v) • J (s p)) ∧
      (∀ t : ℝ,
        a q (endVector G side p hp (0, t)) = 0 ∧
        D (0, t) = mvfderiv Completion.ambientEndModel s p (0, t)) ∧
      ∀ u : TangentSpace (𝓡 3) b,
        let w : TangentSpace Completion.ambientEndModel p :=
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
              (endKnot (K := K) side) → UnitS3) b u, 0)
        endSpatialVector G side p hp w = u ∧
        a q (endVector G side p hp w) = ξ side b u ∧
        D w = mvfderiv Completion.ambientEndModel s p w + ξ side b u • J (s p) := tailFormsDetermineTheDiagonalBoundaryReference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTailFormsDetermineTheDiagonalBoundaryReference
