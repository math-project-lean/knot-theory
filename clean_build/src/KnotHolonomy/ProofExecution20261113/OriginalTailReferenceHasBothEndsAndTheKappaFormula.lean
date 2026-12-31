import KnotHolonomy.ProofExecution20261113.OriginalTailFormsDetermineTheDiagonalBoundaryReference
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFormsSupplyTheDiagonalReference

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

open OriginalTailFormsDetermineTheDiagonalBoundaryReference
open OriginalSmoothFormsSupplyTheDiagonalReference

namespace KnotHolonomy.ProofExecution20261113.OriginalTailReferenceHasBothEndsAndTheKappaFormula

universe u

/-- Apply the end calculation to the very connection selected by the
smooth form construction. In particular the coefficient in the curvature
pairing is formed from the same pullback and residue as on the two ends. -/
theorem tailReferenceHasBothEndsAndTheKappaFormula :
∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => η t.proj t.2) →
    (∀ q : ASDGeometry.Complement G, q.val ∉ T → η q = 0) →
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    (∀ q : ASDGeometry.Complement G, q.val ∉ red.neighborhood → η q = 0) ∧
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    ∀ (omega : ℝ),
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
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => a t.proj t.2) ∧
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) ∧
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) ∧
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let Jmat : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    let S := fun q : ASDGeometry.Complement G =>
      ∑ k : Fin 6, f q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        f q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      red.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E red ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E red Abar ∧
      (∀ σ (q : red.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E red q (σ q.val)) ∧
      (∀ σ q v, C q (Abar σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
        b q v • J (C q (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q =
          mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) ∧
      ASDReference.NormalReferenceEquation E red omega η Abar A ∧
      ((∀ e (p : UnitS3 × Completion.PositiveTime)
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
          D w = mvfderiv Completion.ambientEndModel s p w + ξ side b u • J (s p)) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q), (show E.Fiber q from H q.val (H q.val v)) = -v) ∧
      (∀ (σ : ∀ p, E.Fiber p)
          (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        ASDConfiguration.curvatureAction E A X Y σ q = da X Y q • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • Jmat q) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        Jmat q *ᵥ (fun k => ASDConfiguration.fiberCoordinates E q v k) =
          (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4) (v : E.Fiber q),
        ASDConfiguration.curvatureMatrixEntry E A q i j *ᵥ
          (fun k => ASDConfiguration.fiberCoordinates E q v k) =
            f q i j • (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ q, Jmat q * Jmat q = -1) ∧
      (∀ q, Matrix.trace (Jmat q * Jmat q) = -2) ∧
      (∀ (q : ASDGeometry.Complement G) (i j l m : Fin 4),
        (Matrix.trace (ASDConfiguration.curvatureMatrixEntry E A q i j *
          ASDConfiguration.curvatureMatrixEntry E A q l m)).re =
            -2 * (f q i j * f q l m)) ∧
      (∀ q, ASDConfiguration.curvatureTraceCoefficient E A q = -2 * S q) ∧
      (∀ g q, ASDConfiguration.kappaDensity E g A q =
        -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)) ∧
      (∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
        ASDConfiguration.KappaIntegrable E g μ A ↔
          MeasureTheory.Integrable
            (fun q => -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)) μ) ∧
      (∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
        ASDConfiguration.kappa E g μ A =
          ∫ q, -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q) ∂μ) ∧
      ((∀ q, S q = 0) →
        ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
          ASDConfiguration.KappaIntegrable E g μ A ∧ ASDConfiguration.kappa E g μ A = 0) := by
  intro K d G T hT hsurf η hη hvanish E U red
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hU, hred, hzero, build⟩ :=
    smoothFormsSupplyTheDiagonalReference.{u} G T hT hsurf η hη hvanish
  refine ⟨hU, hred, hzero, ?_⟩
  intro b hb omega bd ηe bEnd htail hangular hbd ξ a
  obtain ⟨ha, hbX, haX, connections⟩ := build b hb omega
  refine ⟨ha, hbX, haX, ?_⟩
  obtain ⟨Abar, B, A, hUeq, hredEnd, hs, hbar, hsu, hpar, hbarRes, hbarC,
      hB, hfield, hflat, hrestrict, hA, hcoord, hnormal, hcurvature⟩ := connections
  have ends :=
    tailFormsDetermineTheDiagonalBoundaryReference.{u}
      d b η omega bd ηe bEnd htail hangular hbd A hcoord
  exact ⟨Abar, B, A, hUeq, hredEnd, hs, hbar, hsu, hpar, hbarRes, hbarC,
    hB, hfield, hflat, hrestrict, hA, hcoord, hnormal, ends, hcurvature⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => η t.proj t.2) →
    (∀ q : ASDGeometry.Complement G, q.val ∉ T → η q = 0) →
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    (∀ q : ASDGeometry.Complement G, q.val ∉ red.neighborhood → η q = 0) ∧
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    ∀ (omega : ℝ),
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
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => a t.proj t.2) ∧
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) ∧
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) ∧
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let Jmat : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    let S := fun q : ASDGeometry.Complement G =>
      ∑ k : Fin 6, f q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        f q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      red.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E red ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E red Abar ∧
      (∀ σ (q : red.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E red q (σ q.val)) ∧
      (∀ σ q v, C q (Abar σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
        b q v • J (C q (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q =
          mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) ∧
      ASDReference.NormalReferenceEquation E red omega η Abar A ∧
      ((∀ e (p : UnitS3 × Completion.PositiveTime)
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
          D w = mvfderiv Completion.ambientEndModel s p w + ξ side b u • J (s p)) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q), (show E.Fiber q from H q.val (H q.val v)) = -v) ∧
      (∀ (σ : ∀ p, E.Fiber p)
          (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        ASDConfiguration.curvatureAction E A X Y σ q = da X Y q • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • Jmat q) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        Jmat q *ᵥ (fun k => ASDConfiguration.fiberCoordinates E q v k) =
          (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4) (v : E.Fiber q),
        ASDConfiguration.curvatureMatrixEntry E A q i j *ᵥ
          (fun k => ASDConfiguration.fiberCoordinates E q v k) =
            f q i j • (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ q, Jmat q * Jmat q = -1) ∧
      (∀ q, Matrix.trace (Jmat q * Jmat q) = -2) ∧
      (∀ (q : ASDGeometry.Complement G) (i j l m : Fin 4),
        (Matrix.trace (ASDConfiguration.curvatureMatrixEntry E A q i j *
          ASDConfiguration.curvatureMatrixEntry E A q l m)).re =
            -2 * (f q i j * f q l m)) ∧
      (∀ q, ASDConfiguration.curvatureTraceCoefficient E A q = -2 * S q) ∧
      (∀ g q, ASDConfiguration.kappaDensity E g A q =
        -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)) ∧
      (∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
        ASDConfiguration.KappaIntegrable E g μ A ↔
          MeasureTheory.Integrable
            (fun q => -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)) μ) ∧
      (∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
        ASDConfiguration.kappa E g μ A =
          ∫ q, -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q) ∂μ) ∧
      ((∀ q, S q = 0) →
        ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
          ASDConfiguration.KappaIntegrable E g μ A ∧ ASDConfiguration.kappa E g μ A = 0) := tailReferenceHasBothEndsAndTheKappaFormula.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTailReferenceHasBothEndsAndTheKappaFormula
