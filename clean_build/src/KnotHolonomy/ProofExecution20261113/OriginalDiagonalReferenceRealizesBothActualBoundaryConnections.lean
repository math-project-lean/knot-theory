import KnotHolonomy.ProofExecution20261113.OriginalBothEndSectionsDifferentiateInTheActualOuterFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry

open OriginalBothEndSectionsDifferentiateInTheActualOuterFrame
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceRealizesBothActualBoundaryConnections

universe u

variable {K : Representative} {d : ImmersedDisk K}

/-- The boundary convention uses +i in the first coordinate. The scalar
multiplying the matrix is real, whereas both eigenvalues are complex. -/
private theorem generatorAction (r : ℝ) (z : SU2Model) :
    WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        (r • BoundaryModel.generator) i j * z j) =
      r • (Complex.I • ((2 : ℂ) • (z 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - z)) := by
  apply WithLp.ofLp_injective
  funext i
  change (∑ j : Fin 2, (r • BoundaryModel.generator) i j * z j) =
    r • (Complex.I * ((2 : ℂ) * (z 0 * EuclideanSpace.basisFun (Fin 2) ℂ 0 i) - z i))
  fin_cases i <;>
    simp [Fin.sum_univ_two, BoundaryModel.generator, Matrix.smul_apply,
      EuclideanSpace.basisFun_apply, Complex.real_smul] <;> ring

/-- Use the derivative of the actual knot-complement inclusion in the
spatial product vector, with zero positive-time component. -/
private theorem spatialRead (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let b := endBoundaryPoint G side p hp
    ∀ u : TangentSpace (𝓡 3) b,
      let w : TangentSpace Completion.ambientEndModel p :=
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (endKnot (K := K) side) → UnitS3) b u, 0)
      endSpatialVector G side p hp w = u := by
  intro b u w
  rw [same_original_end_spatial_tangent_is_the_actual_product_projection]
  change mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (endKnot (K := K) side) → UnitS3) b u = u
  exact congrArg (fun L => L u)
    (same_original_boundary_inclusion_derivative_is_identity (endKnot (K := K) side) b)

/-- The input formula quantifies over fields, without imposing smoothness
on the field. For a single tangent vector we can therefore use its constant
model representative. Only the section must be smooth at the end. -/
private theorem actualEndDerivative (G : Completion.Geometry d) :
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    ∀ (side : Bool) (σ : ASDConfiguration.Section E),
    ASDConfiguration.SmoothSection E σ →
    ∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p),
      let q := endPoint G side p hp
      let w := endVector G side p hp v
      let s := ASDReference.endSection E side σ
      ASDReference.endCoefficient E side q (A.val.val σ q w) =
        mvfderiv Completion.ambientEndModel s p v + a q w • J (s p) := by
  intro E Co J A a hA side σ hσ p ht hp v q w s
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
  obtain ⟨_, hcoeff, hsection⟩ := bothEndSections.{u} G
  obtain ⟨hval, _, hd⟩ := hsection side σ hσ p ht hp
  let X : ∀ y : ASDGeometry.Complement G, TangentSpace (𝓡 4) y :=
    fun _ => (w : Model 4)
  calc
    ASDReference.endCoefficient E side q (A.val.val σ q w) =
        Co (fun y => A.val.val σ y (X y)) q :=
      hcoeff side q (A.val.val σ q w)
    _ = mvfderiv (𝓡 4) (Co σ) q w + a q w • J (Co σ q) :=
      hA σ X q
    _ = mvfderiv Completion.ambientEndModel s p v + a q w • J (s p) := by
      unfold s
      rw [hd v, hval]

/-- The same diagonal connection has the prescribed original boundary
connections on both open ends. Its temporal component vanishes for every
time velocity. The spatial component is read at the original boundary
tangent vector, including its inclusion into the sphere. -/
theorem diagonalReferenceEnds :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (B : ASDReference.BoundaryConnections (K := K))
      (ξ : ∀ (side : Bool)
      (b : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side)),
        TangentSpace (𝓡 3) b →L[ℝ] ℝ),
    (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        a (endPoint G side p hp) (endVector G side p hp v) =
          ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v)) →
    (∀ side b u, (B side).val b u = ξ side b u • BoundaryModel.generator) →
    ASDReference.EndReferenceCondition E B A ∧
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
  intro K d G E Co J A a B ξ hA ha hB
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
  have hread (side : Bool) (σ : ASDConfiguration.Section E)
      (hσ : ASDConfiguration.SmoothSection E σ)
      (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p) :
      ASDReference.endCoefficient E side (endPoint G side p hp)
        (A.val.val σ (endPoint G side p hp) (endVector G side p hp v)) =
      mvfderiv Completion.ambientEndModel (ASDReference.endSection E side σ) p v +
        ξ side (endBoundaryPoint G side p hp) (endSpatialVector G side p hp v) •
          J (ASDReference.endSection E side σ p) := by
    rw [← ha side p ht hp v]
    exact actualEndDerivative.{u} G A a hA side σ hσ p ht hp v
  refine ⟨?_, rfl, ?_⟩
  · unfold ASDReference.EndReferenceCondition
    intro side σ hσ p ht hp v
    rw [hread side σ hσ p ht hp v, hB side]
    exact congrArg (fun z : SU2Model =>
      mvfderiv Completion.ambientEndModel (ASDReference.endSection E side σ) p v + z)
      (generatorAction (ξ side (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp v)) (ASDReference.endSection E side σ p)).symm
  · intro side σ hσ p ht hp q b s D
    have hD (v : TangentSpace Completion.ambientEndModel p) :
        D v = mvfderiv Completion.ambientEndModel s p v +
          ξ side b (endSpatialVector G side p hp v) • J (s p) :=
      hread side σ hσ p ht hp v
    refine ⟨hD, ?_, ?_⟩
    · intro t
      have hzero : endSpatialVector G side p hp (0, t) = 0 := by
        unfold endSpatialVector
        exact map_zero _
      constructor
      · exact (ha side p ht hp (0, t)).trans
          ((congrArg (ξ side b) hzero).trans (map_zero _))
      · rw [hD, hzero, map_zero, zero_smul, add_zero]
    · intro u w
      have hu : endSpatialVector G side p hp w = u :=
        spatialRead G side p hp u
      refine ⟨hu, ?_, ?_⟩
      · exact (ha side p ht hp w).trans (congrArg (ξ side b) hu)
      · rw [hD, hu]

end KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceRealizesBothActualBoundaryConnections
