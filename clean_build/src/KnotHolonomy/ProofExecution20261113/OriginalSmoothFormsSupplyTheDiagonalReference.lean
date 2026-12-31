import KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualKappaDensityAndIntegral

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothFormsSupplyTheDiagonalReference

universe u

-- The bundle map for the open inclusion has derivative d(Subtype.val)
-- in its fiber component. This computes the pullback at every vector,
-- without extending a field across the deleted surface.
private theorem pullbackMinusAngularSmooth :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => η t.proj t.2) →
    ∀ (omega : ℝ),
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => a t.proj t.2) := by
  intro K d G b hb η hη omega a
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) :=
    contMDiff_subtype_val (U := G.complementOpen)
  have htan := hi.contMDiff_tangentMap (m := ∞) (by simp)
  have hpb := hb.comp htan
  have hscaled := (contMDiff_const (c := omega)).mul hη
  exact hpb.sub hscaled

-- Only the germ of X at q is used by the ambient derivative.
private theorem ambientOnFields :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) := by
  intro K d G b hb X q hX
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  exact hb.contMDiffAt.comp q hX

-- Evaluate after taking the difference on the whole tangent bundle.
private theorem complementOnFields :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => a t.proj t.2) →
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) := by
  intro K d G a ha X q hX
  exact ha.contMDiffAt.comp q hX

-- The chosen reduction is specified by existence. Its neighborhood
-- must be identified before transferring the vanishing condition.
private theorem reductionOnTube :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : ASDGeometry.Complement G, q.val ∉ T → η q = 0) →
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    (∀ q : ASDGeometry.Complement G, q.val ∉ red.neighborhood → η q = 0) := by
  intro K d G T hT hsurf η hvanish E U red
  have hs := TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hsurf
  have heq : red.neighborhood = U := hs.1.1
  refine ⟨heq, hs.2, ?_⟩
  intro q hq
  apply hvanish q
  rw [heq] at hq
  exact hq

/-- A smooth real one-form on the ambient space and a smooth angular
form vanishing off the tube determine the diagonal reference for every
real weight. The same connection realizes the curvature, density,
integrability equivalence and integral formulas. -/
theorem smoothFormsSupplyTheDiagonalReference :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
  obtain ⟨hred, hend, hzero⟩ :=
    reductionOnTube.{u} G T hT hsurf η hvanish
  refine ⟨hred, hend, hzero, ?_⟩
  intro b hb omega a
  have ha := pullbackMinusAngularSmooth G b hb η hη omega
  have hbX := ambientOnFields G b hb
  have haX := complementOnFields G a ha
  refine ⟨ha, hbX, haX, ?_⟩
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  obtain ⟨Abar, B, A, hUeq, hredEnd, hs, hbar, hsu, hpar, hbarRes, hbarC,
      hB, hfield, hflat, hres, hA, hcoord, hnormal, hsq, haction, hentry,
      hframe, hmat, hJ, htr, hpair, htrace, hdensity, hint, hkappa⟩ :=
    OriginalDiagonalReferenceHasItsActualKappaDensityAndIntegral.diagonal_reference_has_its_actual_kappa_density_and_integral.{u}
      G U hsurf b hbX omega η hzero haX
  refine ⟨Abar, B, A, hUeq, hredEnd, hs, hbar, hsu, hpar, hbarRes, hbarC,
    hB, hfield, hflat, hres, hA, hcoord, hnormal, hsq, haction, hentry,
    hframe, hmat, hJ, htr, hpair, htrace, hdensity, hint, hkappa, ?_⟩
  -- Zero pairing suffices even for an infinite volume measure.
  intro hS g μ
  have hz : ASDConfiguration.kappaDensity E g A = fun _ => 0 := by
    funext q
    let D := 4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q
    have h := congrArg (fun z : ℝ => -z / D) (hS q)
    exact (hdensity g q).trans (h.trans (by rw [neg_zero, zero_div]))
  constructor
  · change MeasureTheory.Integrable (ASDConfiguration.kappaDensity E g A) μ
    rw [hz]
    exact MeasureTheory.integrable_zero _ ℝ μ
  · change (∫ q, ASDConfiguration.kappaDensity E g A q ∂μ) = 0
    rw [hz]
    exact MeasureTheory.integral_zero _ ℝ

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
          ASDConfiguration.KappaIntegrable E g μ A ∧ ASDConfiguration.kappa E g μ A = 0) := smoothFormsSupplyTheDiagonalReference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothFormsSupplyTheDiagonalReference
