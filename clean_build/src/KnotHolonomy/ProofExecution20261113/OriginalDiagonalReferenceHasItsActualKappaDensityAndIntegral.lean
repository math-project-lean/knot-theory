import KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualNormalEquationAndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import Mathlib.LinearAlgebra.Matrix.Trace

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
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualKappaDensityAndIntegral

universe u

private theorem model_expansion (v : SU2Model) :
    v = v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [EuclideanSpace.basisFun_apply]
  · rw [Subsingleton.elim j 0]
    change v 1 = (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℂ 1) 1
    simp [EuclideanSpace.basisFun_apply]

private theorem frame_square {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : V ≃L[ℂ] SU2Model) (W : V → V)
    (hadd : ∀ v w, W (v + w) = W v + W w)
    (hmul : ∀ (z : ℂ) v, W (z • v) = z • W v)
    (hsq : ∀ v, W (W v) = -v) :
    let basis := fun i : Fin 2 => P.symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
    let T : Matrix (Fin 2) (Fin 2) ℂ := fun i j => P (W (basis j)) i
    (∀ v, T *ᵥ (fun i => P v i) = (fun i => P (W v) i)) ∧ T * T = -1 := by
  intro basis T
  have expand (v : V) : v = P v 0 • basis 0 + P v 1 • basis 1 := by
    have h := congrArg P.symm (model_expansion (P v))
    rw [P.symm_apply_apply, map_add, map_smul, map_smul] at h
    exact h
  have act (v : V) (i : Fin 2) :
      P (W v) i = T i 0 * P v 0 + T i 1 * P v 1 := by
    have h := congrArg (fun w => P (W w) i) (expand v)
    dsimp only at h
    rw [hadd, hmul, hmul, map_add, map_smul, map_smul] at h
    rw [h, mul_comm (T i 0), mul_comm (T i 1)]
    rfl
  constructor
  · intro v
    funext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    exact (act v i).symm
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  change T i 0 * P (W (basis j)) 0 + T i 1 * P (W (basis j)) 1 = _
  rw [← act, hsq, map_neg]
  dsimp only [basis]
  rw [P.apply_symm_apply]
  simp [EuclideanSpace.basisFun_apply, Matrix.one_apply]

private theorem trace_square (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T * T = -1) :
    Matrix.trace (T * T) = -2 := by
  rw [h, Matrix.trace_neg, Matrix.trace_one]
  simp

private theorem trace_pair (T : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : Matrix.trace (T * T) = -2) (x y : ℝ) :
    (Matrix.trace ((x • T) * (y • T))).re = -2 * (x * y) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ht]
  simp
  ring

private theorem six_traces (T : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : Matrix.trace (T * T) = -2) (x y : Fin 6 → ℝ) :
    (∑ k : Fin 6, Matrix.trace ((x k • T) * (y k • T))).re =
      -2 * ∑ k : Fin 6, x k * y k := by
  rw [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => trace_pair T ht (x k) (y k))

private theorem density_factor (s t : ℝ) :
    (-2 * s) / (8 * Real.pi ^ 2 * t) = -s / (4 * Real.pi ^ 2 * t) := by
  rw [show -2 * s = 2 * -s by ring,
    show 8 * Real.pi ^ 2 * t = 2 * (4 * Real.pi ^ 2 * t) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem diagonal_reference_has_its_actual_kappa_density_and_integral :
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
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (omega : ℝ) (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : ASDGeometry.Complement G, q.val ∉ R.neighborhood → η q = 0) →
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let T : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    let S := fun q : ASDGeometry.Complement G =>
      ∑ k : Fin 6, f q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        f q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E R Abar ∧
      (∀ σ (q : R.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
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
      ASDReference.NormalReferenceEquation E R omega η Abar A ∧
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
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        T q *ᵥ (fun k => ASDConfiguration.fiberCoordinates E q v k) =
          (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4) (v : E.Fiber q),
        ASDConfiguration.curvatureMatrixEntry E A q i j *ᵥ
          (fun k => ASDConfiguration.fiberCoordinates E q v k) =
            f q i j • (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ q, T q * T q = -1) ∧
      (∀ q, Matrix.trace (T q * T q) = -2) ∧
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
          ∫ q, -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q) ∂μ) := by
  intro K d G E Co C J H U hU R b hb omega η hη a ha da Xf f T S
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
  let : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  obtain ⟨Abar, B, A, hUeq, hred, hs, hbar, hsu, hpar, hbarRes, hbarC,
      hB, hfield, hflat, hres, hA, hcoord, hnormal, hsq, haction, hentry⟩ :=
    OriginalDiagonalReferenceHasItsActualNormalEquationAndCurvature.diagonal_reference_has_its_actual_normal_equation_and_curvature.{u}
      G U hU b hb omega η hη ha
  have hgen :=
    OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u}
      G U hU
  have hframe (q : ASDGeometry.Complement G) :
      (∀ v : E.Fiber q, T q *ᵥ (fun k => ASDConfiguration.fiberCoordinates E q v k) =
        (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      T q * T q = -1 := by
    let W : E.Fiber q → E.Fiber q := fun v => H q.val v
    have hadd (v w : E.Fiber q) : W (v + w) = W v + W w :=
      hgen.2.2.2.2.1 q.val v w
    have hmul (z : ℂ) (v : E.Fiber q) : W (z • v) = z • W v :=
      hgen.2.2.2.2.2.1 q.val z v
    have hWW (v : E.Fiber q) : W (W v) = -v := hsq q v
    exact frame_square (ASDConfiguration.fiberCoordinates E q) W hadd hmul hWW
  have hmat (q : ASDGeometry.Complement G) (i j : Fin 4) (v : E.Fiber q) :
      ASDConfiguration.curvatureMatrixEntry E A q i j *ᵥ
        (fun k => ASDConfiguration.fiberCoordinates E q v k) =
          f q i j • (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k) := by
    have he : ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q :=
      hentry q i j
    rw [he, Matrix.smul_mulVec, (hframe q).1 v]
  have hT (q : ASDGeometry.Complement G) : T q * T q = -1 := (hframe q).2
  have ht (q : ASDGeometry.Complement G) : Matrix.trace (T q * T q) = -2 :=
    trace_square (T q) (hT q)
  have hpair (q : ASDGeometry.Complement G) (i j l m : Fin 4) :
      (Matrix.trace (ASDConfiguration.curvatureMatrixEntry E A q i j *
        ASDConfiguration.curvatureMatrixEntry E A q l m)).re =
          -2 * (f q i j * f q l m) := by
    have hij : ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q :=
      hentry q i j
    have hlm : ASDConfiguration.curvatureMatrixEntry E A q l m = f q l m • T q :=
      hentry q l m
    rw [hij, hlm]
    exact trace_pair (T q) (ht q) (f q i j) (f q l m)
  have htrace (q : ASDGeometry.Complement G) :
      ASDConfiguration.curvatureTraceCoefficient E A q = -2 * S q := by
    let F := fun k : Fin 6 => ASDConfiguration.curvatureMatrixEntry E A q
      (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
    let x := fun k : Fin 6 => f q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
    have hF : F = (fun k => x k • T q) := by
      funext k
      exact hentry q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
    change (∑ k : Fin 6, Matrix.trace (F k * F (ASDGeometry.complementaryPair k))).re =
      -2 * S q
    rw [hF]
    exact six_traces (T q) (ht q) x (fun k => x (ASDGeometry.complementaryPair k))
  let density := fun (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) =>
    -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)
  have hdensity (g : ASDGeometry.Metric G) : ASDConfiguration.kappaDensity E g A =
      density g := by
    funext q
    change ASDConfiguration.curvatureTraceCoefficient E A q /
      (8 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q) = density g q
    rw [htrace]
    exact density_factor (S q) (ASDGeometry.volumeCoefficient G g q)
  have hint (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) :
      ASDConfiguration.KappaIntegrable E g μ A ↔ MeasureTheory.Integrable (density g) μ := by
    change MeasureTheory.Integrable (ASDConfiguration.kappaDensity E g A) μ ↔ _
    rw [hdensity]
  have hkappa (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) :
      ASDConfiguration.kappa E g μ A = ∫ q, density g q ∂μ := by
    change (∫ q, ASDConfiguration.kappaDensity E g A q ∂μ) = _
    rw [hdensity]
  exact ⟨Abar, B, A, hUeq, hred, hs, hbar, hsu, hpar, hbarRes, hbarC,
    hB, hfield, hflat, hres, hA, hcoord, hnormal, hsq, haction, hentry,
    fun q => (hframe q).1, hmat, hT, ht, hpair, htrace, fun g q => congrFun (hdensity g) q, hint, hkappa⟩

private theorem checkedExpected :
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
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (omega : ℝ) (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : ASDGeometry.Complement G, q.val ∉ R.neighborhood → η q = 0) →
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let T : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    let S := fun q : ASDGeometry.Complement G =>
      ∑ k : Fin 6, f q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        f q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E R Abar ∧
      (∀ σ (q : R.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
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
      ASDReference.NormalReferenceEquation E R omega η Abar A ∧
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
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        T q *ᵥ (fun k => ASDConfiguration.fiberCoordinates E q v k) =
          (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4) (v : E.Fiber q),
        ASDConfiguration.curvatureMatrixEntry E A q i j *ᵥ
          (fun k => ASDConfiguration.fiberCoordinates E q v k) =
            f q i j • (fun k => ASDConfiguration.fiberCoordinates E q (H q.val v) k)) ∧
      (∀ q, T q * T q = -1) ∧
      (∀ q, Matrix.trace (T q * T q) = -2) ∧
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
          ∫ q, -(S q) / (4 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q) ∂μ) := diagonal_reference_has_its_actual_kappa_density_and_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualKappaDensityAndIntegral
