import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.ProofExecution20261113.FiniteIndexMatrixIBP
import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Working draft: actual full End native-coordinate operator. This file is not
registered or kernel-checked. In particular the identification of the operator
with the original covariant step and the compact-test Green identity remain to
be proved. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "END_CHART:BEGIN:NOT_PASS"; e.flush

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

/-- Literal coefficient-domain used by the original weak definition. -/
theorem chartDomain_isOpen :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ q : ASDGeometry.Complement G,
      IsOpen (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro q
  unfold CovariantWeakSobolev.chartDomain
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) q)
    (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).open_baseSet

/-- The original chart coefficient of an actual smooth End tensor is smooth. -/
theorem tensorCoefficient_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (q : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r),
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.tensorCoefficient
        ASDWeightedGauge.EndModel b T q β l)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T hT q β l
  letI : FiniteDimensional ℝ ASDWeightedGauge.EndModel := b.finiteDimensional_of_finite
  have h := (b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hT q β)
  change ContDiffOn ℝ ∞ (fun z => b.repr ((trivializationAt ASDWeightedGauge.EndModel
    (ASDWeightedGauge.EndFiber E) q ⟨(extChartAt (𝓡 4) q).symm z,
    T ((extChartAt (𝓡 4) q).symm z) (fun j => chartFrame q z (β j))⟩).2) l) _
  simpa only [CovariantWeakSobolev.chartDomain, Function.comp_def,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using h

/-- The Christoffel coefficients here use the same fixed chart and metric as
the literal weak derivative, rather than an independently chosen frame. -/
theorem christoffel_contDiffOn_chartDomain :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
      (j i k : Fin 4),
      ContDiffOn ℝ ∞ (fun z => CovariantSobolev.christoffel g q z j i k)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g q j i k
  exact (ChartLeviCivita.christoffel_smooth g q j i k).mono (fun _ hz => hz.1)

/-- A local frame of the actual full End bundle is smooth on its base set. -/
theorem endFrame_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
        (fun x => (⟨x, (trivializationAt ASDWeightedGauge.EndModel
          (ASDWeightedGauge.EndFiber E) q).localFrame b l x⟩ :
          TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).baseSet := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r q b l
  exact (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).contMDiffOn_localFrame_baseSet ∞ b l

/-- The original weak definition's frame is the actual smooth local frame
on the base set, regardless of their values outside that set. -/
theorem frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (l : Fin r)
      (x : ASDGeometry.Complement G),
      x ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).baseSet →
      CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b q l x =
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).localFrame b l x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r q b l x hx
  simp only [CovariantWeakSobolev.frameSection,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]

theorem frameSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
        (fun x => (⟨x, CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b q l x⟩ :
          TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).baseSet := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r q b l
  apply (endFrame_contMDiffOn E H q b l).congr
  intro x hx
  rw [frameSection_eq_localFrame E H q b l x hx]

/-- Smoothness of the actual full End connection in an actual local frame.
The connection is the value of the original `NativeEndConnection`. -/
theorem nativeConnection_localFrameCoefficient_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      U ⊆ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).baseSet →
      ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U →
      ∀ (i j : Fin r), ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞
        (fun x => (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q).localFrameCoeff
          (𝓡 4) b i x (D.val (CovariantWeakSobolev.frameSection
            ASDWeightedGauge.EndModel b q j) x (X x))) U := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r q b U hU hsub X hX i j
  have hframe := (frameSection_contMDiffOn E H q b j).mono hsub
  have hD := EndHigherCovariantJets.nativeEndConnection_contMDiffOn E H A D U hU
  have hcov := hD.contMDiff (σ := CovariantWeakSobolev.frameSection
    ASDWeightedGauge.EndModel b q j) (by simpa using hframe)
  have happ := hcov.clm_bundle_apply hX
  exact contMDiffOn_localFrameCoeff b hU hsub happ i

/-- Coordinate Leibniz formula for the actual connection on the full End
bundle. All frame coefficients are taken in the original trivialization. -/
theorem nativeConnection_localFrame_formula :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel),
      x ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet →
      ∀ (σ : (x : ASDGeometry.Complement G) → ASDWeightedGauge.EndFiber E x),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
        (fun x => (⟨x, σ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x →
      ∀ (v : TangentSpace (𝓡 4) x) (i : Fin r),
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrameCoeff
          (𝓡 4) b i x (D.val σ x v) =
        mvfderiv (𝓡 4) (fun y => (trivializationAt ASDWeightedGauge.EndModel
          (ASDWeightedGauge.EndFiber E) a).localFrameCoeff (𝓡 4) b i y (σ y)) x v +
        ∑ j : Fin r,
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrameCoeff
            (𝓡 4) b i x (D.val ((trivializationAt ASDWeightedGauge.EndModel
              (ASDWeightedGauge.EndFiber E) a).localFrame b j) x v) *
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrameCoeff
            (𝓡 4) b j x (σ x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r a x b hx σ hσ v i
  classical
  let e := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  let f : Fin r → ASDGeometry.Complement G → ℝ := fun j y => e.localFrameCoeff (𝓡 4) b j y (σ y)
  let s : Fin r → (y : ASDGeometry.Complement G) → ASDWeightedGauge.EndFiber E y := e.localFrame b
  have hf (j : Fin r) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) x :=
    mdifferentiableAt_localFrameCoeff b hx hσ j
  have hs (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, s j y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x := by
    exact (((endFrame_contMDiffOn E H a b j).contMDiffAt (e.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have hterm (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, (f j • s j) y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x :=
    (hf j).smul_section (hs j)
  have hsum (t : Finset (Fin r)) :
      D.val (∑ j ∈ t, f j • s j) x = ∑ j ∈ t, D.val (f j • s j) x := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
          (fun y => (⟨y, (∑ k ∈ t, f k • s k) y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x := by
        simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun k hk => hterm k))
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) ht, ih]
  have hsumdiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, (∑ j : Fin r, f j • s j) y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j hj => hterm j))
  have heq : D.val σ x = D.val (∑ j : Fin r, f j • s j) x := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsumdiff Filter.univ_mem
    simpa [e, f, s] using (e.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) b (s := σ) hx)
  have hdelta (j : Fin r) : e.localFrameCoeff (𝓡 4) b i x (s j x) = if i = j then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx (s j) i]
    simp [s, e, hx, Finsupp.single_apply, eq_comm]
  have hDsum := hsum Finset.univ
  have hleib (j : Fin r) := D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)
  change e.localFrameCoeff (𝓡 4) b i x (D.val σ x v) =
    mvfderiv (𝓡 4) (f i) x v + ∑ j : Fin r,
      e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) * f j x
  calc
    _ = ∑ j : Fin r, (f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) := by
      rw [heq, hDsum]
      simp only [ContinuousLinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hleib j]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
      change f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * e.localFrameCoeff (𝓡 4) b i x (s j x) = _
      rw [hdelta j]
    _ = _ := by
      have hd : (∑ j : Fin r, mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) =
          mvfderiv (𝓡 4) (f i) x v := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]
        · intro j hj hji
          simp only [Ne.symm hji, ite_false, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_add_distrib, hd, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

/-- Fixed-chart chain rule for the actual coordinate vector. -/
theorem scalarCoordinate_chain :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℝ)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ) f ((extChartAt (𝓡 4) a).symm z) →
      ∀ (v : Model 4),
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a f z hz hf v
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a v hz]
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm z := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at h
  rw [hv] at h
  exact h.symm

/-- Reconstruction in the actual fixed chart by the inverse metric Gram
matrix. This makes the nondegeneracy step in the Koszul calculation explicit. -/
theorem chartGram_reconstruct :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (V : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      V ((extChartAt (𝓡 4) a).symm z) =
        ∑ i : Fin 4, (∑ j : Fin 4, (chartMetric g a z)⁻¹ i j *
          g.tensor ((extChartAt (𝓡 4) a).symm z)
            (V ((extChartAt (𝓡 4) a).symm z))
            (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
              ((extChartAt (𝓡 4) a).symm z))) • chartFrame a z i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a V z hz
  let c : Fin 4 → ℝ := fun i => (chartVector a V z) i
  let k : Fin 4 → ℝ := fun j => g.tensor ((extChartAt (𝓡 4) a).symm z)
    (V ((extChartAt (𝓡 4) a).symm z))
    (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
      ((extChartAt (𝓡 4) a).symm z))
  have hk : k = (chartMetric g a z).mulVec c := by
    funext j
    have hf : nativeChartCoordinateField (𝓡 4) a
        (EuclideanSpace.basisFun (Fin 4) ℝ j)
        ((extChartAt (𝓡 4) a).symm z) = chartFrame a z j := by
      simpa only [chartFrame] using
        (nativeChartCoordinateField_inverseChart (𝓡 4) a
          (EuclideanSpace.basisFun (Fin 4) ℝ j) hz)
    dsimp only [k]
    rw [hf, g.symmetric _ (V ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z j),
      ← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, c, chartMetric]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hc : (chartMetric g a z)⁻¹.mulVec k = c := by
    rw [hk, Matrix.mulVec_mulVec, ChartLeviCivita.chartMetric_inverse_mul g a z hz, Matrix.one_mulVec]
  conv_lhs => rw [← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrFun hc i
  simpa only [Matrix.mulVec, dotProduct, c, k] using h.symm

/-- Coordinate fields in the actual fixed chart genuinely commute. -/
theorem chartCoordinate_mlieBracket_zero :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      _root_.VectorField.mlieBracket (𝓡 4)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        ((extChartAt (𝓡 4) a).symm z) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a z hz i j
  exact nativeChartCoordinateField_mlieBracket (𝓡 4) a _ _
    ((extChartAt (𝓡 4) a).map_target hz)

/-- Directional derivatives of metric pairings of coordinate fields are the
literal derivatives of the metric matrix in the same fixed chart. -/
theorem chartMetric_directional :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      mvfderiv (𝓡 4) (fun x => g.tensor x
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j) x)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k) x))
        ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let e := extChartAt (𝓡 4) a
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hX (l : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X l x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) e.source := by
    intro x hx
    exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt
  let f : ASDGeometry.Complement G → ℝ := fun x => g.tensor x (X j x) (X k x)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (e.symm z) := by
    have hs := LeviCivitaSmooth.metric_pairing_contMDiffOn g e.source
      (isOpen_extChartAt_source (I := 𝓡 4) a) (X j) (X k) (hX j) (hX k)
    exact ((hs (e.symm z) (e.map_target hz)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)
  have hc := scalarCoordinate_chain a f z hz hf (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : (f ∘ e.symm) =ᶠ[nhds z] (fun y => chartMetric g a y j k) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with y hy
    dsimp only [e]
    simp only [Function.comp_apply, f, X, chartMetric,
      nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy, chartFrame]
  rw [he.fderiv_eq] at hc
  exact hc

/-- Koszul's formula in the actual fixed chart, before inverse-Gram
reconstruction. -/
theorem chartCoordinate_leviCivita_pairing :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      g.tensor ((extChartAt (𝓡 4) a).symm z)
        (leviCivitaFormula g
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
          ((extChartAt (𝓡 4) a).symm z))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k)
          ((extChartAt (𝓡 4) a).symm z)) =
      (fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
       fderiv ℝ (fun y => chartMetric g a y k i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
       fderiv ℝ (fun y => chartMetric g a y i j) z (EuclideanSpace.basisFun (Fin 4) ℝ k)) / 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let x := (extChartAt (𝓡 4) a).symm z
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hx : x ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz
  have hX (l : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun y => (⟨y, X l y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
    (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).mdifferentiableAt (by simp)
  have hk := LeviCivitaKoszul.koszul g x (X i) (X j) (X k) (hX i) (hX j) (hX k)
  have hb (s t : Fin 4) : _root_.VectorField.mlieBracket (𝓡 4) (X s) (X t) x = 0 :=
    chartCoordinate_mlieBracket_zero a z hz s t
  have hd (s t v : Fin 4) : mvfderiv (𝓡 4) (fun y => g.tensor y (X s y) (X t y)) x (X v x) =
      fderiv ℝ (fun y => chartMetric g a y s t) z (EuclideanSpace.basisFun (Fin 4) ℝ v) :=
    chartMetric_directional g a z hz v s t
  simpa only [hb, hd, map_zero, ContinuousLinearMap.zero_apply, sub_zero, add_zero, x, X] using hk

/-- The original pointwise Levi-Civita formula transported to one fixed
actual chart agrees with that chart's Christoffel formula. -/
theorem chartCoordinate_leviCivita :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      leviCivitaFormula g
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((extChartAt (𝓡 4) a).symm z) =
      ∑ k : Fin 4, christoffel g a z k i j • chartFrame a z k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  let V := leviCivitaFormula g (X j) (X i)
  change V ((extChartAt (𝓡 4) a).symm z) = _
  rw [chartGram_reconstruct g a V z hz]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hsym (l : Fin 4) : (fun y => chartMetric g a y l i) =
      (fun y => chartMetric g a y i l) := by
    funext y
    exact g.symmetric _ (chartFrame a y l) (chartFrame a y i)
  unfold christoffel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change (chartMetric g a z)⁻¹ k l *
    g.tensor ((extChartAt (𝓡 4) a).symm z) (V ((extChartAt (𝓡 4) a).symm z))
      (X l ((extChartAt (𝓡 4) a).symm z)) = _
  rw [chartCoordinate_leviCivita_pairing g a z hz i j l, hsym l]
  have hsym' : (fun y => chartMetric g a y j l) = (fun y => chartMetric g a y l j) := by
    funext y
    exact g.symmetric _ (chartFrame a y j) (chartFrame a y l)
  rw [hsym']
  ring

/-- Evaluating the actual smooth End tensor on all fixed-chart coordinate
fields gives a smooth section on the chart source. -/
theorem tensorCoordinateSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
        (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) a
          (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)⟩ :
          TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
        (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro p T hT a β
  apply EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT _
    (isOpen_extChartAt_source (I := 𝓡 4) a)
  intro j x hx
  exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt

/-- Actual section obtained by inserting the original chart's coordinate
fields into every covariant slot of the given full End tensor. -/
def tensorCoordinateSection (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4),
      (x : ASDGeometry.Complement G) → ASDWeightedGauge.EndFiber E x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro p T a β x
  exact T x (fun j => nativeChartCoordinateField (𝓡 4) a
    (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)

theorem tensorCoordinateSection_localFrameCoeff :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrameCoeff
        (𝓡 4) b l ((extChartAt (𝓡 4) a).symm z)
        (tensorCoordinateSection E H T a β ((extChartAt (𝓡 4) a).symm z)) =
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T a β l z hz
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  have h := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
    (s := tensorCoordinateSection E H T a β) hz.2 (i := l)
  simpa only [tensorCoordinateSection, CovariantWeakSobolev.tensorCoefficient, e, t,
    nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1, chartFrame] using h

theorem tensorCoordinateSection_component_deriv :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a → ∀ i : Fin 4,
      mvfderiv (𝓡 4) (fun x => (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber E) a).localFrameCoeff (𝓡 4) b l x
          (tensorCoordinateSection E H T a β x)) ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T hT a β l z hz i
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  let σ := tensorCoordinateSection E H T a β
  let f : ASDGeometry.Complement G → ℝ := fun x => t.localFrameCoeff (𝓡 4) b l x (σ x)
  have hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun x => (⟨x, σ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) (e.symm z) := by
    have hs := tensorCoordinateSection_contMDiffOn E H T hT a β
    exact ((hs (e.symm z) (e.map_target hz.1)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz.1))).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (e.symm z) :=
    mdifferentiableAt_localFrameCoeff b hz.2 hσ l
  have hc := scalarCoordinate_chain a f z hz.1 hf (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : (f ∘ e.symm) =ᶠ[nhds z]
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l := by
    filter_upwards [(chartDomain_isOpen E H a).mem_nhds hz] with y hy
    exact tensorCoordinateSection_localFrameCoeff E H b T a β l y hy
  rw [he.fderiv_eq] at hc
  exact hc

/-- The connection has the same value on the original weak frameSection and
the Mathlib local frame, by locality on the actual base set. -/
theorem nativeConnection_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (j : Fin r),
      x ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet →
      D.val (CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b a j) x =
      D.val ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrame b j) x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r a x b j hx
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  have hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b a j y⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x :=
    (((frameSection_contMDiffOn E H a b j).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, t.localFrame b j y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x :=
    (((endFrame_contMDiffOn E H a b j).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht Filter.univ_mem
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  exact frameSection_eq_localFrame E H a b j y hy

/-- The bundle-connection part of the actual tensor derivative in the
original scalar coordinates. -/
theorem tensorCoordinateSection_connection :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a → ∀ i : Fin 4,
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).localFrameCoeff
        (𝓡 4) b l ((extChartAt (𝓡 4) a).symm z)
        (D.val (tensorCoordinateSection E H T a β) ((extChartAt (𝓡 4) a).symm z)
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
            ((extChartAt (𝓡 4) a).symm z))) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      ∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel
        D.val b a i l c z * CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β c z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r p b T hT a β l z hz i
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  let σ := tensorCoordinateSection E H T a β
  let x := e.symm z
  let v := nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) x
  have hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun y => (⟨y, σ y⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x := by
    have hs := tensorCoordinateSection_contMDiffOn E H T hT a β
    exact ((hs x (e.map_target hz.1)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz.1))).mdifferentiableAt (by simp)
  have h := nativeConnection_localFrame_formula E H A D a x b hz.2 σ hσ v l
  have hd := tensorCoordinateSection_component_deriv E H b T hT a β l z hz i
  have hframe (c : Fin r) : D.val (t.localFrame b c) x v =
      D.val (CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b a c) x v := by
    rw [nativeConnection_frameSection_eq_localFrame E H A D a x b c hz.2]
  have hc (c : Fin r) : t.localFrameCoeff (𝓡 4) b l x
      (D.val (t.localFrame b c) x v) =
      CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D.val b a i l c z := by
    rw [hframe c]
    have hcoeff := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
      (s := fun y => D.val (CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b a c) y
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) y)) hz.2 (i := l)
    simpa only [CovariantWeakSobolev.connectionCoefficient, chartFrame, x, e, t, v,
      nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1] using hcoeff
  have hr (c : Fin r) : t.localFrameCoeff (𝓡 4) b c x (σ x) =
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β c z :=
    tensorCoordinateSection_localFrameCoeff E H b T a β c z hz
  calc
    _ = mvfderiv (𝓡 4) (fun y => t.localFrameCoeff (𝓡 4) b l y (σ y)) x v +
        ∑ c : Fin r, t.localFrameCoeff (𝓡 4) b l x (D.val (t.localFrame b c) x v) *
          t.localFrameCoeff (𝓡 4) b c x (σ x) := h
    _ = _ := by
      rw [hd]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [hc c, hr c]

/-- The actual full End first covariant tensor evaluated on the fixed chart
frame, with every original Christoffel correction slot expanded. -/
theorem endFirstTensor_coordinateFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target → ∀ (i : Fin 4) (β : Fin p → Fin 4),
      EndHigherCovariantJets.endFirstTensor E H g D T hT ((extChartAt (𝓡 4) a).symm z)
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j))) =
      D (tensorCoordinateSection E H T a β) ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i) -
        ∑ j : Fin p, ∑ l : Fin 4, christoffel g a z l i (β j) •
          tensorCoordinateSection E H T a (Function.update β j l) ((extChartAt (𝓡 4) a).symm z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g D p T hT a z hz i β
  classical
  let q := (extChartAt (𝓡 4) a).symm z
  let Y : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun j => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
  let X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    Fin.cons (Y i) (fun j => Y (β j))
  have hq : q ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz
  have hY (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    (LeviCivitaSmooth.coordinateField_smoothAt a _ hq).mdifferentiableAt (by simp)
  have hX (k : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hY i
    · exact hY (β j)
  have hs := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D T hT q X hX
  have hc (j : Fin p) :
      T q (fun k => Function.update (fun t => Y (β t)) j
        (leviCivitaFormula g (Y (β j)) (Y i)) k q) =
      ∑ l : Fin 4, christoffel g a z l i (β j) •
        tensorCoordinateSection E H T a (Function.update β j l) q := by
    let v := fun k => Y (β k) q
    let w := leviCivitaFormula g (Y (β j)) (Y i) q
    have hu : (fun k => Function.update (fun t => Y (β t)) j
        (leviCivitaFormula g (Y (β j)) (Y i)) k q) = Function.update v j w := by
      funext k
      by_cases hk : k = j <;> simp [hk, v, w]
    have hw : w = ∑ l : Fin 4, christoffel g a z l i (β j) • Y l q := by
      change leviCivitaFormula g
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ (β j)))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((extChartAt (𝓡 4) a).symm z) = _
      rw [chartCoordinate_leviCivita g a z hz i (β j)]
      apply Finset.sum_congr rfl
      intro l hl
      change christoffel g a z l i (β j) • chartFrame a z l =
        christoffel g a z l i (β j) •
          nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
            ((extChartAt (𝓡 4) a).symm z)
      rw [nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz]
      rfl
    rw [hu, hw]
    change (T q).toMultilinearMap (Function.update v j (∑ l : Fin 4,
      christoffel g a z l i (β j) • Y l q)) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [MultilinearMap.map_update_smul]
    congr 1
    apply congrArg (T q)
    funext k
    by_cases hk : k = j <;> simp [hk, v, Y, tensorCoordinateSection]
  have htuple : (fun k => X k q) = Fin.cons (chartFrame a z i)
      (fun j => chartFrame a z (β j)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;>
      exact nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz
  rw [htuple] at hs
  simp only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
  simp_rw [hc] at hs
  dsimp only [q] at hs
  unfold tensorCoordinateSection
  simpa only [tensorCoordinateSection, Y, chartFrame,
    nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz] using hs.symm

/-- Coordinate expression with the original bundle connection and the actual
metric's Christoffel symbols, before its identification with the native step. -/
def coefficientOperator :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      ((Fin p → Fin 4) → Fin r → Model 4 → ℝ) →
      Fin 4 → (Fin p → Fin 4) → Fin r → Model 4 → ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q f i β l z
  exact fderiv ℝ (f β l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient
      ASDWeightedGauge.EndModel D b q i l c z * f β c z) -
    ∑ t : Fin p, ∑ j : Fin 4,
      CovariantSobolev.christoffel g q z j i (β t) * f (Function.update β t j) l z

theorem coefficientOperator_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (f : (Fin p → Fin 4) → Fin r → Model 4 → ℝ)
      (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r) (z : Model 4),
      coefficientOperator E H g D b q f i β l z =
        fderiv ℝ (f β l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient
          ASDWeightedGauge.EndModel D b q i l c z * f β c z) -
        ∑ t : Fin p, ∑ j : Fin 4,
          CovariantSobolev.christoffel g q z j i (β t) * f (Function.update β t j) l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q f i β l z
  rfl

/-- Exact coefficient identification with the original native covariant
step on the same full End bundle and the same connection. -/
theorem endFirstTensor_coefficient_eq_operator :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a → ∀ (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r),
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a (Fin.cons i β) l z =
      coefficientOperator E H g D.val b a
        (fun α c => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a α c) i β l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D r p b T hT a z hz i β l
  let q := (extChartAt (𝓡 4) a).symm z
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  have hcoe := tensorCoordinateSection_localFrameCoeff E H b
    (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a (Fin.cons i β) l z hz
  have htuple : (fun j : Fin (p + 1) => nativeChartCoordinateField (𝓡 4) a
      (EuclideanSpace.basisFun (Fin 4) ℝ ((Fin.cons i β : Fin (p + 1) → Fin 4) j)) q) =
      Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      exact nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
  change t.localFrameCoeff (𝓡 4) b l q
    (EndHigherCovariantJets.endFirstTensor E H g D.val T hT q
      (fun j : Fin (p + 1) => nativeChartCoordinateField (𝓡 4) a
        (EuclideanSpace.basisFun (Fin 4) ℝ ((Fin.cons i β : Fin (p + 1) → Fin 4) j)) q)) = _ at hcoe
  rw [htuple] at hcoe
  rw [← hcoe]
  change t.localFrameCoeff (𝓡 4) b l q
    (EndHigherCovariantJets.endFirstTensor E H g D.val T hT q
      (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)))) = _
  rw [endFirstTensor_coordinateFrame E H g D.val T hT a z hz.1 i β]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hc := tensorCoordinateSection_connection E H A D b T hT a β l z hz i
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1] at hc
  have hs : (∑ j : Fin p, ∑ k : Fin 4, christoffel g a z k i (β j) *
      t.localFrameCoeff (𝓡 4) b l q (tensorCoordinateSection E H T a (Function.update β j k) q)) =
      ∑ j : Fin p, ∑ k : Fin 4, christoffel g a z k i (β j) *
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a (Function.update β j k) l z := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x : ℝ => christoffel g a z k i (β j) * x)
      (tensorCoordinateSection_localFrameCoeff E H b T a (Function.update β j k) l z hz)
  exact congrArg₂ (fun x y : ℝ => x - y) hc hs

/-- The literal weak-definition connection coefficient is smooth on its
actual fixed chart. -/
theorem nativeConnection_chartCoefficient_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (i : Fin 4) (out input : Fin r),
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.connectionCoefficient
        ASDWeightedGauge.EndModel D.val b q i out input)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r q b i out input
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q
  let U : Set (ASDGeometry.Complement G) := e.source ∩ t.baseSet
  let X := nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) q).inter t.open_baseSet
  have hsub : U ⊆ t.baseSet := fun _ hx => hx.2
  have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
    intro x hx
    exact (LeviCivitaSmooth.coordinateField_smoothAt q _ hx.1).contMDiffWithinAt
  have hc := nativeConnection_localFrameCoefficient_contMDiffOn E H A D q b U hU hsub X hX out input
  have hinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q).mono (fun _ hz => hz.1)
  have hmap : MapsTo e.symm
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) q) U := by
    intro z hz
    exact ⟨e.map_target hz.1, hz.2⟩
  have hcomp := hc.comp hinv hmap
  have hchart := hcomp.contDiffOn
  apply hchart.congr
  intro z hz
  have hbase : e.symm z ∈ t.baseSet := hz.2
  have hfield : X (e.symm z) = chartFrame q z i :=
    nativeChartCoordinateField_inverseChart (𝓡 4) q _ hz.1
  let σ : (x : ASDGeometry.Complement G) → ASDWeightedGauge.EndFiber E x :=
    fun x => D.val (CovariantWeakSobolev.frameSection ASDWeightedGauge.EndModel b q input) x (X x)
  have hcoeff := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hbase (i := out)
  simpa only [CovariantWeakSobolev.connectionCoefficient, Function.comp_def, e, t, σ, hfield] using hcoeff.symm

/-- Full finite index type for actual native tensor coefficients. -/
abbrev CoefficientIndex (r p : ℕ) := (Fin p → Fin 4) × Fin r

/-- Simultaneous finite array of all original native chart coefficients. -/
def tensorCoefficientArray :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (a : ASDGeometry.Complement G), Model 4 → EuclideanSpace ℝ (CoefficientIndex r p) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T a z
  exact WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient
    ASDWeightedGauge.EndModel b T a γ.1 γ.2 z)

theorem tensorCoefficientArray_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ a : ASDGeometry.Complement G,
      ContDiffOn ℝ ∞ (tensorCoefficientArray E H b T a)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T hT a
  apply contDiffOn_piLp' 2
  intro γ
  exact tensorCoefficient_contDiffOn E H b T hT a γ.1 γ.2

theorem tensorCoefficientArray_fderiv_component :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a → ∀ (γ : CoefficientIndex r p) (v : Model 4),
      (fderiv ℝ (tensorCoefficientArray E H b T a) z v) γ =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a γ.1 γ.2) z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T hT a z hz γ v
  let F := tensorCoefficientArray E H b T a
  have hF : DifferentiableAt ℝ F z :=
    (((tensorCoefficientArray_contDiffOn E H b T hT a) z hz).contDiffAt
      ((chartDomain_isOpen E H a).mem_nhds hz)).differentiableAt (by simp)
  have hp := congrArg (fun L => L v)
    (((EuclideanSpace.proj (𝕜 := ℝ) γ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv)
  change fderiv ℝ (fun x => F x γ) z v = (fderiv ℝ F z v) γ at hp
  exact hp.symm

/-- Principal matrix of the coordinate covariant derivative. The new
derivative index is the head of the output tensor multi-index. -/
def principalMatrix (r p : ℕ) (j : Fin 4) :
    Matrix (CoefficientIndex r (p + 1)) (CoefficientIndex r p) ℝ :=
  fun γ δ => if γ.1 0 = j ∧ δ = (Fin.tail γ.1, γ.2) then 1 else 0

/-- Finite zero-order matrix built from the actual End connection coefficient
and the actual Christoffel coefficients of the same metric and fixed chart. -/
def zeroOrderMatrix :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (z : Model 4),
      Matrix (CoefficientIndex r (p + 1)) (CoefficientIndex r p) ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q z γ δ
  classical
  exact (∑ c : Fin r,
      CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D b q
        (γ.1 0) γ.2 c z * (if δ = (Fin.tail γ.1, c) then 1 else 0)) -
    ∑ t : Fin p, ∑ j : Fin 4,
      CovariantSobolev.christoffel g q z j (γ.1 0) ((Fin.tail γ.1) t) *
        (if δ = (Function.update (Fin.tail γ.1) t j, γ.2) then 1 else 0)

/-- Actual finite-array first-order expression, with the coefficient matrices
above. Its equality to `endFirstTensor` is a separate proof obligation. -/
def finiteChartOperator :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      (Model 4 → EuclideanSpace ℝ (CoefficientIndex r p)) →
      Model 4 → EuclideanSpace ℝ (CoefficientIndex r (p + 1)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q f
  exact FiniteIndexMatrixIBP.localOperator
    (fun j _ => principalMatrix r p j) (zeroOrderMatrix E H p g D b q) f

theorem principalMatrix_contDiffOn (r p : ℕ) (j : Fin 4)
    (γ : CoefficientIndex r (p + 1)) (δ : CoefficientIndex r p)
    (U : Set (Model 4)) :
    ContDiffOn ℝ ∞ (fun _ : Model 4 => principalMatrix r p j γ δ) U :=
  contDiffOn_const

/-- All entries of the actual full End zero-order matrix are smooth in the
original chart, using the native connection's smoothness. -/
theorem zeroOrderMatrix_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G)
      (γ : CoefficientIndex r (p + 1)) (δ : CoefficientIndex r p),
      ContDiffOn ℝ ∞ (fun z => zeroOrderMatrix E H p g D.val b q z γ δ)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro A D r p g b q γ δ
  classical
  unfold zeroOrderMatrix
  apply ContDiffOn.sub
  · apply ContDiffOn.sum
    intro c hc
    exact (nativeConnection_chartCoefficient_contDiffOn E H A D q b (γ.1 0) γ.2 c).mul contDiffOn_const
  · apply ContDiffOn.sum
    intro t ht
    apply ContDiffOn.sum
    intro j hj
    exact (christoffel_contDiffOn_chartDomain E H g q j (γ.1 0) ((Fin.tail γ.1) t)).mul contDiffOn_const

/-- The finite zero-order matrix acts by the literal connection term minus
the Christoffel correction in every covariant slot. -/
theorem zeroOrderMatrix_mulVec :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (z : Model 4)
      (w : CoefficientIndex r p → ℝ) (γ : CoefficientIndex r (p + 1)),
      (zeroOrderMatrix E H p g D b q z).mulVec w γ =
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient
          ASDWeightedGauge.EndModel D b q (γ.1 0) γ.2 c z * w (Fin.tail γ.1, c)) -
        ∑ t : Fin p, ∑ j : Fin 4,
          CovariantSobolev.christoffel g q z j (γ.1 0) ((Fin.tail γ.1) t) *
            w (Function.update (Fin.tail γ.1) t j, γ.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q z w γ
  classical
  simp only [Matrix.mulVec, dotProduct, zeroOrderMatrix, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_eq_single (Fin.tail γ.1, c)]
    · simp
    · intro δ hδ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single (Function.update (Fin.tail γ.1) t j, γ.2)]
    · simp
    · intro δ hδ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- The fi03 finite operator, on the actual smooth End coefficient array,
is the array of the actual native first covariant tensor. -/
theorem finiteChartOperator_eq_endFirstTensor_array :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      finiteChartOperator E H p g D.val b a (tensorCoefficientArray E H b T a) z =
      tensorCoefficientArray E H b (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D r p b T hT a z hz
  classical
  let F := tensorCoefficientArray E H b T a
  ext γ
  have htuple : Fin.cons (γ.1 0) (Fin.tail γ.1) = γ.1 := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  have hnative := endFirstTensor_coefficient_eq_operator E H g A D b T hT a z hz
    (γ.1 0) (Fin.tail γ.1) γ.2
  rw [htuple] at hnative
  have hprincipal :
      (∑ j : Fin 4, FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
        (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))) γ =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a
        (Fin.tail γ.1) γ.2) z (EuclideanSpace.basisFun (Fin 4) ℝ (γ.1 0)) := by
    have hterm (j : Fin 4) :
        FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
          (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) γ =
        if γ.1 0 = j then
          (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) (Fin.tail γ.1, γ.2) else 0 := by
      by_cases hj : γ.1 0 = j
      · simp [FiniteIndexMatrixIBP.matrixAct, principalMatrix, Matrix.mulVec, dotProduct, hj]
      · simp [FiniteIndexMatrixIBP.matrixAct, principalMatrix, Matrix.mulVec, dotProduct, hj]
    have hsum : (∑ j : Fin 4, FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
        (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))) γ =
        ∑ j : Fin 4, FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
          (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) γ := by
      change (EuclideanSpace.proj (𝕜 := ℝ) γ) (∑ j : Fin 4,
        FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
          (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
      rw [map_sum]
      rfl
    rw [hsum]
    simp only [hterm]
    rw [Finset.sum_eq_single (γ.1 0)]
    · simpa only [ite_true] using tensorCoefficientArray_fderiv_component E H b T hT a z hz
        (Fin.tail γ.1, γ.2) (EuclideanSpace.basisFun (Fin 4) ℝ (γ.1 0))
    · intro j hj hne
      simp [Ne.symm hne]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  have hzero := zeroOrderMatrix_mulVec E H p g D.val b a z (WithLp.ofLp (F z)) γ
  change (∑ j : Fin 4, FiniteIndexMatrixIBP.matrixAct (principalMatrix r p j)
    (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))) γ +
    (zeroOrderMatrix E H p g D.val b a z).mulVec (WithLp.ofLp (F z)) γ = _
  rw [hprincipal, hzero]
  dsimp only [F, tensorCoefficientArray, WithLp.ofLp_toLp, coefficientOperator] at *
  linarith

/-- Actual finite compact-test Green identity for the End coordinate array,
with constant density one and the fi03 generic finite-index theorem. -/
theorem smoothEndTensor_finite_chart_green :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (a : ASDGeometry.Complement G)
      (psi : Model 4 → EuclideanSpace ℝ (CoefficientIndex r (p + 1))),
      ContDiff ℝ ∞ psi → HasCompactSupport psi →
      tsupport psi ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      let U := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a
      let P := fun j (_ : Model 4) => principalMatrix r p j
      let B := zeroOrderMatrix E H p g D.val b a
      let Adj := FiniteIndexMatrixIBP.localAdjoint U (fun _ => 1) P B psi
      ContDiff ℝ ∞ Adj ∧ HasCompactSupport Adj ∧ tsupport Adj ⊆ tsupport psi ∧
      (∫ z, inner ℝ (finiteChartOperator E H p g D.val b a (tensorCoefficientArray E H b T a) z) (psi z)
        ∂(LocalWeightedMatrixIBP.localWeightedVolume U (fun _ => 1))) =
      ∫ z, inner ℝ (tensorCoefficientArray E H b T a z) (Adj z)
        ∂(LocalWeightedMatrixIBP.localWeightedVolume U (fun _ => 1)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D r p b T hT a psi hpsi hc hs
  exact FiniteIndexMatrixIBP.local_weighted_matrix_ibp
    _ (fun _ => 1) (fun j _ => principalMatrix r p j) (zeroOrderMatrix E H p g D.val b a)
    (tensorCoefficientArray E H b T a) psi (chartDomain_isOpen E H a)
    contDiffOn_const (by intro x hx; norm_num)
    (fun j γ δ => principalMatrix_contDiffOn r p j γ δ _)
    (fun γ δ => zeroOrderMatrix_contDiffOn E H A D p g b a γ δ)
    (tensorCoefficientArray_contDiffOn E H b T hT a) hpsi hc hs

/-- Finite-index compact-test Green identity with the array of the actual
native first covariant End tensor as its left-hand side. -/
theorem smoothEndTensor_native_finite_chart_green :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (a : ASDGeometry.Complement G)
      (psi : Model 4 → EuclideanSpace ℝ (CoefficientIndex r (p + 1))),
      ContDiff ℝ ∞ psi → HasCompactSupport psi →
      tsupport psi ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      let U := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a
      let P := fun j (_ : Model 4) => principalMatrix r p j
      let B := zeroOrderMatrix E H p g D.val b a
      let Adj := FiniteIndexMatrixIBP.localAdjoint U (fun _ => 1) P B psi
      ContDiff ℝ ∞ Adj ∧ HasCompactSupport Adj ∧ tsupport Adj ⊆ tsupport psi ∧
      (∫ z, inner ℝ (tensorCoefficientArray E H b
        (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a z) (psi z)
        ∂(LocalWeightedMatrixIBP.localWeightedVolume U (fun _ => 1))) =
      ∫ z, inner ℝ (tensorCoefficientArray E H b T a z) (Adj z)
        ∂(LocalWeightedMatrixIBP.localWeightedVolume U (fun _ => 1)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D r p b T hT a psi hpsi hc hs
  obtain ⟨ha, hb, hc', hi⟩ := smoothEndTensor_finite_chart_green E H g A D b T hT a psi hpsi hc hs
  refine ⟨ha, hb, hc', ?_⟩
  have hmem : ∀ᵐ z ∂(LocalWeightedMatrixIBP.localWeightedVolume
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a) (fun _ => 1)),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a := by
    apply (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem (chartDomain_isOpen E H a).measurableSet
  have heq : (∫ z, inner ℝ (finiteChartOperator E H p g D.val b a (tensorCoefficientArray E H b T a) z) (psi z)
      ∂(LocalWeightedMatrixIBP.localWeightedVolume
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a) (fun _ => 1))) =
      ∫ z, inner ℝ (tensorCoefficientArray E H b
        (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a z) (psi z)
      ∂(LocalWeightedMatrixIBP.localWeightedVolume
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a) (fun _ => 1)) := by
    apply integral_congr_ae
    filter_upwards [hmem] with z hz
    rw [finiteChartOperator_eq_endFirstTensor_array E H g A D b T hT a z hz]
  rw [heq] at hi
  exact hi

/-- Whole-Lebesgue scalar integration by parts for smooth global functions.
The cutoff needed for an actual chart coefficient is a separate step. -/
private theorem scalar_compact_ibp (f test : Model 4 → ℝ) (v : Model 4)
    (hf : ContDiff ℝ ∞ f) (ht : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) :
    (∫ z, test z * fderiv ℝ f z v) =
      -∫ z, fderiv ℝ test z v * f z := by
  have hdf : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdt : Continuous (fun z => fderiv ℝ test z v) :=
    (ht.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdt.mul hf.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right)
  · exact (ht.continuous.mul hdf).integrable_of_hasCompactSupport hc.mul_right
  · exact (ht.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right
  · intro z hz
    exact ht.differentiable (by simp) z
  · intro z hz
    exact hf.differentiable (by simp) z

/-- A scalar local coefficient has the original unweighted compact-test
identity. This is local-to-global support bookkeeping for scalar coefficients;
it does not assert the native step identification. -/
theorem scalar_local_compact_ibp (U : Set (Model 4)) (f test : Model 4 → ℝ)
    (v : Model 4) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (ht : ContDiff ℝ ∞ test) (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, fderiv ℝ f z v * test z) =
      -∫ z, f z * fderiv ℝ test z v := by
  classical
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hc hU hs
  obtain ⟨V, hVo, hKV, hVW, hVc⟩ :=
    exists_open_between_and_isCompact_closure hc hWo hKW
  obtain ⟨chi, hchi, hchiRange, hchiSupport, hchiOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  have hchiU : tsupport chi ⊆ U := by
    rw [tsupport, hchiSupport]
    exact hWU
  have hchiV : ∀ z ∈ V, chi z = 1 := by
    intro z hz
    exact (hchiOne z).mp (subset_closure hz)
  let F : Model 4 → ℝ := fun z => if z ∈ U then chi z * f z else 0
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · have hlocal := hchi.contDiffAt.mul ((hf z hz).contDiffAt (hU.mem_nhds hz))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz] with y hy
      simp [F, hy]
    · have hzs : z ∉ tsupport chi := fun h => hz (hchiU h)
      have hzero : F =ᶠ[nhds z] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzs] with y hy
        simp [F, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hnear (z : Model 4) (hz : z ∈ tsupport test) : F =ᶠ[nhds z] f := by
    filter_upwards [hU.mem_nhds (hs hz), hVo.mem_nhds (hKV hz)] with y hyU hyV
    simp [F, hyU, hchiV y hyV]
  have hleft : (∫ z, fderiv ℝ F z v * test z) =
      ∫ z, fderiv ℝ f z v * test z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [(hnear z hz).fderiv_eq]
    · have ht0 : test z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ht0]
  have hright : (∫ z, F z * fderiv ℝ test z v) =
      ∫ z, f z * fderiv ℝ test z v := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [(hnear z hz).self_of_nhds]
    · have hdt : fderiv ℝ test z v = 0 := by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl
      simp [hdt]
  have hibp := scalar_compact_ibp F test v hF ht hc
  have hibp' : (∫ z, fderiv ℝ F z v * test z) =
      -(∫ z, F z * fderiv ℝ test z v) := by
    simpa only [mul_comm] using hibp
  rw [hleft, hright] at hibp'
  exact hibp'

/-- The original native chart coefficients of every actual smooth full End
tensor satisfy the unweighted scalar test integration-by-parts identity. -/
theorem smoothEndTensor_coefficient_compact_ibp :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
      ∀ (q : ASDGeometry.Complement G) (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r)
      (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) q →
      (∫ z, fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T q β l) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) * test z) =
        -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T q β l z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T hT q i β l test ht hc hs
  exact scalar_local_compact_ibp _ _ test _ (chartDomain_isOpen E H q)
    (tensorCoefficient_contDiffOn E H b T hT q β l) ht hc hs

/-- Original unweighted scalar weak-derivative test identity for the actual
smooth full End tensor and its original native first covariant step. -/
theorem smoothEndTensor_native_weakPartial_ibp :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (a : ASDGeometry.Complement G) (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r)
      (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val b T
        (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a i β l z * test z) =
      -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D r p b T hT a i β l test ht hc hs
  have hp (z : Model 4) (hz : z ∈ CovariantWeakSobolev.chartDomain (n := 4)
      ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a) :
      CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val b T
        (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a i β l z =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    unfold CovariantWeakSobolev.weakPartialCoefficient
    have hcons : (fun k => Fin.cases i β k) = Fin.cons i β := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> rfl
    rw [hcons]
    rw [endFirstTensor_coefficient_eq_operator E H g A D b T hT a z hz i β l]
    unfold coefficientOperator
    ring
  have hi : (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val b T
      (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) a i β l z * test z) =
      ∫ z, fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) * test z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [hp z (hs hz)]
    · have ht0 : test z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ht0]
  rw [hi]
  exact smoothEndTensor_coefficient_compact_ibp E H b T hT a i β l test ht hc hs

/-- Whole-function values for the registered actual Data. -/
theorem coefficientOperator_whole_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (q : ASDGeometry.Complement G),
      coefficientOperator E H (r := r) (p := p) g D b q =
      (fun f i β l z => fderiv ℝ (f β l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient
          ASDWeightedGauge.EndModel D b q i l c z * f β c z) -
        ∑ t : Fin p, ∑ j : Fin 4,
          CovariantSobolev.christoffel g q z j i (β t) * f (Function.update β t j) l z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q
  rfl

theorem tensorCoefficientArray_whole_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (a : ASDGeometry.Complement G), tensorCoefficientArray E H b T a =
      (fun z => WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient
        ASDWeightedGauge.EndModel b T a γ.1 γ.2 z)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p b T a
  rfl

theorem principalMatrix_whole_value (r p : ℕ) :
    principalMatrix r p = fun j (γ : CoefficientIndex r (p + 1)) (δ : CoefficientIndex r p) =>
      if γ.1 0 = j ∧ δ = (Fin.tail γ.1, γ.2) then 1 else 0 := by
  rfl

theorem zeroOrderMatrix_whole_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (q : ASDGeometry.Complement G),
      zeroOrderMatrix E H p g D b q = fun z (γ : CoefficientIndex r (p + 1)) (δ : CoefficientIndex r p) =>
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D b q
          (γ.1 0) γ.2 c z * (if δ = (Fin.tail γ.1, c) then 1 else 0)) -
        ∑ t : Fin p, ∑ j : Fin 4,
          CovariantSobolev.christoffel g q z j (γ.1 0) ((Fin.tail γ.1) t) *
            (if δ = (Function.update (Fin.tail γ.1) t j, γ.2) then 1 else 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q
  rfl

theorem finiteChartOperator_whole_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r : ℕ} (p : ℕ) (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (q : ASDGeometry.Complement G),
      finiteChartOperator E H p g D b q =
      FiniteIndexMatrixIBP.localOperator (fun j _ => principalMatrix r p j)
        (zeroOrderMatrix E H p g D b q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g D b q
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "END_CHART:OPERATOR_DRAFT:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
