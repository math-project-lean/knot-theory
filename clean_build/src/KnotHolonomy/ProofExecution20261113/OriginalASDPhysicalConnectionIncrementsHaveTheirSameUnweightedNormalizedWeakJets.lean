import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalConnectionIncrementsHaveTheSameFullAxisWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets

universe u

open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1446:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9ffd58d2b789_B1446_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev Word := List (Fin 4)
private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev der {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (direction i)
private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Set E4) (v : E4 → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B
private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : Set E4) (k : ℕ) (jets : Word → Lp F 2 (volume.restrict B)) :=
  ∀ (w : Word) (i : Fin 4), w.length < k → ∀ v, Test B v →
    (∫ x, inner ℝ (jets (i :: w) x) (v x) ∂volume.restrict B) =
      -(∫ x, inner ℝ (jets w x) (der i v x) ∂volume.restrict B)

private theorem reindex_weak {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [InnerProductSpace ℝ A] [InnerProductSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] F) {B : Set E4} {k : ℕ} {jets : Word → Lp A 2 (volume.restrict B)}
    (hWeak : Weak B k jets) :
    Weak B k (fun w => e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) := by
  intro w i hw v hv
  let v' : E4 → A := e.symm ∘ v
  have hs : tsupport v' ⊆ tsupport v := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by
      change e.symm (v x) = 0
      rw [image_eq_zero_of_notMem_tsupport hn,map_zero])
  have hv' : Test B v' :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩
  have hδ : ∀ x, der i v' x = e.symm (der i v x) := by
    intro x
    change fderiv ℝ (e.symm.toLinearIsometry.toContinuousLinearMap ∘ v) x (direction i) = _
    rw [fderiv_comp x e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
      (hv.1.differentiable (by simp) x),e.symm.toLinearIsometry.toContinuousLinearMap.fderiv]
    rfl
  have hLeft :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets (i :: w) x) (v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets (i :: w))] with x hx
    exact (congrArg (fun a : F => inner ℝ a (v x)) hx).trans (e.inner_map_eq_flip _ _)
  have hRight :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets w x) (der i v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets w)] with x hx
    exact (congrArg (fun a : F => inner ℝ a (der i v x)) hx).trans
      ((e.inner_map_eq_flip _ _).trans (congrArg (inner ℝ (jets w x)) (hδ x).symm))
  change (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) =
      -(∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B)
  rw [hLeft,hRight]
  exact hWeak w i hw v' hv'

private theorem reindex_bound {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F)
    {μ : Measure E4} (u : Lp A 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp u‖ ≤ ‖u‖ := by
  have he : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    refine e.toLinearIsometry.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => ?_
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [e.norm_map,one_mul]
  exact (e.toLinearIsometry.toContinuousLinearMap.norm_compLp_le u).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u))

private abbrev TensorIndex (d : ℕ) := TensorHSReadout.Index 4 d 1
private abbrev ModelColor (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev TensorColor (d : ℕ) := EuclideanSpace ℝ (TensorIndex d)

private def directionSlice (d : ℕ) (i : Fin 4) : TensorColor d →L[ℝ] ModelColor d :=
  ({ toFun := fun v => WithLp.toLp 2 (fun n : Fin d => v.ofLp ((fun _ => i),n))
     map_add' := by intro v u; apply PiLp.ext; intro n; rfl
     map_smul' := by intro t v; apply PiLp.ext; intro n; rfl } :
      TensorColor d →ₗ[ℝ] ModelColor d).toContinuousLinearMap

private theorem directionSlice_coord (d : ℕ) (i : Fin 4) (v : TensorColor d) (l : Fin d) :
    (directionSlice d i v).ofLp l = v.ofLp ((fun _ => i),l) := rfl

run_cmd recordBoundary "ACTUAL_RANK_ONE_DIRECTION_SLICE_AND_ISOMETRIC_WEAK_TESTS"

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

run_cmd recordBoundary "SAME_POSITIVE_CONE_DENSITY_AND_CONULL_FLAT_COVER"
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_normalized_four_actual_connection_increments_have_all_the_same_weak_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions → (∀ q : P, 0 < S.weight q) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let d := Module.finrank ℝ ad;
    let bF := stdOrthonormalBasis ℝ ad;
    let F := EuclideanSpace ℝ (Fin d);
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
    let iter := fun (w : List (Fin 4)) (v : V → F) => w.foldr δ v;
    let vol := (volume : Measure V);
    let Test := fun (B : Set V) (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (q₀ : P) (x₀ : V) (R : ℝ), 0 < R →
      let ec := originalComplementAdaptedChart G C.chart q₀;
      Metric.closedBall x₀ R ⊆ U →
      (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
      let B := Metric.ball x₀ R;
      let flat := vol.restrict B;
      ∀ k : ℕ,
        let Jnative := ASDDomains.JetSpace μ 1 k;
        let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 k;
        let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 k;
        ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
          ∃ D > (0 : ℝ), ∀ (aH : Sob) (aRef : ASDAdjoint.CovariantTensor E 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k S.weight aH aRef →
          ∀ (α : Fin 4 → V → ad),
            (∀ i, ContDiffOn ℝ ∞ (α i) Off) →
            (∀ i (z : Off), α i z.val = C.fiberIsometry z
              (aRef (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir i)))) →
            ∃ a : Fin 4 → List (Fin 4) → Lp F 2 flat,
              (∀ j (word : List (Fin 4)) (i : Fin 4), word.length < k →
                ∀ v, Test B v →
                  (∫ x : V, inner ℝ (a j (i :: word) x) (v x) ∂flat) =
                    -(∫ x : V, inner ℝ (a j word x) (δ i v x) ∂flat)) ∧
              (∀ j word, word.length ≤ k →
                let f := iter word (fun x : V => (w x)⁻¹ • bF.repr (α j x));
                (fun x : V => a j word x) =ᵐ[flat] f ∧ MemLp f 2 flat) ∧
              ∀ (j : Fin 4) (m : ℕ) (i : Fin m → Fin 4), m ≤ k →
                ‖a j (List.ofFn i)‖ ≤ D * ‖aH.val‖ := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ hν hGeom hWeightPos s C V U Off pc d bF F dir δ iter vol Test₀
    w hw hWeight q₀ x₀ R hR ec hBU hTarget B flat k Jnative Xnative Sob X hX
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hB : IsOpen B := Metric.isOpen_ball
  have hOff : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hBClosed : closure B ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hClosureB : IsCompact (closure B) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hBClosed
  have hBO : B ⊆ U := Metric.ball_subset_closedBall.trans hBU
  have hFull : ∀ᵐ z ∂flat, z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hB.measurableSet,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hBO hz,hn⟩
  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  have hρ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  let inc : Off → V := Subtype.val
  let flatOff := Measure.comap inc flat
  let physOff := (((vol.comap inc).withDensity
    (fun z : Off => ENNReal.ofReal (ρ z.val)))).restrict (inc ⁻¹' B)
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  obtain ⟨hMap,hAC⟩ := off_measure hOff.measurableSet hB.measurableSet hFull ρ
    hρ.1.continuous hρ.2.1
  have hMap₀ : MeasurePreserving inc flatOff flat := hMap
  have hAC₀ : flatOff ≪ physOff := hAC
  run_tac liftM (recordBoundary "SAME_CHART_BALL_AND_B1281_DENSITY")

  obtain ⟨Cread,hCread,read,hRead,_hCore,hReadWeak,hReadZero,_hReadPhys⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 1 k B hB hClosureB (hBClosed.trans hBU)
      (fun z hz => hTarget z (hBClosed hz)) X hX
  run_tac liftM (recordBoundary "SAME_B1426_RANK_ONE_NATIVE_READ")

  let N := Fintype.card (TensorIndex d)
  let e : TensorColor d ≃ₗᵢ[ℝ] ModelColor N :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (TensorIndex d))
  let slice (j : Fin 4) : ModelColor N →L[ℝ] F :=
    (directionSlice d j).comp e.symm.toLinearIsometry.toContinuousLinearMap
  let fixedSlice (j : Fin 4) (_ : V) : ModelColor N →L[ℝ] F := slice j
  have hFixedSlice (j : Fin 4) : ContDiffOn ℝ ∞ (fixedSlice j) U := contDiffOn_const
  have hMult j :=
    OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets.the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets
      N d U x₀ R hU hR hBU (fixedSlice j) (hFixedSlice j) k
  choose Cmult hCmult chooseJets using hMult
  let Ctotal : ℝ := 1 + ∑ j : Fin 4, Cmult j
  let Budget : ℝ := ∑ n : Fin (k + 1), ∑ i : Fin n.val → Fin 4, Cread
  have hT1 : 1 ≤ Ctotal := by
    have hb : 0 ≤ ∑ j : Fin 4, Cmult j := Finset.sum_nonneg fun j _ => (hCmult j).le
    dsimp [Ctotal]
    linarith
  have hBud : 0 ≤ Budget := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => hCread.le
  have hTc (j : Fin 4) : Cmult j ≤ Ctotal :=
    (Finset.single_le_sum (f := Cmult) (fun j _ => (hCmult j).le)
      (Finset.mem_univ j)).trans (by dsimp [Ctotal]; linarith)
  refine ⟨Ctotal * (1 + Budget),mul_pos (zero_lt_one.trans_le hT1) (by linarith),?_⟩
  run_tac liftM (recordBoundary "SAME_B1433_MULTIPLIER_AND_COMMON_BOUND_BEFORE_INPUTS")

  intro aH aRef hPhysical α hα hαRead
  let xA : X := ⟨aH.val,by
    change aH.val ∈ (X : Set Jnative)
    rw [hX]
    exact aH.property⟩
  let normalized : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • aRef q
  let cRead (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 1) ad g q ASDDomains.coefficientBasis
  have hCP (q : P) :
      cRead q (aRef q) =
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) aRef q := by
    dsimp only [cRead]
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    simp [CovariantWeakSobolev.weightedTensor]
  have hPhysical' :
      (fun q => cRead q (normalized q)) =ᵐ[μ] (fun q => xA.val.ofLp 0 q) := by
    change
      (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) aRef q)
        =ᵐ[μ] (fun q => S.weight q • xA.val.ofLp 0 q) at hPhysical
    filter_upwards [hPhysical] with q hq
    let v : TensorColor d := xA.val.ofLp 0 q
    change cRead q ((S.weight q)⁻¹ • aRef q) = v
    have hCFC : cRead q (aRef q) = S.weight q • v := (hCP q).trans hq
    have hCancel : (S.weight q)⁻¹ • (S.weight q • v) = v := by
      rw [smul_smul,inv_mul_cancel₀ (hWeightPos q).ne',one_smul]
    rw [map_smul,hCFC]
    exact hCancel
  let pull (z : Off) : TensorColor d :=
    WithLp.toLp 2 fun i : TensorIndex d =>
      bF.repr (C.fiberIsometry z (normalized (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))))) i.2
  have hPull : (fun z : Off => read [] xA z.val) =ᵐ[physOff] pull :=
    hReadZero xA normalized hPhysical'
  have hPullFlat := hAC₀.ae_eq hPull
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_ZERO_SLOT_OF_THE_SAME_NORMALIZED_TENSOR")

  let oldJets (word : Word) : Lp (TensorColor d) 2 flat := read word xA
  let reindexed (word : Word) : Lp (ModelColor N) 2 flat := e.toLinearIsometry.toContinuousLinearMap.compLp (oldJets word)
  have hWeakOld : Weak B k oldJets := by
    intro word i hw v hv
    exact hReadWeak xA word i hw v hv.1 hv.2.1 hv.2.2
  have hWeakNew : Weak B k reindexed := reindex_weak e hWeakOld
  have hNorm (word : Word) (hh : word.length ≤ k) :
      ‖reindexed word‖ ≤ Cread * ‖aH.val‖ := by
    exact (reindex_bound e (oldJets word)).trans (hRead word hh xA)
  have hBudget : (∑ n : Fin (k + 1), ∑ i : Fin n.val → Fin 4, ‖reindexed (List.ofFn i)‖)
      ≤ Budget * ‖aH.val‖ := by
    unfold Budget
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ =>
      hNorm (List.ofFn i) (List.length_ofFn.trans_le (Nat.le_of_lt_succ n.isLt))
  have hex j := chooseJets j reindexed hWeakNew
  choose jets hJetsWeak hJetsRead hJetsBound using hex

  let f (j : Fin 4) (x : V) : F := (w x)⁻¹ • bF.repr (α j x)
  have hZero (j : Fin 4) : (fun x => jets j [] x) =ᵐ[flat] f j := by
    have hZeroWeighted : (fun x => jets j [] x) =ᵐ[flat]
        fun x => fixedSlice j x (reindexed [] x) := by
      simpa only [List.foldr_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        using hJetsRead j [] (Nat.zero_le k)
    refine hZeroWeighted.trans ?_
    apply (congrArg (fun m : Measure V =>
      (fun x => fixedSlice j x (reindexed [] x)) =ᵐ[m] f j) hMap₀.map_eq).mp
    apply hInc.ae_map_iff.mpr
    have hMapRead : (fun x : V => reindexed [] x) =ᵐ[flat]
        fun x => e (oldJets [] x) := e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (oldJets [])
    filter_upwards [hMap₀.quasiMeasurePreserving.ae hMapRead,hPullFlat] with z hReindex hNative
    change reindexed [] z.val = e (oldJets [] z.val) at hReindex
    change oldJets [] z.val = pull z at hNative
    change slice j (reindexed [] z.val) = (w z.val)⁻¹ • bF.repr (α j z.val)
    rw [hReindex,hNative,hWeight z,hαRead j z]
    change directionSlice d j (e.symm (e (pull z))) = _
    rw [e.symm_apply_apply]
    apply PiLp.ext
    intro l
    change (directionSlice d j (pull z)).ofLp l =
      (S.weight (pc z))⁻¹ * (bF.repr (C.fiberIsometry z
        (aRef (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir j))))).ofLp l
    rw [directionSlice_coord]
    change bF.repr (C.fiberIsometry z
      (normalized (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir j)))) l = _
    simp only [normalized,_root_.smul_apply,map_smul] <;> rfl
  run_tac liftM (recordBoundary "EXACT_NORMALIZED_AGY58_ALPHA_ZERO_SLOT_ON_THE_SAME_FLAT_BALL")

  let O := B ∩ Off
  have hO : IsOpen O := hB.inter hOff
  have hOsub : O ⊆ B := inter_subset_left
  have hONull : flat (B \ O) = 0 := by
    have hNullOff : flat Offᶜ = 0 := ae_iff.mp hFull
    exact measure_mono_null (fun x hx hxOff => hx.2 ⟨hx.1,hxOff⟩) hNullOff
  have hClass (j : Fin 4) : ContDiffOn ℝ ∞ (f j) O := by
    have hOn : O ⊆ U := inter_subset_left.trans hBO
    have hNonzero (x : V) (hx : x ∈ O) : w x ≠ 0 := by
      let z : Off := ⟨x,hx.2⟩
      rw [show w x = S.weight (pc z) from hWeight z]
      exact (hWeightPos (pc z)).ne'
    exact ((hw.mono hOn).inv hNonzero).smul
      (bF.repr.toContinuousLinearMap.contDiff.comp_contDiffOn ((hα j).mono inter_subset_right))
  refine ⟨jets,hJetsWeak,?_,?_⟩
  · intro j word hh
    have hZeroO := (hZero j).filter_mono (ae_mono (Measure.restrict_mono hOsub le_rfl))
    obtain ⟨_,hWords⟩ :=
      OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives.the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part
        d B O hB hO hOsub k (jets j) (hJetsWeak j) (f j) (hClass j) hZeroO
    have hSame := hWords hONull word hh
    exact ⟨hSame,MemLp.ae_eq hSame (Lp.memLp (jets j word))⟩
  · intro j m i hm
    refine (hJetsBound j m i hm).trans ?_
    calc
      Cmult j * (∑ n : Fin (k + 1), ∑ i : Fin n.val → Fin 4, ‖reindexed (List.ofFn i)‖)
          ≤ Cmult j * (Budget * ‖aH.val‖) := mul_le_mul_of_nonneg_left hBudget (hCmult j).le
      _ ≤ Ctotal * ((1 + Budget) * ‖aH.val‖) := by
        have hb : Budget ≤ 1 + Budget := by linarith
        exact mul_le_mul (hTc j) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
          (mul_nonneg hBud (norm_nonneg _)) (zero_le_one.trans hT1)
      _ = Ctotal * (1 + Budget) * ‖aH.val‖ := by rw [mul_assoc]

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_normalized_four_actual_connection_increments_have_all_the_same_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets
