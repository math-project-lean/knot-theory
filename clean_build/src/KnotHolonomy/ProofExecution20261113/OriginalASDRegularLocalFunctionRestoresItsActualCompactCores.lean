import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteBodyAtlasUsesItsSameChosenRegularCells
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1233:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_70230300a307_B1233_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace

section Locality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y,σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y,σ y⟩ : TotalSpace F V) = ⟨y,0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha, CovariantDerivative.zero, Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem jet_sections_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
      CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet, hT x hx]
  | succ k ih =>
    intro X x hx
    let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
    let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
    have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ih Y y hy
    have ha := covariant_germ_zero A σ hσ
    let z₀ : Fin (CovariantSobolev.tensorRank p (k+1)) := (0 : Fin (CovariantSobolev.tensorRank p k+1))
    change A σ x (X z₀ x) - (∑ i,
      CovariantSobolev.iteratedCovariantJet F g A T k
        (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
    rw [ha, zero_apply, Finset.sum_eq_zero (fun _ _ => ih _ x hx), sub_zero]

omit [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem weighted_jets_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) {O : Set M}
    (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) (j : ℕ) (x : M) (hx : x ∈ O) :
    CovariantSobolev.weightedJet F g A b (fun _ => 1) T j x = 0 := by
  apply WithLp.ofLp_injective 2
  funext a
  have hz : CovariantSobolev.jetAt F g A T j x (fun i =>
      CovariantSobolev.metricFrame g x (a.1 i)) = 0 :=
    jet_sections_zero_on_open g A T hO hT j _ x hx
  simp [CovariantSobolev.weightedJet, hz]

end Locality

run_cmd recordBoundary "NATIVE_JET_LOCALITY_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores :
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
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      ∀ f : V → W0, ContDiff ℝ ∞ f → tsupport f ⊆ Q →
        let fromLocal := fun q : P =>
          @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
            (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
        ∃ T : ASDAdjoint.CovariantTensor E 0,
          (∀ q v, T q v = fromLocal q) ∧
          CovariantSobolev.SmoothTensor ad T ∧
          Set.EqOn (read0 T) f U ∧
          IsCompact (c.symm '' tsupport f) ∧
          closure {q : P | ∃ v, T q v ≠ 0} ⊆ c.symm '' tsupport f ∧
          ((∀ a' : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a')) →
            (∀ a' : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a')) →
            ∃ (y : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
              (x : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2),
              y.val.val = T ∧ x.val.val = T)
 := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed hGeom a V c tr U I0 W0 bF decode read0 Q hQ hQU f hf hfQ fromLocal
  let L : Set V := tsupport f
  let H : Set P := c.symm '' L
  have hLU : L ⊆ U := hfQ.trans hQU
  have hL : IsCompact L := hQ.of_isClosed_subset (isClosed_tsupport f) hfQ
  have hTarget : U ⊆ c.target := fun _ hz => hz.1
  have hH : IsCompact H := hL.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono (hLU.trans hTarget))
  have hHS : H ⊆ c.source ∩ tr.baseSet := by
    rintro q ⟨z,hz,rfl⟩
    exact ⟨c.map_target (hTarget (hLU hz)),(hLU hz).2⟩
  have hZero (q : P) (hq : q ∉ H) : fromLocal q = 0 := by
    by_cases h : q ∈ c.source ∧ q ∈ tr.baseSet
    · have hfzero : f (c q) = 0 := by
        apply notMem_support.mp
        intro hmem
        exact hq ⟨c q,subset_tsupport f hmem,c.left_inv h.1⟩
      simp [fromLocal, h, hfzero, decode]
    · simp [fromLocal, h]
  have hCoord (q : P) (hq : q ∈ c.source ∧ q ∈ tr.baseSet) :
      (tr ⟨q,fromLocal q⟩).2 = decode (f (c q)) := by
    simp only [fromLocal, ite_eq_left hq]
    rw [← tr.continuousLinearMapAt_apply_of_mem ℝ hq.2,
      tr.continuousLinearMapAt_symmL hq.2]
  let decodeL : W0 →L[ℝ] ad := ∑ j : Fin ASDDomains.coefficientDimension,
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : I0 => ℝ)
      ((fun i : Fin 0 => Fin.elim0 i),j)).smulRight (bF j)
  have hDecode (v : W0) : decodeL v = decode v := by
    simp [decodeL,decode,PiLp.proj,PiLp.projₗ,WithLp.linearEquiv]
  have hSection : ASDAdjoint.SmoothSection E J fromLocal := by
    intro q
    by_cases hq : q ∈ H
    · have hqb := hHS hq
      apply (Bundle.Trivialization.contMDiffAt_section_iff
        (IB := 𝓡 4) (n := ∞) (trivializationAt ad (ASDAdjoint.Fiber E) a) hqb.2).2
      have hSmooth : ContMDiffAt (𝓡 4) 𝓘(ℝ,ad) ∞ (decodeL ∘ f ∘ c) q :=
        decodeL.contDiff.contDiffAt.contMDiffAt.comp q
          (hf.contDiffAt.contMDiffAt.comp q (contMDiffAt_extChartAt' (I := 𝓡 4) (by simpa only [c, extChartAt_source] using hqb.1)))
      apply hSmooth.congr_of_eventuallyEq
      filter_upwards [((isOpen_extChartAt_source a).inter tr.open_baseSet).mem_nhds hqb] with t ht
      exact (hCoord t ht).trans (hDecode _).symm
    · rw [Bundle.contMDiffAt_section]
      let tq := trivializationAt ad (ASDAdjoint.Fiber E) q
      have hb : q ∈ tq.baseSet := mem_baseSet_trivializationAt _ _ _
      apply (contMDiffAt_const (c := (0 : ad))).congr_of_eventuallyEq
      filter_upwards [hH.isClosed.isOpen_compl.mem_nhds hq, tq.open_baseSet.mem_nhds hb] with t ht ht'
      rw [hZero t ht, ← tq.continuousLinearMapAt_apply_of_mem ℝ ht',map_zero]
  let T : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (fromLocal q)
  have hT (q : P) (v : Fin 0 → TangentSpace (𝓡 4) q) : T q v = fromLocal q := rfl
  have hSmooth : CovariantSobolev.SmoothTensor ad T := by
    intro q index z hz
    have hzT : z ∈ (extChartAt (𝓡 4) q).target := hz.1
    have hzB : (extChartAt (𝓡 4) q).symm z ∈
        (trivializationAt ad (ASDAdjoint.Fiber E) q).baseSet := hz.2
    have hval := (Bundle.Trivialization.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (trivializationAt ad (ASDAdjoint.Fiber E) q) hzB).1
        (hSection ((extChartAt (𝓡 4) q).symm z))
    have hchart := contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hzT
    have hread := hval.comp_contMDiffWithinAt z hchart
    apply hread.contDiffWithinAt.mono (fun _ hw => hw.1) |>.congr
    · intro y hy
      simp only [hT, Function.comp_apply]
    · simp only [hT, Function.comp_apply]
  have hRead : Set.EqOn (read0 T) f U := by
    intro z hz
    let q : P := c.symm z
    have hzT := hTarget hz
    have hq : q ∈ c.source ∧ q ∈ tr.baseSet := ⟨c.map_target hzT,hz.2⟩
    have hcoord : tr.continuousLinearMapAt ℝ q (fromLocal q) = decode (f z) := by
      rw [tr.continuousLinearMapAt_apply_of_mem ℝ hq.2,hCoord q hq]
      rw [show c q = z from c.right_inv hzT]
    change AdjointTensorChartReadout.localReadout E J (p := 0) g a bF T z = f z
    rw [AdjointTensorChartReadout.localReadout_full_value]
    ext k
    change inner ℝ (tr.continuousLinearMapAt ℝ q (T q _)) (bF k.2) = f z k
    rw [hT,hcoord]
    obtain ⟨alpha,k⟩ := k
    have ha : alpha = (fun i : Fin 0 => (Fin.elim0 i : Fin 4)) := Subsingleton.elim _ _
    subst alpha
    change inner ℝ (∑ j : Fin ASDDomains.coefficientDimension,
        f z ((fun i : Fin 0 => Fin.elim0 i),j) • bF j) (bF k) =
      f z ((fun i : Fin 0 => Fin.elim0 i),k)
    rw [sum_inner]
    simp_rw [real_inner_smul_left,orthonormal_iff_ite.mp bF.orthonormal]
    simp [mul_ite]
  have hSupp : closure {q : P | ∃ v, T q v ≠ 0} ⊆ H := by
    apply hH.isClosed.closure_subset_iff.mpr
    intro q hq
    by_contra h
    obtain ⟨v,hv⟩ := hq
    exact hv ((hT q v).trans (hZero q h))
  run_tac liftM (recordBoundary "REGULAR_RESTORE_EXACT_READ_AND_COMPACT_ZERO_GERM")
  have hTZero (q : P) (hq : q ∉ H) : T q = 0 := by
    ext v
    rw [hT, hZero q hq]
    rfl
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := by
    let Kamb : Set (Completion.Ambient disk) := Subtype.val '' H
    have hKamb : IsCompact Kamb := hH.image continuous_subtype_val
    have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
      intro x hx hx'
      obtain ⟨q,_,rfl⟩ := hx'
      exact q.property hx
    intro s
    let C := S.atlas.charts s
    let cover := ASDGeometry.uniformizingMap G ν C.chart
    let Uc := ASDGeometry.uniformizingSource G ν C.chart
    let F := originalActualOffAxisCoverTensor E J C 0 T
    have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    have hCover : ContinuousOn cover Uc :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)
    have hReadF := original_actual_off_axis_cover_tensor_full_value E J C 0 T
    have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 T hSmooth
    refine original_smooth_native_tensor_lift_is_orbifold E C 0 T F ?_ hReadF
    intro z hz
    by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
    · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
        by_contra h
        exact ho ⟨hz,h⟩
      have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
        (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
          (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
      have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hlocal] with y hy
        by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hyOff⟩
          let q := ASDAdjoint.coverPoint ν C.chart y'
          have hq : q ∉ H := fun h => hy ⟨q,h,rfl⟩
          apply ContinuousMultilinearMap.ext
          intro v
          calc
            F y v = C.fiberIsometry y' (T q (fun i => ASDAdjoint.coverTangent ν C.chart y' (v i))) :=
              hReadF y' v
            _ = (0 : OriginalCoverTensorSpace 0) v := by rw [hTZero q hq]; simp
        · change originalActualOffAxisCoverTensor E J C 0 T y = 0
          simp [originalActualOffAxisCoverTensor,hyOff]
      exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt
  run_tac liftM (recordBoundary "SAME_RESTORED_TENSOR_SMOOTH_ACROSS_ALL_ORIGINAL_AXES")
  refine ⟨T,hT,hSmooth,hRead,hH,hSupp,?_⟩
  intro hAdj hTan
  have hFinite : μ H < ⊤ := by
    have hPre : c ⁻¹' L ∩ c.source = H := by
      ext q
      constructor
      · rintro ⟨hqL,hqS⟩
        exact ⟨c q,hqL,c.left_inv hqS⟩
      · rintro ⟨z,hz,rfl⟩
        have hzT := hTarget (hLU hz)
        exact ⟨by change c (c.symm z) ∈ L; rwa [c.right_inv hzT],c.map_target hzT⟩
    let ρ := AdjointCoordinateDensity.density G g a
    have hmap : Measure.map c (μ.restrict c.source) L = μ H := by
      rw [Measure.map_apply_of_aemeasurable
        (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ) hL.measurableSet,
        Measure.restrict_apply' (isOpen_extChartAt_source a).measurableSet,hPre]
    have hVol := AdjointCoordinateDensity.metricVolume_map_density g a μ hGeom.volume
    have hρ : ContinuousOn ρ L :=
      (AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono (hLU.trans hTarget)
    obtain ⟨B,hB⟩ := hL.bddAbove_image hρ
    have hV : (volume : Measure V).restrict c.target L < ⊤ :=
      (Measure.restrict_le_self (s := c.target) (μ := (volume : Measure V)) L).trans_lt hL.measure_lt_top
    rw [← hmap, hVol, withDensity_apply _ hL.measurableSet]
    have hUpper : ENNReal.ofReal B * (volume : Measure V).restrict c.target L < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
    apply lt_of_le_of_lt _ hUpper
    calc
      _ ≤ ∫⁻ _ in L, ENNReal.ofReal B ∂(volume : Measure V).restrict c.target := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
        exact ENNReal.ofReal_le_ofReal (hB ⟨z,hz,rfl⟩)
      _ = ENNReal.ofReal B * (volume : Measure V).restrict c.target L := by
        rw [lintegral_const, Measure.restrict_apply_univ]
  letI : IsFiniteMeasure (μ.restrict H) := ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
  let b := ASDDomains.coefficientBasis
  let F (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  have hMeas := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
    S hAdj hTan 0 T hSmooth (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
  have hJ (j : ℕ) : MemLp (F j) 2 μ := by
    let Jet := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Jet := borel Jet
    letI : BorelSpace Jet := ⟨rfl⟩
    have hj : Measurable (F j) := hMeas j
    have hSuppJet : support (F j) ⊆ H := by
      intro q hq
      by_contra hqH
      exact hq (weighted_jets_zero_on_open g Dref.val b T hH.isClosed.isOpen_compl hTZero j q hqH)
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hSmooth j
    let fJ := AdjointTensorChartReadout.localReadout E J g a bF Tj
    have hSmoothJ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hSmooth j
    have hCJ : ContinuousOn (fun z => ‖fJ z‖) L :=
      ((AdjointTensorChartReadout.localReadout_smooth E J g a bF Tj hSmoothJ).continuousOn.mono hLU).norm
    obtain ⟨B,hB⟩ := hL.bddAbove_image hCJ
    have hn (q : P) (hq : q ∈ H) : ‖F j q‖ ≤ B := by
      obtain ⟨z,hz,rfl⟩ := hq
      have hReadNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b Tj z (hLU hz)
      have hEq := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g Dref.val b (fun _ => 1) T j (c.symm z) (Tj (c.symm z))
          (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hSmooth j (c.symm z)).symm
      change F j (c.symm z) = _ at hEq
      simp only [one_smul] at hEq
      rw [hEq, ← hReadNorm]
      exact hB ⟨z,hz,rfl⟩
    have hJres : MemLp (F j) 2 (μ.restrict H) :=
      MemLp.of_bound hj.aestronglyMeasurable B (by
        filter_upwards [ae_restrict_mem hH.measurableSet] with q hq using hn q hq)
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset hj.aestronglyMeasurable hSuppJet]
    exact memLp_iff.mp hJres
  run_tac liftM (recordBoundary "SAME_MEASURED_CFC_JETS_FINITE_ON_COMPACT_REGULAR_SUPPORT")
  let core0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0 :=
    ⟨⟨T,hSmooth,fun j => hJ j.val⟩,hOrb⟩
  let core2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2 :=
    ⟨⟨T,hSmooth,fun j => hJ j.val⟩,hOrb⟩
  exact ⟨core0,core2,rfl,rfl⟩

run_cmd recordBoundary "EXACT_TWO_CORES_RETAIN_SAME_RESTORED_SCALAR"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
