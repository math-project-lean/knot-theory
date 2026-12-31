import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore

universe u

open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113 Module

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1468:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_68db9aeb8bb9_B1468_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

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

private abbrev E4 := Model 4
private abbrev Dir := Fin 4
private abbrev direction (i : Dir) : E4 := EuclideanSpace.single i 1

private abbrev d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (direction i)

private def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List Dir) (f : E4 → F) : E4 → F := word.foldr d1 f

private theorem d1_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (i : Dir) :
    EqOn (d1 i f) (d1 i g) U := by
  intro x hx
  have hm : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have he : f =ᶠ[𝓝 x] g := hm.mono hfg
  exact congrArg (fun p : E4 →L[ℝ] F => p (direction i)) he.fderiv_eq

private theorem jet_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (w : List Dir) :
    EqOn (jet w f) (jet w g) U := by
  induction w with
  | nil => exact hfg
  | cons i w ih => exact d1_eqOn hU ih i

private theorem shorter_norm_sum {m k : ℕ} (h : m ≤ k) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ j : Fin (m+1), f j.val) ≤ ∑ j : Fin (k+1), f j.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ _ => hf j)

private theorem compact_slot_mem {F : Type*} [NormedAddCommGroup F]
    {Q U : Set E4} (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : E4 → F} (hf : ContinuousOn f U) :
    MemLp f 2 ((volume : Measure E4).restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hf.mono hQU)
  let : IsFiniteMeasure ((volume : Measure E4).restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure E4))))
  exact MemLp.of_bound ((hf.mono hQU).aestronglyMeasurable hQ.measurableSet) M
    ((ae_restrict_mem (μ := (volume : Measure E4)) hQ.measurableSet).mono hM)

private theorem norm_le_of_ae_slot_sum {A F : Type*} [NormedAddCommGroup F]
    [Fintype A] [DecidableEq A] {G : A → Type*} [∀ i, NormedAddCommGroup (G i)]
    {μ ν : Measure E4} (hμν : μ ≤ ν) (v : Lp F 2 μ)
    (slots : ∀ i, Lp (G i) 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂μ, ‖v z‖ ≤ C * ∑ i, ‖slots i z‖) :
    ‖v‖ ≤ C * ∑ i, ‖slots i‖ := by
  let total : E4 → ℝ := fun z => ∑ i, ‖slots i z‖
  have hNorm (z : E4) : ‖total z‖ = ∑ i, ‖slots i z‖ :=
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hSum : eLpNorm total 2 μ ≤ ENNReal.ofReal (∑ i, ‖slots i‖) := by
    have hEq : (∑ i, fun z => ‖slots i z‖) = total :=
      funext fun z => Finset.sum_apply z _ _
    rw [← hEq]
    calc
      _ ≤ ∑ i, eLpNorm (fun z => ‖slots i z‖) 2 μ :=
        eLpNorm_sum_le (s := Finset.univ) (by norm_num : (1 : ENNReal) ≤ 2)
      _ ≤ ∑ i, ENNReal.ofReal ‖slots i‖ := by
        apply Finset.sum_le_sum
        intro i _
        refine (eLpNorm_mono_measure _ hμν).trans_eq ?_
        rw [eLpNorm_norm _ (Lp.memLp (slots i)).aestronglyMeasurable,
          ← Lp.enorm_def, ← ofReal_norm]
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm
  have hPoint : ∀ᵐ z ∂μ, ‖v z‖ ≤ C * ‖total z‖ :=
    h.mono fun z hz => by rw [hNorm]; exact hz
  have hBound : eLpNorm (fun z => v z) 2 μ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∑ i, ‖slots i‖) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.memLp v).aestronglyMeasurable hPoint 2).trans
      (mul_le_mul' le_rfl hSum)
  have hFin : ENNReal.ofReal C * ENNReal.ofReal (∑ i, ‖slots i‖) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hReal := ENNReal.toReal_mono hFin hBound
  rw [← Lp.norm_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hReal
  exact hReal

run_cmd recordBoundary "QUANTITATIVE_JET_NORM_AND_OPEN_ZERO_GERM"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_regular_smooth_compact_scalar_function_returns_every_original_native_core_with_a_bound :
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
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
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
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (f : V → W0) x => fderiv ℝ f x (d i);
    let ordered := fun (word : List (Fin 4)) (f : V → W0) => word.foldr δ f;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let flat := (volume : Measure V).restrict Q;
      let Phys := c.symm '' Q;
      ∀ k : ℕ,
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
        let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
        ∃ D > (0 : ℝ),
          ∀ f : V → W0, ContDiff ℝ ∞ f → tsupport f ⊆ Q →
            let fromLocal := fun q : P =>
              @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
                (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
            ∀ jets : List (Fin 4) → Lp W0 2 flat,
              (∀ word, word.length ≤ k → (fun z : V => jets word z) =ᵐ[flat] ordered word f) →
              ∃ x : Core,
                (∀ q v, x.val.val q v = fromLocal q) ∧ Set.EqOn (read0 x.val.val) f U ∧
                (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ Phys → (coreJet x).ofLp j q = 0) ∧
                (∀ j : Fin (k+1),
                  ‖(coreJet x).ofLp j‖ ≤ D *
                    ∑ r : Fin (k+1), ∑ i : Fin r.val → Fin 4, ‖jets (List.ofFn i)‖) ∧
                (fun q : P => (coreJet x).ofLp 0 q) =ᵐ[μ]
                  (fun q => CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
                    ad g q ASDDomains.coefficientBasis (x.val.val q)) := by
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
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed hGeom hAdj hTan
    a V c tr U I0 W0 bF decode read0 d δ ordered Q hQ hQU flat Phys k Core coreJet
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hQt : Q ⊆ c.target := hQU.trans inter_subset_left
  have hPre : c.source ∩ c ⁻¹' Q = Phys := by
    ext q
    constructor
    · rintro ⟨hq,hz⟩
      exact ⟨c q,hz,c.left_inv hq⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨c.map_target (hQt hz),by change c (c.symm z) ∈ Q; rwa [c.right_inv (hQt hz)]⟩
  let ρ := AdjointCoordinateDensity.density G g a
  let dens := flat.withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨hCompact,hMap,_lo,_hi,_hlo,_hhi,_hDensity,_hLo,hHi,allReads⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  have hPhys : IsCompact Phys := hPre ▸ hCompact
  have hPhysMeas : MeasurableSet Phys := hPhys.measurableSet
  have hMapOn : Measure.map c (μ.restrict Phys) = dens := hPre ▸ hMap
  have hChart : AEMeasurable c (μ.restrict Phys) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ (hPre ▸ (Set.inter_subset_left : c.source ∩ c ⁻¹' Q ⊆ c.source)))
  have hDens : dens ≪ flat := Measure.absolutelyContinuous_of_le_smul hHi
  have hPush {p : V → Prop} (hp : ∀ᵐ z ∂flat, p z) :
      ∀ᵐ q ∂μ, q ∈ Phys → p (c q) := by
    apply (ae_restrict_iff' hPhysMeas).mp
    exact ae_of_ae_map hChart (hMapOn.symm ▸ hp.filter_mono hDens.ae_le)
  let JRank := fun n => CovariantSobolev.tensorRank 0 n
  let Ix := fun n => TensorHSReadout.Index 4 ASDDomains.coefficientDimension n
  let W := fun n => EuclideanSpace ℝ (Ix n)
  have hExtExists (j : Fin (k+1)) :
      ∃ C > (0 : ℝ), ∃ Ext : Lp (W (JRank j.val)) 2 flat →L[ℝ] Lp (W (JRank j.val)) 2 μ,
        (∀ F, (fun q : P => Ext F q) =ᵐ[μ] Phys.indicator (fun q => F (c q))) ∧
        ∀ F, ‖Ext F‖ ≤ C * ‖F‖ := by
    obtain ⟨_Cr,_hCr,C,hC,_R,Ext,_hR,hExt,_hNormR,hNormE,_⟩ :=
      allReads (Ix (JRank j.val))
    refine ⟨C,hC,Ext,?_,hNormE⟩
    intro F
    rw [← hPre]
    exact hExt F
  choose B hB Ext hExt hExtBound using hExtExists
  let op (n : ℕ) := AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF n
  let cov (f : V → W0) (n : ℕ) :=
    Nat.rec (motive := fun r => V → W (JRank r)) f (fun r prev => op (JRank r) prev) n
  have hCoeffExists (n : ℕ) :=
    OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations
      S hGeom S.reference Dref a n
  choose coeff _hCoeffSmooth hExpand hNative hCompactBound using hCoeffExists
  have hCapExists (j : Fin (k+1)) := hCompactBound j.val Q hQ hQU
  choose M hM hCap using hCapExists
  let bound := 1 + ∑ j : Fin (k+1), M j
  let measureBound := 1 + ∑ j : Fin (k+1), B j
  have hb : 0 < bound := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => (hM j).le))
  have hmb : 0 < measureBound := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => (hB j).le))
  have hCoeffLe (j : Fin (k+1)) : M j ≤ bound :=
    (Finset.single_le_sum (fun i _ => (hM i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hExtLe (j : Fin (k+1)) : B j ≤ measureBound :=
    (Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  let D := measureBound * bound
  refine ⟨D,mul_pos hmb hb,?_⟩
  intro f hf hfQ fromLocal jets hJets
  obtain ⟨T,hT,hSmooth,hRead,_hCT,hSupport,hCores⟩ :=
    OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
      S hGeom a Q hQ hQU f hf hfQ
  obtain ⟨x₀,_x₂,hx₀,_hx₂⟩ := hCores hAdj hTan
  have hOrb := x₀.property
  change ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 x₀.val.val at hOrb
  rw [hx₀] at hOrb
  have hSupp : closure {q : P | ∃ v, T q v ≠ 0} ⊆ Phys :=
    hSupport.trans (Set.image_mono hfQ)
  have hTzero (q : P) (hq : q ∈ Physᶜ) : T q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change T q v = 0
    by_contra hv
    exact hq (hSupp (subset_closure ⟨v,hv⟩))
  let b := ASDDomains.coefficientBasis
  let native (n : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T n
  have hNativeZero (n : ℕ) (q : P) (hq : q ∉ Phys) : native n q = 0 :=
    weighted_jets_zero_on_open g Dref.val b T hPhys.isClosed.isOpen_compl hTzero n q hq
  let Tj (n : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hSmooth n
  let fslot (j : Fin (k+1)) : V → W (JRank j.val) :=
    AdjointTensorChartReadout.localReadout E J g a bF (Tj j.val)
  have hSlotSmooth (j : Fin (k+1)) : ContDiffOn ℝ ∞ (fslot j) U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a bF (Tj j.val)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hSmooth j.val)
  have hSlotMem (j : Fin (k+1)) : MemLp (fslot j) 2 flat :=
    compact_slot_mem hQ hQU (hSlotSmooth j).continuousOn
  let chart (j : Fin (k+1)) : Lp (W (JRank j.val)) 2 flat := (hSlotMem j).toLp _
  have hChartAE (j : Fin (k+1)) : (fun z : V => chart j z) =ᵐ[flat] fslot j :=
    (hSlotMem j).coeFn_toLp
  have hJetValue (n : ℕ) (q : P) : native n q =
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (Tj n q) := by
    have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val b
      (fun _ => 1) T n q (Tj n q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hSmooth n q).symm
    simpa only [one_smul] using h
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_SCALAR_AND_ALL_ORIGINAL_NATIVE_SLOTS")

  let ind := Σ r : Fin (k+1), Fin r.val → Fin 4
  let input (i : ind) := jets (List.ofFn i.2)
  let mass (z : V) (r : ℕ) := ∑ i : Fin r → Fin 4, ‖ordered (List.ofFn i) f z‖
  have hMass (z : V) (n : ℕ) : 0 ≤ mass z n :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hOrd (word : List Dir) : EqOn (ordered word (read0 T)) (ordered word f) U :=
    jet_eqOn hU hRead word
  have hLocalBound (j : Fin (k+1)) (z : V) (hz : z ∈ Q) :
      ‖fslot j z‖ ≤ bound * ∑ r : Fin (k+1), mass z r.val := by
    have hzU := hQU hz
    have hSmoothRead := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hSmooth
    have hCov : fslot j z = cov (read0 T) j.val z := (hNative j.val T hSmooth z hzU).symm
    have hExp : cov (read0 T) j.val z =
        ∑ r : Fin (j.val+1), ∑ i : Fin r.val → Fin 4,
          coeff j.val r i z (ordered (List.ofFn i) (read0 T) z) := by
      simpa only [cov,JRank,W,Ix,op,ordered,δ,d,EuclideanSpace.basisFun_apply] using
        hExpand j.val (read0 T) hSmoothRead z hzU
    rw [hCov,hExp]
    simp_rw [fun word => hOrd word hzU]
    have hx : ‖∑ r : Fin (j.val+1), ∑ i : Fin r.val → Fin 4,
          coeff j.val r i z (ordered (List.ofFn i) f z)‖ ≤
        M j * ∑ r : Fin (j.val+1), mass z r.val :=
      hCap j (fun r i => ordered (List.ofFn i) f z) z hz
    exact hx.trans (mul_le_mul (hCoeffLe j)
      (shorter_norm_sum (Nat.le_of_lt_succ j.isLt) (mass z) (hMass z))
      (Finset.sum_nonneg (fun r _ => hMass z r.val)) hb.le)
  have hAllInput : ∀ᵐ z ∂flat, ∀ i : ind, input i z = ordered (List.ofFn i.2) f z := by
    refine ae_all_iff.mpr (fun i => hJets (List.ofFn i.2) ?_)
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ i.1.isLt
  have hChartNorm (j : Fin (k+1)) :
      ‖chart j‖ ≤ bound * ∑ r : Fin (k+1), ∑ i : Fin r.val → Fin 4, ‖jets (List.ofFn i)‖ := by
    have hp : ∀ᵐ z ∂flat, ‖chart j z‖ ≤ bound * ∑ i : ind, ‖input i z‖ := by
      filter_upwards [hChartAE j,hAllInput,ae_restrict_mem (μ := volume) hQ.measurableSet] with z hL hF hz
      rw [hL]
      refine (hLocalBound j z hz).trans_eq ?_
      apply congrArg (bound * ·)
      change (∑ r : Fin (k+1), mass z r.val) =
        ∑ i : (Σ r : Fin (k+1), Fin r.val → Fin 4), ‖input i z‖
      rw [Fintype.sum_sigma]
      dsimp only [mass]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_congr rfl (fun i _ => congrArg norm (hF ⟨r,i⟩).symm)
    have h := norm_le_of_ae_slot_sum (μ := flat) (ν := flat) le_rfl (chart j) input hb.le hp
    change ‖chart j‖ ≤ bound * ∑ i : (Σ r : Fin (k+1), Fin r.val → Fin 4), ‖input i‖ at h
    rw [Fintype.sum_sigma] at h
    exact h

  let physSlot (j : Fin (k+1)) := Ext j (chart j)
  have hSameNorm (j : Fin (k+1)) :
      ∀ᵐ q ∂μ, ‖native j.val q‖ = ‖physSlot j q‖ := by
    filter_upwards [hExt j (chart j),hPush (hChartAE j)] with q hE hQchart
    change ‖native j.val q‖ = ‖Ext j (chart j) q‖
    by_cases hq : q ∈ Phys
    · rw [hE,Set.indicator_of_mem hq,hQchart hq]
      have hq' : q ∈ c.source ∩ c ⁻¹' Q := hPre.symm ▸ hq
      have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC
        E J g a bF b (Tj j.val) (c q) (hQU hq'.2)
      change ‖fslot j (c q)‖ =
        ‖CFCMetricReadout.originalTensorReadout (V := Adj) ad g (c.symm (c q)) b
          (Tj j.val (c.symm (c q)))‖ at hn
      rw [c.left_inv hq'.1,← hJetValue] at hn
      exact hn.symm
    · rw [hNativeZero j.val q hq,hE,Set.indicator_of_notMem hq]
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_L2_SLOTS_HAVE_THE_SAME_QUANTITATIVE_NORM")

  have hMeas :=
    OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 T hSmooth (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
  have hMem (j : Fin (k+1)) : MemLp (native j.val) 2 μ := by
    letI : MeasurableSpace (W (JRank j.val)) := borel _
    letI : BorelSpace (W (JRank j.val)) := ⟨rfl⟩
    have hm : Measurable (native j.val) := hMeas j.val
    have hf : AEStronglyMeasurable (native j.val) μ := hm.aestronglyMeasurable
    exact (Lp.memLp (physSlot j)).congr_norm hf
      ((hSameNorm j).mono fun _ h => h.symm)
  let x : Core := ⟨⟨T,hSmooth,hMem⟩,hOrb⟩
  have hCoreAE (j : Fin (k+1)) : (fun q : P => (coreJet x).ofLp j q) =ᵐ[μ] native j.val :=
    (hMem j).coeFn_toLp
  refine ⟨x,hT,hRead,?_,?_,?_⟩
  · intro j
    filter_upwards [hCoreAE j] with q hEq hq
    exact hEq.trans (hNativeZero j.val q hq)
  · intro j
    have hEq : ‖(coreJet x).ofLp j‖ = ‖physSlot j‖ := by
      have hEqNorm : ∀ᵐ q ∂μ, ‖(coreJet x).ofLp j q‖ = ‖physSlot j q‖ := by
        filter_upwards [hCoreAE j,hSameNorm j] with q hc hn
        exact (congrArg (fun v : W (JRank j.val) => ‖v‖) hc).trans hn
      rw [Lp.norm_def,Lp.norm_def]
      apply congrArg ENNReal.toReal
      exact eLpNorm_congr_norm_ae
        (Lp.memLp ((coreJet x).ofLp j)).aestronglyMeasurable
        (Lp.memLp (physSlot j)).aestronglyMeasurable hEqNorm
    rw [hEq]
    calc
      ‖physSlot j‖ ≤ B j * ‖chart j‖ := hExtBound j _
      _ ≤ measureBound * (bound * ∑ r : Fin (k+1), ∑ i : Fin r.val → Fin 4, ‖jets (List.ofFn i)‖) :=
        mul_le_mul (hExtLe j) (hChartNorm j) (norm_nonneg _) hmb.le
      _ = _ := (mul_assoc _ _ _).symm
  · refine (hCoreAE 0).trans (.of_forall ?_)
    intro q
    change native 0 q = _
    rw [hJetValue]
    dsimp only [Tj]
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_regular_smooth_compact_scalar_function_returns_every_original_native_core_with_a_bound

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
