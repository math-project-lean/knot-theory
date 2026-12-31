import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1502:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8c7be838aff1_B1502_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open private ae_eq_of_forall_test_pairing_eq
  from KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
open private matrixLift matrixLift_apply matrixLift_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet

private abbrev E4 := Model 4
private abbrev Dir := Fin 4
private abbrev direction (i : Dir) : E4 := EuclideanSpace.single i (1 : ℝ)
private def d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (f : E4 → F) (z : E4) := fderiv ℝ f z (direction i)

private theorem d1_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (i : Dir) :
    ContDiffOn ℝ ∞ (d1 i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem local_product_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : Set E4} (hU : IsOpen U) {f v : E4 → F}
    (hf : ContinuousOn f U) (hv : Continuous v) (hK : HasCompactSupport v)
    (hs : tsupport v ⊆ U) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume : Measure E4) := by
  let b (x : E4) := inner ℝ (f x) (v x)
  have hb : ContinuousOn b U := hf.inner hv.continuousOn
  have hSupp : tsupport b ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport v)
    intro x hx
    by_contra hn
    apply hx
    simp [b,image_eq_zero_of_notMem_tsupport hn]
  have hbC : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hb x hx).continuousAt (hU.mem_nhds hx)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
      simp [b,image_eq_zero_of_notMem_tsupport hy]
  exact hbC.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport b) hSupp)

private theorem local_weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set E4} (hU : IsOpen U) (hWU : W ⊆ U) {f v : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ W) (i : Dir) :
    (∫ x in W, inner ℝ (d1 i f x) (v x)) = -(∫ x in W, inner ℝ (f x) (d1 i v x)) := by
  have hδ := tsupport_fderiv_apply_subset (f := v) ℝ (direction i)
  have hInt := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (v := direction i) (B := innerSL ℝ)
    (local_product_integrable hU (d1_on hU hf i).continuousOn hv.continuous hc (hs.trans hWU))
    (local_product_integrable hU hf.continuousOn
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (direction i))
      (hδ.trans (hs.trans hWU)))
    (local_product_integrable hU hf.continuousOn hv.continuous hc (hs.trans hWU))
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hWU (hs hx)))).differentiableAt (by simp))
    (fun x _ => hv.differentiable (by simp) x)
  have hL : (∫ x in W, inner ℝ (d1 i f x) (v x)) = ∫ x, inner ℝ (d1 i f x) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),inner_zero_right]
  have hR : (∫ x in W, inner ℝ (f x) (d1 i v x)) = ∫ x, inner ℝ (f x) (d1 i v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change inner ℝ (f x) (fderiv ℝ v x (direction i)) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hδ h))),inner_zero_right]
  rw [hL,hR, ← neg_neg (∫ x, inner ℝ (d1 i f x) (v x))]
  exact congrArg Neg.neg hInt.symm

private theorem pair_continuous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure E4} {v : E4 → F} (hv : MemLp v 2 μ) :
    Continuous (fun a : Lp F 2 μ => ∫ x, inner ℝ (a x) (v x) ∂μ) := by
  have hE (a : Lp F 2 μ) : (∫ x, inner ℝ (a x) (v x) ∂μ) = inner ℝ a (hv.toLp v) := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun x hx => congrArg (fun p => inner ℝ (a x) p) hx)
  simpa only [hE,id_eq] using (continuous_id.inner continuous_const :
    Continuous (fun a : Lp F 2 μ => inner ℝ a (hv.toLp v)))

private theorem compact_slot_mem {F : Type*} [NormedAddCommGroup F]
    {Q U : Set E4} (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : E4 → F} (hf : ContinuousOn f U) :
    MemLp f 2 ((volume : Measure E4).restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hf.mono hQU)
  let : IsFiniteMeasure ((volume : Measure E4).restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure E4))))
  exact MemLp.of_bound ((hf.mono hQU).aestronglyMeasurable hQ.measurableSet) M
    ((ae_restrict_mem (μ := (volume : Measure E4)) hQ.measurableSet).mono hM)



private def adjointCLM {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] :
    (A →L[ℝ] B) →L[ℝ] (B →L[ℝ] A) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := A) (F := B)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem adjoint_test {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {U : Set E4} (hU : IsOpen U) {M : E4 → A →L[ℝ] B} (hM : ContDiffOn ℝ ∞ M U)
    {ψ : E4 → B} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hS : tsupport ψ ⊆ U) :
    let τ := fun z => (M z).adjoint (ψ z)
    ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ tsupport ψ := by
  intro τ
  have hτ : ContDiffOn ℝ ∞ τ U :=
    ((adjointCLM (A := A) (B := B)).contDiff.comp_contDiffOn hM).clm_apply hψ.contDiffOn
  have hSupp : tsupport τ ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hn
    apply hz
    change (M z).adjoint (ψ z) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hK.of_isClosed_subset (isClosed_tsupport τ) hSupp, hSupp⟩
  intro z
  by_cases hz : z ∈ U
  · exact (hτ z hz).contDiffAt (hU.mem_nhds hz)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds (fun hzS => hz (hS hzS))] with y hy
    change (M y).adjoint (ψ y) = (0 : A)
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]

private def coordinateOperator {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : Dir → E4 → A →L[ℝ] B) (Z : E4 → A →L[ℝ] B) (f : E4 → A) (z : E4) : B :=
  (∑ i, M i z (d1 i f z)) + Z z (f z)

private theorem compact_adjoint_pairing
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {U O : Set E4} (hU : IsOpen U) (hOU : O ⊆ U)
    (M : Dir → E4 → A →L[ℝ] B) (Z : E4 → A →L[ℝ] B)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U) (hZ : ContDiffOn ℝ ∞ Z U)
    (ψ : E4 → B) (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hS : tsupport ψ ⊆ O) :
    ∃ τ : E4 → A, MemLp τ 2 ((volume : Measure E4).restrict O) ∧
      ∀ f : E4 → A, ContDiffOn ℝ ∞ f U →
        (∫ z in O, inner ℝ (coordinateOperator M Z f z) (ψ z)) =
          ∫ z in O, inner ℝ (f z) (τ z) := by
  let μ := (volume : Measure E4).restrict O
  let ψi (i : Dir) (z : E4) := (M i z).adjoint (ψ z)
  let ψ0 (z : E4) := (Z z).adjoint (ψ z)
  have hi (i : Dir) := adjoint_test hU (hM i) hψ hK (hS.trans hOU)
  have h0 := adjoint_test hU hZ hψ hK (hS.trans hOU)
  let τ (z : E4) := ψ0 z - ∑ i : Dir, d1 i (ψi i) z
  have hDerC (i : Dir) : Continuous (d1 i (ψi i)) :=
    ((hi i).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerK (i : Dir) : HasCompactSupport (d1 i (ψi i)) :=
    (hi i).2.1.fderiv_apply ℝ (direction i)
  have hDerS (i : Dir) : tsupport (d1 i (ψi i)) ⊆ O :=
    (tsupport_fderiv_apply_subset (f := ψi i) ℝ (direction i)).trans ((hi i).2.2.trans hS)
  have hMem0 : MemLp ψ0 2 μ := h0.1.continuous.memLp_of_hasCompactSupport h0.2.1
  have hMemD (i : Dir) : MemLp (d1 i (ψi i)) 2 μ :=
    (hDerC i).memLp_of_hasCompactSupport (hDerK i)
  have hMemSum : MemLp (fun z => ∑ i : Dir, d1 i (ψi i) z) 2 μ := by
    exact memLp_finsetSum Finset.univ (fun i _ => hMemD i)
  refine ⟨τ,hMem0.sub hMemSum,?_⟩
  intro f hf
  have hIntL (i : Dir) : Integrable (fun z => inner ℝ (d1 i f z) (ψi i z)) μ :=
    (local_product_integrable hU (d1_on hU hf i).continuousOn (hi i).1.continuous
      (hi i).2.1 ((hi i).2.2.trans (hS.trans hOU))).mono_measure Measure.restrict_le_self
  have hIntR (i : Dir) : Integrable (fun z => inner ℝ (f z) (d1 i (ψi i) z)) μ :=
    (local_product_integrable hU hf.continuousOn (hDerC i) (hDerK i)
      ((hDerS i).trans hOU)).mono_measure Measure.restrict_le_self
  have hInt0 : Integrable (fun z => inner ℝ (f z) (ψ0 z)) μ :=
    (local_product_integrable hU hf.continuousOn h0.1.continuous
      h0.2.1 (h0.2.2.trans (hS.trans hOU))).mono_measure Measure.restrict_le_self
  have hWeak (i : Dir) :
      (∫ z, inner ℝ (d1 i f z) (ψi i z) ∂μ) = -(∫ z, inner ℝ (f z) (d1 i (ψi i) z) ∂μ) :=
    local_weak hU hOU hf (hi i).1 (hi i).2.1 ((hi i).2.2.trans hS) i
  calc
    _ = ∫ z, (∑ i, inner ℝ (d1 i f z) (ψi i z)) + inner ℝ (f z) (ψ0 z) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [coordinateOperator, inner_add_left, sum_inner, ψi, ψ0,
          ContinuousLinearMap.adjoint_inner_right]
    _ = (∑ i, ∫ z, inner ℝ (d1 i f z) (ψi i z) ∂μ) + ∫ z, inner ℝ (f z) (ψ0 z) ∂μ := by
      rw [integral_add (integrable_finsetSum _ fun i _ => hIntL i) hInt0,
        integral_finsetSum _ fun i _ => hIntL i]
    _ = (∫ z, inner ℝ (f z) (ψ0 z) ∂μ) - ∑ i, ∫ z, inner ℝ (f z) (d1 i (ψi i) z) ∂μ := by
      simp only [hWeak, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => hIntR i),
        ← integral_sub hInt0 (integrable_finsetSum _ fun i _ => hIntR i)]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [τ, inner_sub_right, inner_sum]

run_cmd recordBoundary "ACTUAL_SMOOTH_MATRIX_OPERATOR_HAS_COMPACT_ADJOINT_TESTS"

private theorem norm_difference_relation_limit {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure E4} {x : ℕ → Lp A 2 μ} {x₀ : Lp A 2 μ}
    {y : ℕ → Lp B 2 μ} {y₀ : Lp B 2 μ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (a : E4 → A) (b : E4 → B)
    (h : ∀ n, ∀ᵐ z ∂μ, ‖x n z - a z‖ = ‖y n z - b z‖) :
    ∀ᵐ z ∂μ, ‖x₀ z - a z‖ = ‖y₀ z - b z‖ := by
  obtain ⟨i,hi,hI⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨j,hj,hJ⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hI,hJ,ae_all_iff.mpr h] with z hA hB hab
  have hL : Tendsto (fun n => ‖x (i (j n)) z - a z‖) atTop (𝓝 ‖x₀ z - a z‖) :=
    ((hA.comp hj.tendsto_atTop).sub tendsto_const_nhds).norm
  have hR : Tendsto (fun n => ‖y (i (j n)) z - b z‖) atTop (𝓝 ‖y₀ z - b z‖) :=
    (hB.sub tendsto_const_nhds).norm
  exact tendsto_nhds_unique hL (hR.congr (fun n => (hab (i (j n))).symm))

run_cmd recordBoundary "DIFFERENCE_NORMS_PASS_TO_THE_SAME_MEASURED_LIMITS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_smooth_representative_identifies_the_original_first_covariant_jet_in_the_completion :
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
  let μ := S.measure;
  S.GeometryConditions →
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let b := ASDDomains.coefficientBasis;
    ∀ (degree k : ℕ) (hk : 1 ≤ k),
      let Jet := ASDDomains.JetSpace μ degree k;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref degree k;
      ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
        ∀ (x : X) (a : ASDAdjoint.CovariantTensor E degree),
          CovariantSobolev.SmoothTensor ad a →
          let coeff := fun j : ℕ => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a j;
          (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] coeff 0 →
            ∀ i : Fin 2, let slot : Fin (k+1) := ⟨i.val,by omega⟩;
              (fun q : P => x.val.ofLp slot q) =ᵐ[μ] coeff i.val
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
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro μ hGeom E J g Aref Dref ad b degree k hk Jet Native X hX x a ha coeff hZero
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref degree k
  let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref Dref degree k
  let embed : Core → Jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref degree k
  let rank := CovariantSobolev.tensorRank degree
  let slot (i : Fin 2) : Fin (k+1) := ⟨i.val,by omega⟩
  let r := ASDDomains.coefficientDimension
  let I (j : ℕ) := TensorHSReadout.Index 4 r (rank j)
  let W (j : ℕ) := EuclideanSpace ℝ (I j)
  let bF := stdOrthonormalBasis ℝ ad
  let Tslot (T : ASDAdjoint.CovariantTensor E degree)
      (hT : CovariantSobolev.SmoothTensor ad T) (i : Fin 2) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT i.val
  let physical (T : ASDAdjoint.CovariantTensor E degree) (i : Fin 2) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T i.val
  let xSob : Sob := ⟨x.val, by
    change x.val ∈ Native
    rw [← hX]
    exact x.property⟩
  have hx : x.val ∈ closure (range embed) := xSob.property
  obtain ⟨v,hv,hvLim⟩ := mem_closure_iff_seq_limit.mp hx
  choose s hs using hv
  let sSob (n : ℕ) : Sob := ASDDomains.ofCore E J S.atlas g μ Aref Dref degree k (s n)
  have hsRep (n : ℕ) : (sSob n).val = v n := hs n
  have hSob : Tendsto sSob atTop (𝓝 xSob) :=
    tendsto_subtype_rng.mpr (hvLim.congr (fun n => (hsRep n).symm))
  have hCorePhysical (n : ℕ) (i : Fin 2) :
      (fun q : P => (sSob n).val.ofLp (slot i) q) =ᵐ[μ] physical (s n).val.val i :=
    ((s n).val.property.2 (slot i)).coeFn_toLp
  have hZero' : (fun q : P => xSob.val.ofLp (slot 0) q) =ᵐ[μ] physical a 0 := hZero
  have hLocal (p : P) : ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
      (fun q : P => xSob.val.ofLp (slot 1) q) =ᵐ[μ.restrict V] physical a 1 := by
    let c := extChartAt (𝓡 4) p
    let U := AdjointTensorChartReadout.chartDomain E J p
    have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J p
    have hUt : U ⊆ c.target := inter_subset_left
    have hCp : c p ∈ U := by
      have hp := mem_extChartAt_source (I := 𝓡 4) p
      change c p ∈ c.target ∧ c.symm (c p) ∈ (trivializationAt ad (ASDAdjoint.Fiber E) p).baseSet
      exact ⟨c.map_source hp, by rw [c.left_inv hp]; exact FiberBundle.mem_baseSet_trivializationAt' p⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hCp)
    let O := Metric.ball (c p) (ε/2)
    let Q := Metric.closedBall (c p) (ε/2)
    have hO : IsOpen O := Metric.isOpen_ball
    have hQ : IsCompact Q := isCompact_closedBall _ _
    have hOQ : O ⊆ Q := Metric.ball_subset_closedBall
    have hQU : Q ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hOU : O ⊆ U := hOQ.trans hQU
    have hQt := hQU.trans hUt
    let V : Set P := c.source ∩ c ⁻¹' O
    have hV : IsOpen V := (continuousOn_extChartAt (I := 𝓡 4) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) hO
    have hpV : p ∈ V := ⟨mem_extChartAt_source p, Metric.mem_ball_self (half_pos hε)⟩
    refine ⟨V,hV,hpV,?_⟩
    obtain ⟨hPhys,hMap,lo,hi,hlo,_,_,hLo,hHi,allReads⟩ :=
      OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
        S hGeom p Q hQ hQt
    let mQ : Measure E4 := (volume : Measure E4).restrict Q
    let flat : Measure E4 := (volume : Measure E4).restrict O
    let ρ := AdjointCoordinateDensity.density G g p
    let dens := mQ.withDensity (fun z => ENNReal.ofReal (ρ z))
    let mU := LocalWeightedMatrixIBP.localWeightedVolume U ρ
    let Phys : Set P := c.source ∩ c ⁻¹' Q
    let mP := μ.restrict Phys
    have hPush : Measure.map c mP = dens := hMap
    have hChart : AEMeasurable c mP :=
      (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) p μ).mono_measure
        (Measure.restrict_mono_set μ inter_subset_left)
    have hFlatQ : flat ≤ mQ := Measure.restrict_mono_set _ hOQ
    have hl : ENNReal.ofReal lo ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
    let C := (ENNReal.ofReal lo)⁻¹
    have hC : C ≠ ⊤ := ENNReal.inv_ne_top.mpr hl
    have hReverse : mQ ≤ C • dens := calc
      _ = C • (ENNReal.ofReal lo • mQ) := by
        rw [smul_smul,ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top,one_smul]
      _ ≤ _ := smul_le_smul_left _ hLo
    have hDensRestrict : mU.restrict Q = dens := by
      change (((volume : Measure E4).restrict U).withDensity
        (fun z => ENNReal.ofReal (ρ z))).restrict Q = _
      rw [restrict_withDensity hQ.measurableSet, Measure.restrict_restrict hQ.measurableSet,
        Set.inter_eq_left.mpr hQU]
    have hDensLe : dens ≤ mU := hDensRestrict ▸ Measure.restrict_le_self
    have hFlatU : flat ≤ C • mU :=
      (hFlatQ.trans hReverse).trans (smul_le_smul_left _ hDensLe)
    have hBackHaar : AEMeasurable c.symm mQ :=
      aemeasurable_restrict_of_measurable_subtype hQ.measurableSet
        ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono hQt).domRestrict.measurable
    have hBackDens : AEMeasurable c.symm dens :=
      hBackHaar.mono_ac (Measure.absolutelyContinuous_of_le_smul hHi)
    have hLeft (q : P) (hq : q ∈ Phys) : c.symm (c q) = q := c.left_inv hq.1
    have hInvMap : Measure.map c.symm dens = mP := calc
      _ = Measure.map c.symm (Measure.map c mP) := congrArg (Measure.map c.symm) hPush.symm
      _ = Measure.map (c.symm ∘ c) mP :=
        (show AEMeasurable c.symm (Measure.map c mP) from hPush.symm ▸ hBackDens).map_map_of_aemeasurable hChart
      _ = mP := (Measure.map_congr (ae_restrict_of_forall_mem hPhys.measurableSet hLeft)).trans Measure.map_id
    have hPull {f : P → Prop} (h : ∀ᵐ q ∂μ, f q) : ∀ᵐ z ∂flat, f (c.symm z) := by
      have hP : ∀ᵐ q ∂mP, f q := h.filter_mono (ae_mono Measure.restrict_le_self)
      have hD : ∀ᵐ z ∂dens, f (c.symm z) := ae_of_ae_map hBackDens (hInvMap.symm ▸ hP)
      exact hD.filter_mono ((ae_mono hFlatQ).trans
        (Measure.absolutelyContinuous_of_le_smul hReverse).ae_le)
    have hReadExists (i : Fin 2) :
        ∃ R : Lp (W i.val) 2 μ →L[ℝ] Lp (W i.val) 2 mQ,
          ∀ u, (fun z : E4 => R u z) =ᵐ[mQ] fun z => u (c.symm z) := by
      obtain ⟨_,_,_,_,R,_,hR,_⟩ := allReads (I i.val)
      exact ⟨R,hR⟩
    choose read hRead using hReadExists
    let restrictH (i : Fin 2) : Lp (W i.val) 2 mQ →L[ℝ] Lp (W i.val) 2 flat :=
      Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp) (by simpa only [one_smul] using hFlatQ)
    let physRead (i : Fin 2) (y : Sob) := restrictH i (read i (y.val.ofLp (slot i)))
    let localUncut (i : Fin 2) := AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ
      Aref Dref degree k hGeom.volume r bF p (slot i)
    let restrictU (i : Fin 2) : Lp (W i.val) 2 mU →L[ℝ] Lp (W i.val) 2 flat :=
      Lp.LpToLpOfMeasureLeSMul hC hFlatU
    let chartRead (i : Fin 2) (y : Sob) := restrictU i (localUncut i y)
    let charts (T : ASDAdjoint.CovariantTensor E degree) (hT : CovariantSobolev.SmoothTensor ad T)
        (i : Fin 2) := AdjointTensorChartReadout.localReadout E J g p bF (Tslot T hT i)
    have hNativeRead (i : Fin 2) (y : Sob) :
        (fun z : E4 => physRead i y z) =ᵐ[flat] fun z => y.val.ofLp (slot i) (c.symm z) :=
      (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
        ((hRead i (y.val.ofLp (slot i))).filter_mono (ae_mono hFlatQ))
    have hChartCore (n : ℕ) (i : Fin 2) :
        (fun z : E4 => chartRead i (sSob n) z) =ᵐ[flat] charts (s n).val.val (s n).val.property.1 i := by
      have hdef := AdjointLocalCoreCompletion.sobolevLocalLp_ofCore E J S.atlas g μ Aref Dref
        degree k hGeom.volume r bF p (slot i) (s n)
      have ht := AdjointLocalCoreCompletion.coreLocal_memLp E J S.atlas g μ Aref Dref
        degree k hGeom.volume r bF p (slot i) (s n)
      have hread : (fun z : E4 => localUncut i (sSob n) z) =ᵐ[mU]
          charts (s n).val.val (s n).val.property.1 i := by
        change (fun z : E4 => AdjointLocalCoreCompletion.sobolevLocalLp E J S.atlas g μ Aref Dref
            degree k hGeom.volume r bF p (slot i) (sSob n) z) =ᵐ[mU] _
        rw [show sSob n = ASDDomains.ofCore E J S.atlas g μ Aref Dref degree k (s n) from rfl,hdef]
        exact ht.coeFn_toLp
      exact (Lp.coeFn_LpToLpOfMeasureLeSMul hC hFlatU _).trans
        (hread.filter_mono (Measure.absolutelyContinuous_of_le_smul hFlatU).ae_le)
    have hPhysLim (i : Fin 2) :
        Tendsto (fun n => physRead i (sSob n)) atTop (𝓝 (physRead i xSob)) := by
      have hp : Tendsto (fun n => (sSob n).val.ofLp (slot i)) atTop (𝓝 (xSob.val.ofLp (slot i))) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (k+1) => Lp (EuclideanSpace ℝ (I j.val)) 2 μ)
          (slot i)).continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hSob)
      exact (((restrictH i).continuous.tendsto _).comp (((read i).continuous.tendsto _).comp hp))
    have hLocLim (i : Fin 2) :
        Tendsto (fun n => chartRead i (sSob n)) atTop (𝓝 (chartRead i xSob)) :=
      ((restrictU i).continuous.tendsto _).comp
        (((AdjointLocalCoreCompletion.sobolevLocalLp_lipschitz E J S.atlas g μ Aref Dref
          degree k hGeom.volume r bF p (slot i)).continuous.tendsto xSob).comp hSob)
    have hNorm (i : Fin 2) :
        ∀ᵐ z ∂flat, ‖chartRead i xSob z - charts a ha i z‖ =
          ‖physRead i xSob z - physical a i (c.symm z)‖ := by
      apply norm_difference_relation_limit (hLocLim i) (hPhysLim i)
        (charts a ha i) (fun z => physical a i (c.symm z))
      intro n
      filter_upwards [hChartCore n i, hNativeRead i (sSob n), hPull (hCorePhysical n i),
        ae_restrict_mem (μ := volume) hO.measurableSet] with z hzL hzP hzA hz
      rw [hzL,hzP,hzA]
      have hP (T : ASDAdjoint.CovariantTensor E degree)
          (hT : CovariantSobolev.SmoothTensor ad T) :
          physical T i (c.symm z) = CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber E) ad g (c.symm z) b (Tslot T hT i (c.symm z)) :=
        original_unweighted_native_smooth_jet_is_original_CFC_readout
          E J g Aref Dref degree T hT i.val (c.symm z)
      rw [hP (s n).val.val (s n).val.property.1,hP a ha]
      have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g p bF b
        (Tslot (s n).val.val (s n).val.property.1 i - Tslot a ha i) z (hOU hz)
      simpa only [charts,map_sub,Pi.sub_apply] using hn
    have hChartZero : (fun z : E4 => chartRead 0 xSob z) =ᵐ[flat] charts a ha 0 := by
      filter_upwards [hNorm 0, hNativeRead 0 xSob, hPull hZero'] with z hn hp hz
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [hn,hp,hz,sub_self,norm_zero]
    run_tac liftM (recordBoundary "ORIGINAL_LOCAL_L2_LIMITS_AND_SAME_SMOOTH_ZERO_READ")
    let M (i : Dir) (z : E4) : W 0 →L[ℝ] W 1 :=
      matrixLift (AdjointTensorLocalOperator.principalMatrix G g p r degree i z)
    let Z (z : E4) : W 0 →L[ℝ] W 1 :=
      matrixLift (AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref p bF degree z)
    have hM (i : Dir) : ContDiffOn ℝ ∞ (M i) U :=
      matrixLift_smooth (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g p r degree i)
    have hZ : ContDiffOn ℝ ∞ Z U :=
      matrixLift_smooth (AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g Aref Dref p bF degree)
    have hCoordinates (T : ASDAdjoint.CovariantTensor E degree) (hT : CovariantSobolev.SmoothTensor ad T) :
        ContDiffOn ℝ ∞ (charts T hT 0) U ∧
        EqOn (coordinateOperator M Z (charts T hT 0)) (charts T hT 1) U := by
      refine ⟨AdjointTensorChartReadout.localReadout_smooth E J g p bF _ 
        (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 0),?_⟩
      intro z hz
      let f := AdjointTensorChartReadout.localReadout E J g p bF T
      have hOp := congrFun (congrFun (AdjointTensorLocalOperator.tensorOperator_full_value
        E J g Aref Dref p bF degree) f) z
      have he : coordinateOperator M Z f z =
          AdjointTensorLocalOperator.tensorOperator E J g Aref Dref p bF degree f z := by
        have hp (i : Dir) : M i z (d1 i f z) = WithLp.toLp 2
            ((AdjointTensorLocalOperator.principalMatrix G g p r degree i z).mulVec
              (d1 i f z).ofLp) := matrixLift_apply _ _
        have hl : Z z (f z) = WithLp.toLp 2
            ((AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref p bF degree z).mulVec
              (f z).ofLp) := matrixLift_apply _ _
        simp only [coordinateOperator,hp,hl]
        simpa only [d1,EuclideanSpace.basisFun_apply] using hOp.symm
      change coordinateOperator M Z f z =
        AdjointTensorChartReadout.localReadout E J g p bF
          (AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT) z
      exact he.trans (AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
        E J g Aref Dref p bF degree T hT z hz)
    have hSmoothFirst : ContDiffOn ℝ ∞ (charts a ha 1) U :=
      AdjointTensorChartReadout.localReadout_smooth E J g p bF _
        (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha 1)
    have hFirstMem : MemLp (charts a ha 1) 2 flat :=
      (compact_slot_mem hQ hQU hSmoothFirst.continuousOn).mono_measure hFlatQ
    have hChartFirst : (fun z : E4 => chartRead 1 xSob z) =ᵐ[flat] charts a ha 1 := by
      apply ae_eq_of_forall_test_pairing_eq hO (Lp.memLp _) hFirstMem
      intro ψ hψ hK hS
      obtain ⟨τ,hτ,hPair⟩ := compact_adjoint_pairing hU hOU M Z hM hZ ψ hψ hK hS
      have hFor (T : ASDAdjoint.CovariantTensor E degree) (hT : CovariantSobolev.SmoothTensor ad T) :
          (∫ z : E4, inner ℝ (charts T hT 1 z) (ψ z) ∂flat) =
            ∫ z : E4, inner ℝ (charts T hT 0 z) (τ z) ∂flat := by
        refine (integral_congr_ae ?_).trans (hPair (charts T hT 0) (hCoordinates T hT).1)
        filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet] with z hz
        rw [(hCoordinates T hT).2 (hOU hz)]
      let left (f : Lp (W 1) 2 flat) := ∫ z : E4, inner ℝ (f z) (ψ z) ∂flat
      let right (f : Lp (W 0) 2 flat) := ∫ z : E4, inner ℝ (f z) (τ z) ∂flat
      have hL : Continuous left := pair_continuous (hψ.continuous.memLp_of_hasCompactSupport hK)
      have hR : Continuous right := pair_continuous hτ
      have hEq (n : ℕ) : left (chartRead 1 (sSob n)) = right (chartRead 0 (sSob n)) := by
        calc
          _ = ∫ z : E4, inner ℝ (charts (s n).val.val (s n).val.property.1 1 z) (ψ z) ∂flat :=
            integral_congr_ae ((hChartCore n 1).mono fun z hz => congrArg (fun t => inner ℝ t (ψ z)) hz)
          _ = ∫ z : E4, inner ℝ (charts (s n).val.val (s n).val.property.1 0 z) (τ z) ∂flat :=
            hFor (s n).val.val (s n).val.property.1
          _ = _ := (integral_congr_ae ((hChartCore n 0).mono fun z hz =>
            congrArg (fun t => inner ℝ t (τ z)) hz)).symm
      calc
        _ = right (chartRead 0 xSob) := tendsto_nhds_unique
          ((hL.tendsto _).comp (hLocLim 1))
          (((hR.tendsto _).comp (hLocLim 0)).congr (fun n => (hEq n).symm))
        _ = ∫ z : E4, inner ℝ (charts a ha 0 z) (τ z) ∂flat :=
          integral_congr_ae (hChartZero.mono fun z hz => congrArg (fun t => inner ℝ t (τ z)) hz)
        _ = _ := (hFor a ha).symm
    run_tac liftM (recordBoundary "B1442_COMPACT_TESTS_IDENTIFY_THE_SAME_FIRST_LOCAL_JET")
    have hFirst : ∀ᵐ z ∂flat, xSob.val.ofLp (slot 1) (c.symm z) = physical a 1 (c.symm z) := by
      filter_upwards [hNorm 1, hChartFirst, hNativeRead 1 xSob] with z hn h₁ hp
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← hp, ← hn, h₁,sub_self,norm_zero]
    have hDensO : dens.restrict O ≪ flat := by
      change (mQ.withDensity (fun z => ENNReal.ofReal (ρ z))).restrict O ≪ flat
      rw [restrict_withDensity hO.measurableSet, Measure.restrict_restrict hO.measurableSet,
        Set.inter_eq_left.mpr hOQ]
      exact withDensity_absolutelyContinuous _ _
    have hFD : ∀ᵐ z ∂dens, z ∈ O →
        xSob.val.ofLp (slot 1) (c.symm z) = physical a 1 (c.symm z) :=
      (ae_restrict_iff' hO.measurableSet).mp (hFirst.filter_mono hDensO.ae_le)
    have hFP := ae_of_ae_map hChart (hPush.symm ▸ hFD)
    have hVQ : V ⊆ Phys := fun q hq => ⟨hq.1,hOQ hq.2⟩
    filter_upwards [hFP.filter_mono (ae_mono (Measure.restrict_mono_set μ hVQ)),
      ae_restrict_mem hV.measurableSet] with q hq hqV
    have he := hq hqV.2
    rw [c.left_inv hqV.1] at he
    exact he
  choose V hV hp hRead using hLocal
  have hCover : (Set.univ : Set P) ⊆ ⋃ p : P, V p := fun p _ => mem_iUnion.mpr ⟨p,hp p⟩
  obtain ⟨t,ht,hCoverT⟩ := isLindelof_univ.elim_countable_subcover V hV hCover
  have hVuniv : (⋃ p ∈ t, V p) = Set.univ := Set.eq_univ_of_univ_subset hCoverT
  have hFirst : (fun q : P => xSob.val.ofLp (slot 1) q) =ᵐ[μ] physical a 1 := by
    have hμ : μ.restrict (⋃ p ∈ t, V p) = μ := by rw [hVuniv, Measure.restrict_univ]
    have hu : (fun q : P => xSob.val.ofLp (slot 1) q) =ᵐ[μ.restrict (⋃ p ∈ t, V p)] physical a 1 :=
      (ae_eq_restrict_biUnion_iff V ht _ _).mpr (fun p _ => hRead p)
    rw [hμ] at hu
    exact hu
  intro i _
  fin_cases i
  · exact hZero'
  · exact hFirst

run_cmd recordBoundary "ACTUAL_FIRST_CFC_JET_IS_IDENTIFIED_ON_THE_COUNTABLE_PHYSICAL_COVER"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
