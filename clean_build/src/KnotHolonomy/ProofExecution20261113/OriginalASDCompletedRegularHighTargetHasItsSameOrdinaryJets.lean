import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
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

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets

universe u

open KnotHolonomy.ProofExecution20261113 Module
open MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1458:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4d2d235a9a0d_B1458_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev Dir := Fin 4
private abbrev direction (i : Dir) : E4 := EuclideanSpace.single i 1

private abbrev d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (direction i)

private def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List Dir) (f : E4 → F) : E4 → F := word.foldr d1 f

private theorem d1_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (i : Dir) :
    ContDiffOn ℝ ∞ (d1 i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem d1_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (i : Dir) :
    EqOn (d1 i f) (d1 i g) U := by
  intro x hx
  have hm : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have he : f =ᶠ[𝓝 x] g := hm.mono hfg
  exact congrArg (fun p : E4 →L[ℝ] F => p (direction i)) he.fderiv_eq

private theorem jet_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (w : List Dir) :
    ContDiffOn ℝ ∞ (jet w f) U := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact d1_on hU ih i

private theorem jet_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (w : List Dir) :
    EqOn (jet w f) (jet w g) U := by
  induction w with
  | nil => exact hfg
  | cons i w ih => exact d1_eqOn hU ih i

private theorem jet_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (w : List Dir) :
    EqOn (jet w (f+g)) (jet w f + jet w g) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    apply (d1_eqOn hU ih i).trans
    intro x hx
    have hf' := ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hg' := ((jet_smooth hU hg w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (jet w f + jet w g) x (direction i) = _
    rw [fderiv_add hf' hg']
    rfl

private theorem jet_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U)
    (c : ℝ) (w : List Dir) :
    EqOn (jet w (c • f)) (c • jet w f) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    apply (d1_eqOn hU ih i).trans
    intro x hx
    have hf' := ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (c • jet w f) x (direction i) = _
    rw [fderiv_const_smul hf' c]
    rfl

private theorem finite_word_upper (k : ℕ) (b : List Dir → ℝ) :
    ∃ D > (0 : ℝ), ∀ w, w.length ≤ k → b w ≤ D := by
  let A := Σ n : Fin (k+1), Fin n.val → Dir
  let measure (a : A) := |b (List.ofFn a.2)|
  let D := (∑ a : A, measure a) + 1
  have hSum : 0 ≤ ∑ a : A, measure a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D,by dsimp [D]; linarith,?_⟩
  intro w hw
  let v : A := ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩
  have hv : measure v = |b w| := by simp [measure,v]
  calc
    b w ≤ measure v := hv ▸ le_abs_self _
    _ ≤ ∑ a : A, measure a :=
      Finset.single_le_sum (f := measure) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    _ ≤ D := le_add_of_nonneg_right zero_le_one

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

section LinearRead

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem bounded_read_on_native_closure (W : Submodule ℝ (A × Y))
    (X : Submodule ℝ A) (hX : (X : Set A) = closure {a | ∃ y, (a,y) ∈ W})
    (C : ℝ) (hC : ∀ w : W, ‖w.val.2‖ ≤ C * ‖w.val.1‖) :
    ∃ R : X →L[ℝ] Y, (∀ x : X, ‖R x‖ ≤ C * ‖x.val‖) ∧
      ∀ (x : X) (y : Y), (x.val,y) ∈ W → R x = y := by
  let pr : W →ₗ[ℝ] A := (LinearMap.fst ℝ A Y).comp W.subtype
  let out : W →ₗ[ℝ] Y := (LinearMap.snd ℝ A Y).comp W.subtype
  let incl : W →ₗ[ℝ] X := pr.codRestrict X fun w => by
    rw [← SetLike.mem_coe, hX]
    exact subset_closure ⟨w.val.2,w.property⟩
  have hd : DenseRange incl := by
    intro x
    rw [closure_subtype]
    have hx : x.val ∈ closure {a | ∃ y, (a,y) ∈ W} := by
      rw [← hX]
      exact x.property
    apply closure_mono _ hx
    intro a ha
    obtain ⟨y,hy⟩ := ha
    let w : W := ⟨(a,y),hy⟩
    exact ⟨incl w,⟨w,rfl⟩,rfl⟩
  have hN (w : W) : ‖out w‖ ≤ C * ‖incl w‖ := hC w
  let R := out.extendOfNorm incl
  refine ⟨R, fun x => LinearMap.norm_extendOfNorm_apply_le hd C hN x, ?_⟩
  intro x y hxy
  let w : W := ⟨(x.val,y),hxy⟩
  have hx : incl w = x := Subtype.ext rfl
  rw [← hx]
  exact LinearMap.extendOfNorm_eq hd ⟨C,hN⟩ w

end LinearRead

private theorem aeOnQ {F : Type*} {Q U : Set E4} (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f g : E4 → F} (hfg : EqOn f g U) :
    f =ᵐ[(volume : Measure E4).restrict Q] g :=
  (ae_restrict_mem (μ := (volume : Measure E4)) hQ).mono (fun _ hz => hfg (hQU hz))

private theorem compact_slot_mem {F : Type*} [NormedAddCommGroup F]
    {Q U : Set E4} (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : E4 → F} (hf : ContinuousOn f U) :
    MemLp f 2 ((volume : Measure E4).restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hf.mono hQU)
  let : IsFiniteMeasure ((volume : Measure E4).restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure E4))))
  exact MemLp.of_bound ((hf.mono hQU).aestronglyMeasurable hQ.measurableSet) M
    ((ae_restrict_mem (μ := (volume : Measure E4)) hQ.measurableSet).mono hM)

private def nativeCoreName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- Exact algebraic operations and their jet-map laws in the frozen native parent closure.
local macro "nativeCoreAdd" : term => pure (Lean.mkIdent (nativeCoreName "core_add"))
local macro "nativeCoreSmul" : term => pure (Lean.mkIdent (nativeCoreName "core_smul"))
local macro "nativeJetAdd" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_add"))
local macro "nativeJetSmul" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_smul"))

private theorem related_limit {P V A B : Type*} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure P} {ν : Measure V} {back : V → P}
    (hBack : ∀ {p : P → Prop}, (∀ᵐ q ∂μ, p q) → ∀ᵐ z ∂ν, p (back z))
    (Change : V → A ≃ₗᵢ[ℝ] B)
    {a : ℕ → Lp A 2 μ} {a₀ : Lp A 2 μ} (ha : Tendsto a atTop (𝓝 a₀))
    {b : ℕ → Lp B 2 ν} {b₀ : Lp B 2 ν} (hb : Tendsto b atTop (𝓝 b₀))
    (h : ∀ n, (fun z : V => b n z) =ᵐ[ν] fun z => Change z (a n (back z))) :
    (fun z : V => b₀ z) =ᵐ[ν] fun z => Change z (a₀ (back z)) := by
  obtain ⟨i,hi,hA⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨k,hk,hB⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hb.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hSource : ∀ᵐ z ∂ν, Tendsto (fun n => a (i (k n)) (back z)) atTop (𝓝 (a₀ (back z))) :=
    hBack (hA.mono fun _ ht => ht.comp hk.tendsto_atTop)
  have hTogether : ∀ᵐ z ∂ν, ∀ n, b n z = Change z (a n (back z)) := ae_all_iff.mpr h
  filter_upwards [hSource,hB,hTogether] with z ha' hb' he
  have hChange : Tendsto (fun n => Change z (a (i (k n)) (back z)))
      atTop (𝓝 (Change z (a₀ (back z)))) :=
    ((Change z).continuous.tendsto _).comp ha'
  have hSame : Tendsto (fun n => b (i (k n)) z) atTop (𝓝 (Change z (a₀ (back z)))) :=
    hChange.congr (fun n => (he (i (k n))).symm)
  exact tendsto_nhds_unique hb' hSame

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

run_cmd recordBoundary "BOUNDED_LOCAL_L2_RECOVERY_AND_COMPACT_TEST_HELPERS"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_completed_regular_scalar_target_has_every_ordered_read_and_its_actual_physical_zero :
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let μ := S.measure;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
        ad g q ASDDomains.coefficientBasis (T q);
    let δ := fun (i : Fin 4) (f : V → W 0) z => fderiv ℝ f z (d i);
    let ordered := fun (word : List (Fin 4)) (f : V → W 0) => word.foldr δ f;
    ∀ (Q O : Set V), IsCompact Q → Q ⊆ U → IsOpen O → O ⊆ Q →
      let flat := (volume : Measure V).restrict O;
      ∀ m : ℕ,
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 m;
        let Jnative := ASDDomains.JetSpace μ 0 m;
        let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 m;
        ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Native →
          ∃ D > (0 : ℝ), ∃ jets : List (Fin 4) → X →L[ℝ] Lp (W 0) 2 flat,
            (∀ word, word.length ≤ m → ∀ y : X, ‖jets word y‖ ≤ D * ‖y‖) ∧
            (∀ (s : Core) (y : X), y.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 m s →
              ∀ word, word.length ≤ m →
                (fun z : V => jets word y z) =ᵐ[flat] ordered word (read0 s.val.val)) ∧
            (∀ (y : X) (word : List (Fin 4)) (i : Fin 4), word.length < m →
              ∀ v : V → W 0, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ z : V, inner ℝ (jets (i :: word) y z) (v z) ∂flat) =
                  -(∫ z : V, inner ℝ (jets word y z) (δ i v z) ∂flat)) ∧
            ∀ (y : X) (T : Tensor),
              (fun q : P => native0 T q) =ᵐ[μ] (fun q => y.val.ofLp 0 q) →
              (fun z : V => jets [] y z) =ᵐ[flat] read0 T := by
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
  intro E J g Aref Dref ad hGeom hw hwPos a V I W U d bF μ Tensor read0 native0 δ ordered
    Q O hQ hQU hO hOQ flat m Core Jnative Native X hX
  let c := extChartAt (𝓡 4) a
  let mQ : Measure V := (volume : Measure V).restrict Q
  have hOU : O ⊆ U := hOQ.trans hQU
  have hFlat : flat ≤ mQ := Measure.restrict_mono_set volume hOQ
  have hQt : Q ⊆ c.target := hQU.trans inter_subset_left
  let rank (k : ℕ) := CovariantSobolev.tensorRank 0 k
  let op (k : ℕ) := AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k
  let cov (f : V → W 0) (k : ℕ) :=
    Nat.rec (motive := fun n => V → W (rank n)) f (fun n prev => op (rank n) prev) k
  let embed : Core → Jnative := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 m
  let coeff (s : Core) : V → W 0 := read0 s.val.val
  have hSmooth (s : Core) : ContDiffOn ℝ ∞ (coeff s) U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a bF s.val.val s.val.property.1
  obtain ⟨hU,_hCenter,_hInv,_first,recover,_hD,_hDFull,_hDRead,_hRecoverSmooth,hRecover,hRecoverBound⟩ :=
    OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet.the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots
      S hGeom hw hwPos a
  let Tslot (s : Core) (k : ℕ) : ASDAdjoint.CovariantTensor E (rank k) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref s.val.val s.val.property.1 k
  have hCov (k : ℕ) (s : Core) (z : V) (hz : z ∈ U) :
      cov (coeff s) k z = AdjointTensorChartReadout.localReadout E J g a bF (Tslot s k) z := by
    obtain ⟨_A,_hASmooth,_hAPoint,hNative,_hABound⟩ :=
      OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations
        S hGeom S.reference Dref a k
    exact hNative s.val.val s.val.property.1 z hz
  run_tac liftM (recordBoundary "SAME_B1420_COVARIANT_SLOTS_AND_B1457_RECOVERY")

  obtain ⟨hPhys,hMap,lo,hi,hlo,_hhi,_hDensity,hLo,hHi,allReads⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  have hReadExists (j : Fin (m+1)) :
      ∃ b > (0 : ℝ), ∃ R : Lp (W (rank j.val)) 2 μ →L[ℝ] Lp (W (rank j.val)) 2 mQ,
        (∀ v, (fun z : V => R v z) =ᵐ[mQ] fun z => v (c.symm z)) ∧
        ∀ v, ‖R v‖ ≤ b * ‖v‖ := by
    obtain ⟨b,hb,_e,_he,R,_Ext,hRead,_hExt,hBound,_rest⟩ := allReads (I (rank j.val))
    exact ⟨b,hb,R,hRead,hBound⟩
  choose b hb chartLp hChartLp hChartBound using hReadExists
  let actual (s : Core) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) s.val.val j
  have hActual (s : Core) (j : ℕ) (q : P) : actual s j q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis (Tslot s j q) := by
    have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) s.val.val j q (Tslot s j q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref s.val.val s.val.property.1 j q).symm
    simpa only [one_smul] using h
  have hNativeLp (s : Core) (j : Fin (m+1)) :
      (fun q : P => (embed s).ofLp j q) =ᵐ[μ] actual s j.val :=
    (s.val.property.2 j).coeFn_toLp
  let Phys := c.source ∩ c ⁻¹' Q
  let mPhys := μ.restrict Phys
  let dens := mQ.withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hMapOn : Measure.map c mPhys = dens := hMap
  have hPhysMeas : MeasurableSet Phys := hPhys.measurableSet
  have hLeft (q : P) (hq : q ∈ Phys) : c.symm (c q) = q := c.left_inv hq.1
  have hChart : AEMeasurable c mPhys :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ Set.inter_subset_left)
  have hBackHaar : AEMeasurable c.symm mQ :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt).domRestrict.measurable
  have hHigh : dens ≪ mQ := Measure.absolutelyContinuous_of_le_smul hHi
  have hBackDens : AEMeasurable c.symm dens := hBackHaar.mono_ac hHigh
  have hlo0 : ENNReal.ofReal lo ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
  have hReverse : mQ ≤ (ENNReal.ofReal lo)⁻¹ • dens := calc
    _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • mQ) := by
      rw [smul_smul,ENNReal.inv_mul_cancel hlo0 ENNReal.ofReal_ne_top,one_smul]
    _ ≤ _ := smul_le_smul_left _ hLo
  have hInvMap : Measure.map c.symm dens = mPhys := calc
    _ = Measure.map c.symm (Measure.map c mPhys) := congrArg (Measure.map c.symm) hMapOn.symm
    _ = Measure.map (c.symm ∘ c) mPhys :=
      (show AEMeasurable c.symm (Measure.map c mPhys) from hMapOn.symm ▸ hBackDens).map_map_of_aemeasurable hChart
    _ = mPhys := (Measure.map_congr (ae_restrict_of_forall_mem hPhysMeas hLeft)).trans Measure.map_id
  have hLow : mQ ≪ dens := Measure.absolutelyContinuous_of_le_smul hReverse
  have hPull {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂flat, p (c.symm z) := by
    have hpr : ∀ᵐ q ∂mPhys, p q := hp.filter_mono (ae_mono Measure.restrict_le_self)
    exact ((ae_of_ae_map hBackDens (hInvMap.symm ▸ hpr)).filter_mono hLow.ae_le).filter_mono (ae_mono hFlat)
  let localSlot (s : Core) (j : Fin (m+1)) := chartLp j ((embed s).ofLp j)
  have hSlotNorm (s : Core) :
      ∀ᵐ z ∂flat, ∀ j : Fin (m+1), ‖cov (coeff s) j.val z‖ = ‖localSlot s j z‖ := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet,
      (hChartLp j ((embed s).ofLp j)).filter_mono (ae_mono hFlat),hPull (hNativeLp s j)] with
      z hz hRead hNative
    have hzU := hOU hz
    rw [hCov j.val s z hzU]
    calc
      _ = ‖actual s j.val (c.symm z)‖ := by
        rw [hActual]
        exact AdjointTensorChartReadout.localReadout_norm_oldCFC
          E J g a bF ASDDomains.coefficientBasis (Tslot s j.val) z hzU
      _ = ‖localSlot s j z‖ := by
        change ‖actual s j.val (c.symm z)‖ = ‖chartLp j ((embed s).ofLp j) z‖
        rw [hRead,hNative]
  run_tac liftM (recordBoundary "SAME_COMPACT_CHART_L2_AND_ALL_NATIVE_CFC_SLOT_NORMS")

  have hCapExists (n : ℕ) := hRecoverBound n Q hQ hQU
  choose cap hCap hCapBound using hCapExists
  obtain ⟨N,hN,hNBound⟩ := finite_word_upper m (fun w => cap w.length)
  let D := N * (1 + ∑ j : Fin (m+1), b j)
  have hbSum : 0 ≤ ∑ j : Fin (m+1), b j :=
    Finset.sum_nonneg (fun j _ => (hb j).le)
  have hD : 0 < D := mul_pos hN (add_pos_of_pos_of_nonneg zero_lt_one hbSum)
  have hPoint (w : List Dir) (hw : w.length ≤ m) (s : Core) :
      ∀ᵐ z ∂flat, ‖jet w (coeff s) z‖ ≤ N * ∑ j : Fin (m+1), ‖localSlot s j z‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet,hSlotNorm s] with z hz hSlots
    let v : (j : Fin (w.length+1)) → W (rank j.val) := fun j => cov (coeff s) j.val z
    have hRecoverWord : recover w.length w.get z v = jet w (coeff s) z := by
      have hh := hRecover w.length w.get (coeff s) (hSmooth s) z (hOU hz)
      simpa only [List.ofFn_get, jet, d1, direction, v, cov, rank, op] using hh
    have hv : ‖v‖ ≤ ∑ j : Fin (m+1), ‖localSlot s j z‖ := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      intro j
      let k := Fin.castLE (Nat.succ_le_succ hw) j
      change ‖cov (coeff s) k.val z‖ ≤ _
      rw [hSlots k]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (localSlot s j z))
        (Finset.mem_univ k)
    have ho : ‖recover w.length w.get z‖ ≤ N :=
      (hCapBound w.length w.get z (hOQ hz)).trans (hNBound w hw)
    rw [← hRecoverWord]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ho hv (norm_nonneg _) hN.le)
  have hCoreBound (w : List Dir) (hw : w.length ≤ m) (s : Core) (out : Lp (W 0) 2 flat)
      (hout : (fun z : V => out z) =ᵐ[flat] jet w (coeff s)) : ‖out‖ ≤ D * ‖embed s‖ := by
    have hB : ∀ᵐ z ∂flat, ‖out z‖ ≤ N * ∑ j : Fin (m+1), ‖localSlot s j z‖ := by
      filter_upwards [hout,hPoint w hw s] with z hz hb
      exact (congrArg norm hz).trans_le hb
    have hNorm (j : Fin (m+1)) : ‖localSlot s j‖ ≤ b j * ‖embed s‖ :=
      (hChartBound j ((embed s).ofLp j)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (embed s) j) (hb j).le)
    refine (norm_le_of_ae_slot_sum hFlat out (localSlot s) hN.le hB).trans ?_
    calc
      N * ∑ j : Fin (m+1), ‖localSlot s j‖ ≤ N * ∑ j : Fin (m+1), b j * ‖embed s‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hNorm j)) hN.le
      _ = (N * ∑ j : Fin (m+1), b j) * ‖embed s‖ := by rw [← Finset.sum_mul,mul_assoc]
      _ ≤ D * ‖embed s‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hN.le) (norm_nonneg _)
  run_tac liftM (recordBoundary "ORDINARY_ORDERED_CORE_JETS_HAVE_COMMON_L2_BOUND")

  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ Aref Dref 0 m
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ Aref Dref 0 m
  have addJet (s t : Core) : embed (addCore s t) = embed s + embed t :=
    nativeJetAdd E J S.atlas g μ Aref Dref 0 m s t
  have smulJet (c : ℝ) (s : Core) : embed (smulCore c s) = c • embed s :=
    nativeJetSmul E J S.atlas g μ Aref Dref 0 m c s
  have hCoeffAdd (s t : Core) : coeff (addCore s t) = coeff s + coeff t :=
    read0.map_add s.val.val t.val.val
  have hCoeffSmul (c : ℝ) (s : Core) : coeff (smulCore c s) = c • coeff s :=
    read0.map_smul c s.val.val
  have hAll (w : List Dir) (hw : w.length ≤ m) :
      ∃ R : X →L[ℝ] Lp (W 0) 2 flat, (∀ y, ‖R y‖ ≤ D * ‖y‖) ∧
        ∀ (s : Core) (y : X), y.val = embed s →
          (fun z : V => R y z) =ᵐ[flat] jet w (coeff s) := by
    let Rep (xy : Jnative × Lp (W 0) 2 flat) :=
      ∃ s : Core, embed s = xy.1 ∧ (fun z : V => xy.2 z) =ᵐ[flat] jet w (coeff s)
    have hMem (s : Core) : MemLp (jet w (coeff s)) 2 flat :=
      (compact_slot_mem hQ hQU (jet_smooth hU (hSmooth s) w).continuousOn).mono_measure hFlat
    have hRep (s : Core) : ∃ u, Rep (embed s,u) :=
      ⟨(hMem s).toLp _,s,rfl,(hMem s).coeFn_toLp⟩
    have hBound {xy : Jnative × Lp (W 0) 2 flat} (h : Rep xy) : ‖xy.2‖ ≤ D * ‖xy.1‖ := by
      obtain ⟨s,hs,hς⟩ := h
      rw [← hs]
      exact hCoreBound w hw s xy.2 hς
    have hZero : Rep (0,0) := by
      obtain ⟨s,hs⟩ : (0 : Jnative) ∈ range embed :=
        AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref Dref 0 m
      obtain ⟨u,hu⟩ := hRep s
      have hn : ‖u‖ ≤ 0 := by simpa only [hs,norm_zero,mul_zero] using hBound hu
      have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      rwa [hs,hu0] at hu
    let graph : Submodule ℝ (Jnative × Lp (W 0) 2 flat) :=
      { carrier := {xy | Rep xy}
        zero_mem' := hZero
        add_mem' := by
          intro xy xy' hx hy
          obtain ⟨s,hs,hx0⟩ := hx
          obtain ⟨t,ht,hy0⟩ := hy
          have hj : EqOn (jet w (coeff (addCore s t))) (jet w (coeff s) + jet w (coeff t)) U := by
            rw [hCoeffAdd]
            exact jet_add hU (hSmooth s) (hSmooth t) w
          refine ⟨addCore s t,(addJet s t).trans (congrArg₂ (·+·) hs ht),?_⟩
          exact ((Lp.coeFn_add ..).trans (hx0.add hy0)).trans
            (aeOnQ hO.measurableSet hOU hj).symm
        smul_mem' := by
          intro c xy hx
          obtain ⟨s,hs,hx0⟩ := hx
          have hj : EqOn (jet w (coeff (smulCore c s))) (c • jet w (coeff s)) U := by
            rw [hCoeffSmul]
            exact jet_smul hU (hSmooth s) c w
          refine ⟨smulCore c s,(smulJet c s).trans (congrArg (c • ·) hs),?_⟩
          exact ((Lp.coeFn_smul c _).trans (hx0.const_smul c)).trans
            (aeOnQ hO.measurableSet hOU hj).symm }
    have hRange : {x : Jnative | ∃ u : Lp (W 0) 2 flat, (x,u) ∈ graph} = range embed := by
      ext x
      constructor
      · rintro ⟨u,s,hs,_⟩
        exact ⟨s,hs⟩
      · rintro ⟨s,rfl⟩
        exact hRep s
    have hClose : (X : Set Jnative) = closure {x : Jnative | ∃ u : Lp (W 0) 2 flat, (x,u) ∈ graph} := by
      rw [hRange]
      exact hX
    obtain ⟨R,hR,hGraph⟩ := bounded_read_on_native_closure graph X hClose D (fun r => hBound r.property)
    refine ⟨R,hR,?_⟩
    intro s y hy
    let u : Lp (W 0) 2 flat := (hMem s).toLp _
    have hu : (y.val,u) ∈ graph := ⟨s,hy.symm,(hMem s).coeFn_toLp⟩
    rw [hGraph y u hu]
    exact (hMem s).coeFn_toLp
  choose R hR hRead using hAll
  let jets (w : List Dir) : X →L[ℝ] Lp (W 0) 2 flat := if h : w.length ≤ m then R w h else 0
  have hJBound (w : List Dir) (hw : w.length ≤ m) (y : X) : ‖jets w y‖ ≤ D * ‖y‖ := by
    simpa only [jets,dite_eq_left hw] using hR w hw y
  have hCoreRead (s : Core) (y : X) (hy : y.val = embed s) (w : List Dir) (hw : w.length ≤ m) :
      (fun z : V => jets w y z) =ᵐ[flat] jet w (coeff s) := by
    simpa only [jets,dite_eq_left hw] using hRead w hw s y hy
  run_tac liftM (recordBoundary "SAME_CORE_JETS_EXTEND_TO_NATIVE_COMPLETION")

  have hDense (y : X) :
      ∃ (s : ℕ → Core) (ys : ℕ → X), (∀ n, (ys n).val = embed (s n)) ∧
        Tendsto ys atTop (𝓝 y) := by
    have hy : y.val ∈ closure (range embed) := by
      change y.val ∈ Native
      rw [← hX]
      exact y.property
    obtain ⟨seq,hSeq,hLim⟩ := mem_closure_iff_seq_limit.mp hy
    choose s hs using hSeq
    let ys (n : ℕ) : X := ⟨seq n,by
      change seq n ∈ (X : Set Jnative)
      rw [hX]
      exact subset_closure ⟨s n,hs n⟩⟩
    exact ⟨s,ys,fun n => (hs n).symm,tendsto_subtype_rng.mpr hLim⟩
  have hWeak (y : X) (word : List Dir) (i : Dir) (hw : word.length < m)
      (v : V → W 0) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) :
      (∫ z : V, inner ℝ (jets (i::word) y z) (v z) ∂flat) =
        -(∫ z : V, inner ℝ (jets word y z) (δ i v z) ∂flat) := by
    let left (x : X) := ∫ z : V, inner ℝ (jets (i::word) x z) (v z) ∂flat
    let right (x : X) := -(∫ z : V, inner ℝ (jets word x z) (δ i v z) ∂flat)
    have hL : Continuous left :=
      (pair_continuous (hv.continuous.memLp_of_hasCompactSupport hc)).comp (jets (i::word)).continuous
    have hDGlobal : Continuous (δ i v) :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDComp : HasCompactSupport (δ i v) := hc.fderiv_apply ℝ (d i)
    have hR' : Continuous right :=
      ((pair_continuous (hDGlobal.memLp_of_hasCompactSupport hDComp)).comp (jets word).continuous).neg
    obtain ⟨s,ys,he,hYs⟩ := hDense y
    have hh (n : ℕ) : left (ys n) = right (ys n) := by
      have h₀ := hCoreRead (s n) (ys n) (he n) word (Nat.le_of_lt hw)
      have h₁ := hCoreRead (s n) (ys n) (he n) (i::word) (Nat.succ_le_of_lt hw)
      have hVL : left (ys n) = ∫ z : V, inner ℝ (jet (i::word) (coeff (s n)) z) (v z) ∂flat :=
        integral_congr_ae (h₁.mono fun z h => congrArg (fun t : W 0 => inner ℝ t (v z)) h)
      have hVR : right (ys n) =
          -(∫ z : V, inner ℝ (jet word (coeff (s n)) z) (δ i v z) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae
          (h₀.mono fun z h => congrArg (fun t : W 0 => inner ℝ t (δ i v z)) h))
      rw [hVL,hVR]
      exact local_weak hU hOU (jet_smooth hU (hSmooth (s n)) word) hv hc hs i
    exact tendsto_nhds_unique ((hL.tendsto y).comp hYs)
      (((hR'.tendsto y).comp hYs).congr (fun n => (hh n).symm))
  run_tac liftM (recordBoundary "COMPACT_ORDINARY_WEAK_PAIRINGS_PASS_TO_SAME_CLOSURE")

  obtain ⟨Change,hChange,_hSecondOrder⟩ :=
    OriginalASDCompletedRegularReadIdentifiesItsActualPhysicalZeroJet.the_same_regular_h2_read_identifies_the_exact_completed_physical_zero_jet
      S hGeom a Q hQ hQU
  let β : Fin (m+1) → Type := fun j => ↥(Lp (W (rank j.val)) 2 μ)
  let zeroth : Jnative →L[ℝ] Lp (W 0) 2 μ := PiLp.proj (𝕜 := ℝ) 2 β 0
  have hCoreZero (s : Core) (y : X) (hy : y.val = embed s) :
      (fun z : V => jets [] y z) =ᵐ[flat] fun z => Change z (zeroth y.val (c.symm z)) := by
    have hOld := hPull (hNativeLp s (0 : Fin (m+1)))
    have hRead := hCoreRead s y hy [] (Nat.zero_le m)
    filter_upwards [hOld,hRead,ae_restrict_mem (μ := volume) hO.measurableSet] with z ho hr hz
    have hNative : (embed s).ofLp 0 (c.symm z) = native0 s.val.val (c.symm z) := by
      change (embed s).ofLp 0 (c.symm z) = actual s 0 (c.symm z) at ho
      rw [ho,hActual]
      dsimp only [Tslot,native0]
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      rfl
    have hz' : zeroth y.val (c.symm z) = native0 s.val.val (c.symm z) := by
      change y.val.ofLp 0 (c.symm z) = _
      rw [hy]
      exact hNative
    change jets [] y z = Change z (zeroth y.val (c.symm z))
    rw [hr,hz']
    exact (hChange z s.val.val (hOU hz)).symm
  have hCompleted (y : X) :
      (fun z : V => jets [] y z) =ᵐ[flat] fun z => Change z (zeroth y.val (c.symm z)) := by
    obtain ⟨s,ys,he,hYs⟩ := hDense y
    have hNative : Tendsto (fun n => zeroth (ys n).val) atTop (𝓝 (zeroth y.val)) :=
      (zeroth.continuous.tendsto y.val).comp
        ((continuous_subtype_val.tendsto y).comp hYs)
    have hRead : Tendsto (fun n => jets [] (ys n)) atTop (𝓝 (jets [] y)) :=
      ((jets []).continuous.tendsto y).comp hYs
    exact related_limit (fun hp => hPull hp) Change hNative hRead
      (fun n => hCoreZero (s n) (ys n) (he n))
  refine ⟨D,hD,jets,hJBound,hCoreRead,hWeak,?_⟩
  intro y T hNative
  refine (hCompleted y).trans ?_
  have hAE := hPull hNative
  filter_upwards [hAE,ae_restrict_mem (μ := volume) hO.measurableSet] with z hz hzO
  change Change z (y.val.ofLp 0 (c.symm z)) = read0 T z
  rw [← hz]
  exact hChange z T (hOU hzO)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_completed_regular_scalar_target_has_every_ordered_read_and_its_actual_physical_zero

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets
