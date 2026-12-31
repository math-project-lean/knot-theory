import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeConnectionJetProductsIncludeTheirHighestOrderTerm

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1477:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_90a2c2e2693f_B1477_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

private theorem zero_bound_on_closure {P V H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup H] (μ : Measure P)
    (R : Set H) (proj : H → Lp V 2 μ) (hc : Continuous proj)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hcore : ∀ x ∈ R, eLpNorm (proj x) ∞ μ ≤ C * ENNReal.ofReal ‖x‖)
    {x : H} (hx : x ∈ closure R) :
    eLpNorm (proj x) ∞ μ ≤ C * ENNReal.ofReal ‖x‖ := by
  obtain ⟨f,hf,hfLim⟩ := mem_closure_iff_seq_limit.mp hx
  by_contra! h
  obtain ⟨d,hd,hd'⟩ := exists_between h
  have hCnorm : Continuous (fun y : H => C * ENNReal.ofReal ‖y‖) :=
    (ENNReal.continuous_const_mul hC).comp (ENNReal.continuous_ofReal.comp continuous_norm)
  have hdBound : ∀ᶠ n in atTop, C * ENNReal.ofReal ‖f n‖ ≤ d :=
    (((hCnorm.tendsto x).comp hfLim).eventually (Iio_mem_nhds hd)).mono
      (fun _ hn => hn.le)
  have hFinal := original_L2_limit_retains_eventual_Linfty_bound μ
    (fun n => proj (f n)) (proj x) d ((hc.tendsto x).comp hfLim)
    (hdBound.mono (fun n hn => (hcore _ (hf n)).trans hn))
  exact hd'.not_ge hFinal

private theorem bounded_top_read {P V X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure P) (L : X →L[ℝ] Lp V 2 μ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h : ∀ x, eLpNorm (L x) ∞ μ ≤ C * ENNReal.ofReal ‖x‖) :
    ∃ F : X →L[ℝ] Lp V ∞ μ, (∀ x, (fun q => F x q) =ᵐ[μ] fun q => L x q) ∧
      ∀ x, ‖F x‖ ≤ C.toReal * ‖x‖ := by
  have hmem (x : X) : MemLp (L x) ∞ μ :=
    (h x).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
  let top (x : X) : Lp V ∞ μ := (hmem x).toLp (L x)
  have hTop (x : X) : (fun q => top x q) =ᵐ[μ] fun q => L x q :=
    (hmem x).coeFn_toLp
  let Ltop : X →ₗ[ℝ] Lp V ∞ μ :=
    { toFun := top
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hTop (x+y), hTop x, hTop y, Lp.coeFn_add (top x) (top y),
          Lp.coeFn_add (L x) (L y)] with q hxy hx hy hAdd hAdd2
        change top (x+y) q = (top x + top y) q
        rw [hxy, hAdd, L.map_add] 
        exact hAdd2.trans (congrArg₂ (· + ·) hx.symm hy.symm)
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [hTop (c • x), hTop x, Lp.coeFn_smul c (top x),
          Lp.coeFn_smul c (L x)] with q hcx hx hScale hScale2
        change top (c • x) q = (c • top x) q
        rw [hcx, hScale, L.map_smul]
        exact hScale2.trans (congrArg (c • ·) hx.symm) }
  have hNorm (x : X) : ‖top x‖ ≤ C.toReal * ‖x‖ := by
    unfold top
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (h x)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)])
  exact ⟨Ltop.mkContinuous C.toReal hNorm, hTop, hNorm⟩

private theorem bounded_measured_bilinear
    {P X Y F G H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure P) (L : X →L[ℝ] Lp F 2 μ) (R : Y →L[ℝ] Lp G 2 μ)
    (B : F →L[ℝ] G →L[ℝ] H) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h : ∀ x y, MemLp (fun q => B (L x q) (R y q)) 2 μ ∧
      eLpNorm (fun q => B (L x q) (R y q)) 2 μ ≤
        C * ‖B‖ₑ * ENNReal.ofReal ‖x‖ * ENNReal.ofReal ‖y‖) :
    ∃ Q : X →L[ℝ] Y →L[ℝ] Lp H 2 μ,
      (∀ x y, ‖Q x y‖ ≤ C.toReal * ‖B‖ * ‖x‖ * ‖y‖) ∧
      ∀ x y, (fun q => Q x y q) =ᵐ[μ] fun q => B (L x q) (R y q) := by
  let q (x : X) (y : Y) : Lp H 2 μ := (h x y).1.toLp _
  have hq (x : X) (y : Y) : (fun z => q x y z) =ᵐ[μ] fun z => B (L x z) (R y z) :=
    (h x y).1.coeFn_toLp
  let P₀ : X →ₗ[ℝ] Y →ₗ[ℝ] Lp H 2 μ := LinearMap.mk₂ ℝ q
    (by
      intro x x' y
      apply Lp.ext
      filter_upwards [hq (x+x') y, hq x y, hq x' y, Lp.coeFn_add (q x y) (q x' y),
        Lp.coeFn_add (L x) (L x')] with z hxx hx hx' hAdd hAdd2
      change q (x+x') y z = (q x y + q x' y) z
      rw [hxx, hAdd, L.map_add, hAdd2]
      simp only [Pi.add_apply, map_add, _root_.add_apply, hx, hx'])
    (by
      intro c x y
      apply Lp.ext
      filter_upwards [hq (c • x) y, hq x y, Lp.coeFn_smul c (q x y),
        Lp.coeFn_smul c (L x)] with z hcx hx hScale hScale2
      change q (c • x) y z = (c • q x y) z
      rw [hcx, hScale, L.map_smul, hScale2]
      simp only [Pi.smul_apply, map_smul, _root_.smul_apply, hx])
    (by
      intro x y y'
      apply Lp.ext
      filter_upwards [hq x (y+y'), hq x y, hq x y', Lp.coeFn_add (q x y) (q x y'),
        Lp.coeFn_add (R y) (R y')] with z hyy hy hy' hAdd hAdd2
      change q x (y+y') z = (q x y + q x y') z
      rw [hyy, hAdd, R.map_add, hAdd2]
      simp only [Pi.add_apply, map_add, hy, hy'])
    (by
      intro c x y
      apply Lp.ext
      filter_upwards [hq x (c • y), hq x y, Lp.coeFn_smul c (q x y),
        Lp.coeFn_smul c (R y)] with z hcy hy hScale hScale2
      change q x (c • y) z = (c • q x y) z
      rw [hcy, hScale, R.map_smul, hScale2]
      simp only [Pi.smul_apply, map_smul, hy])
  have hNorm (x : X) (y : Y) : ‖q x y‖ ≤ C.toReal * ‖B‖ * ‖x‖ * ‖y‖ := by
    unfold q
    rw [Lp.norm_toLp]
    have hfin : C * ‖B‖ₑ * ENNReal.ofReal ‖x‖ * ENNReal.ofReal ‖y‖ ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC enorm_ne_top) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono hfin (h x y).2).trans_eq (by
      simp only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (norm_nonneg _)])
  exact ⟨P₀.mkContinuous₂ (C.toReal * ‖B‖) hNorm, hNorm, hq⟩

run_cmd recordBoundary "MEASURED_LINEAR_AND_BILINEAR_MAPS"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_higher_connection_and_scalar_jet_products_are_bounded_including_the_highest_connection_slot :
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
  let r := ASDDomains.coefficientDimension;
  let Z := fun p j : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) p j;
  let s := S.order;
  let JA := ASDDomains.JetSpace μ 1 s;
  let JU := ASDDomains.JetSpace μ 0 (s+1);
  ∀ (q₀ : P) (XA : Submodule ℝ JA) (XU : Submodule ℝ JU),
    (XA : Set JA) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s →
    (XU : Set JU) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (s+1) →
    ∃ zeroTop : XU →L[ℝ] Lp (Z 0 0) ∞ μ,
      (∀ u, (fun q : P => zeroTop u q) =ᵐ[μ] fun q => u.val.ofLp 0 q) ∧
      ∀ (jA jU jOut : ℕ) (h : jA+jU ≤ s),
        let iA : Fin (s+1) := ⟨jA,by omega⟩;
        let iU : Fin (s+1+1) := ⟨jU,by omega⟩;
        ∃ C > (0 : ℝ),
          ∀ B : Z 1 jA →L[ℝ] Z 0 jU →L[ℝ] Z 0 jOut,
            ∃ Pfit : XA →L[ℝ] XU →L[ℝ] Lp (Z 0 jOut) 2 μ,
              (∀ a u, ‖Pfit a u‖ ≤ C * ‖B‖ * ‖a‖ * ‖u‖) ∧
              ∀ a u, (fun q : P => Pfit a u q) =ᵐ[μ]
                fun q => B (a.val.ofLp iA q) (u.val.ofLp iU q) := by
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
  intro μ hGeom E J g Aref Dref r Z s JA JU q₀ XA XU hXA hXU
  have hOrder : 4 ≤ s := hGeom.order_admissible
  obtain ⟨Ctop,hCtop,hCcore⟩ :=
    same_original_raw_has_global_uniform_original_core_H4_bound S hGeom q₀ 0 (s+1)
      (by omega)
  let proj0 : JU →L[ℝ] Lp (Z 0 0) 2 μ :=
    PiLp.proj 2 (fun i : Fin (s+1+1) => Lp (Z 0 i.val) 2 μ) 0
  let U0 : XU →L[ℝ] Lp (Z 0 0) 2 μ := proj0.comp XU.subtypeL
  let exactCore := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 (s+1)
  have hCoreBound : ∀ x ∈ Set.range exactCore,
      eLpNorm (proj0 x) ∞ μ ≤ Ctop * ENNReal.ofReal ‖x‖ := by
    rintro x ⟨c,rfl⟩
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (proj0 _))]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    have hFn : (fun q => (proj0 (exactCore c)) q) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 :=
      (c.val.property.2 (0 : Fin (s+1+1))).coeFn_toLp
    filter_upwards [hFn] with q hq
    have hW := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      E J g Aref Dref c.val.val c.val.property.1 0) q
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hW
    rw [hq, ← hW]
    exact hCcore c q
  have hClosed (u : XU) : eLpNorm (U0 u) ∞ μ ≤ Ctop * ENNReal.ofReal ‖u‖ := by
    have hu : u.val ∈ closure (Set.range exactCore) := by
      change u.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (s+1)
      rw [← hXU]
      exact u.property
    exact zero_bound_on_closure μ (Set.range exactCore) proj0 proj0.continuous
      Ctop hCtop hCoreBound hu
  obtain ⟨zeroTop,hTop,hTopNorm⟩ := bounded_top_read μ U0 Ctop hCtop hClosed
  refine ⟨zeroTop, ?_, ?_⟩
  · exact hTop
  intro jA jU jOut hj iA iU
  let Ap : XA →L[ℝ] Lp (Z 1 jA) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (s+1) => Lp (Z 1 i.val) 2 μ) iA).comp XA.subtypeL
  let Up : XU →L[ℝ] Lp (Z 0 jU) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (s+1+1) => Lp (Z 0 i.val) 2 μ) iU).comp XU.subtypeL
  by_cases hlt : jA < s
  · obtain ⟨C,hC,hLow⟩ := same_original_raw_actual_Sobolev_jet_bilinear_L2_bound
      S hGeom 1 jA 0 jU
    refine ⟨C.toReal+1, by positivity, ?_⟩
    intro B
    have hMem (a : XA) (u : XU) :
        MemLp (fun q => B (Ap a q) (Up u q)) 2 μ ∧
          eLpNorm (fun q => B (Ap a q) (Up u q)) 2 μ ≤
            C * ‖B‖ₑ * ENNReal.ofReal ‖a‖ * ENNReal.ofReal ‖u‖ := by
      let aS : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s :=
        ⟨a.val, hXA ▸ a.property⟩
      let uS : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (s+1) :=
        ⟨u.val, hXU ▸ u.property⟩
      exact hLow s (by omega) (s+1) (by omega) aS uS (Z 0 jOut) B
    obtain ⟨Pfit,hNorm,hValue⟩ := bounded_measured_bilinear μ Ap Up B C hC hMem
    refine ⟨Pfit, ?_, hValue⟩
    intro a u
    exact (hNorm a u).trans (by gcongr; linarith)
  · have hzero : jU = 0 := by omega
    subst jU
    refine ⟨Ctop.toReal+1, by positivity, ?_⟩
    intro B
    let Pfit : XA →L[ℝ] XU →L[ℝ] Lp (Z 0 jOut) 2 μ :=
      (B.holderL μ 2 ∞ 2).bilinearComp Ap zeroTop
    refine ⟨Pfit, ?_, ?_⟩
    · intro a u
      have hA : ‖Ap a‖ ≤ ‖a‖ := by
        change ‖a.val.ofLp iA‖ ≤ ‖a.val‖
        exact PiLp.norm_apply_le a.val iA
      calc
        ‖Pfit a u‖ ≤ ‖B‖ * ‖Ap a‖ * ‖zeroTop u‖ :=
          B.norm_holder_apply_apply_le (Ap a) (zeroTop u)
        _ ≤ ‖B‖ * ‖a‖ * (Ctop.toReal * ‖u‖) := by gcongr; exact hTopNorm u
        _ = Ctop.toReal * ‖B‖ * ‖a‖ * ‖u‖ := by ring
        _ ≤ (Ctop.toReal + 1) * ‖B‖ * ‖a‖ * ‖u‖ := by gcongr; linarith
    · intro a u
      have hProduct : (fun q => Pfit a u q) =ᵐ[μ] fun q => B (Ap a q) (zeroTop u q) :=
        B.coeFn_holder (Ap a) (zeroTop u)
      filter_upwards [hProduct, hTop u] with q hProd hZero
      rw [hProd, hZero]
      change B (a.val.ofLp iA q) (u.val.ofLp 0 q) =
        B (a.val.ofLp iA q) (u.val.ofLp iU q)
      rfl

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_higher_connection_and_scalar_jet_products_are_bounded_including_the_highest_connection_slot

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeConnectionJetProductsIncludeTheirHighestOrderTerm
