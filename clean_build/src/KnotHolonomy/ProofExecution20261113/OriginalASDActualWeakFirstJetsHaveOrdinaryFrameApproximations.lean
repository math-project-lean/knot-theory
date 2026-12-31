import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations
universe u


section MeasuredProducts

variable {X F G R : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

private def StrongLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (f : ℕ → X → F) (g : X → F) : Prop :=
  ∃ (a : ℕ → Lp F p μ) (b : Lp F p μ), Tendsto a atTop (𝓝 b) ∧
    (∀ n, (a n : X → F) =ᵐ[μ] f n) ∧ (b : X → F) =ᵐ[μ] g

omit [NormedSpace ℝ F] in
private theorem strongLp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f g : ℕ → X → F} {a b : X → F}
    (hf : StrongLp p μ f a) (hg : StrongLp p μ g b) :
    StrongLp p μ (fun n x => f n x - g n x) (fun x => a x - b x) := by
  obtain ⟨fn, f₀, hf, hfn, hf₀⟩ := hf
  obtain ⟨gn, g₀, hg, hgn, hg₀⟩ := hg
  exact ⟨fun n => fn n - gn n, f₀-g₀, hf.sub hg,
    fun n => (Lp.coeFn_sub (fn n) (gn n)).trans ((hfn n).sub (hgn n)),
    (Lp.coeFn_sub f₀ g₀).trans (hf₀.sub hg₀)⟩

omit [NormedSpace ℝ F] in
private theorem strongLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
    {f g : ℕ → X → F} {a b : X → F}
    (hf : StrongLp p μ f a) (hg : StrongLp p μ g b) :
    StrongLp p μ (fun n x => f n x + g n x) (fun x => a x + b x) := by
  obtain ⟨fn, f₀, hf, hfn, hf₀⟩ := hf
  obtain ⟨gn, g₀, hg, hgn, hg₀⟩ := hg
  exact ⟨fun n => fn n + gn n, f₀+g₀, hf.add hg,
    fun n => (Lp.coeFn_add (fn n) (gn n)).trans ((hfn n).add (hgn n)),
    (Lp.coeFn_add f₀ g₀).trans (hf₀.add hg₀)⟩


set_option backward.isDefEq.respectTransparency true in
private theorem strongLp_fixedLeft {μ : Measure X}
    [Fact (1 ≤ (2 : ℝ≥0∞))]
    (B : F →L[ℝ] G →L[ℝ] R) {w : X → F} (hw : MemLp w ∞ μ)
    {g : ℕ → X → G} {b : X → G} (hg : StrongLp 2 μ g b) :
    StrongLp 2 μ (fun n x => B (w x) (g n x)) (fun x => B (w x) (b x)) := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨gn, g₀, hLim, hgn, hg₀⟩ := hg
  let w₀ := hw.toLp w
  let T : Lp G 2 μ →L[ℝ] Lp R 2 μ := B.holderL μ ∞ 2 2 w₀
  have hRead (f : Lp G 2 μ) (f₁ : X → G) (hf : (f : X → G) =ᵐ[μ] f₁) :
      (T f : X → R) =ᵐ[μ] fun x => B (w x) (f₁ x) := by
    have h₀ : (T f : X → R) =ᵐ[μ] fun x => B (w₀ x) (f x) := by
      exact B.coeFn_holder (r := 2) w₀ f
    refine h₀.trans ?_
    filter_upwards [hw.coeFn_toLp, hf] with x hx hy
    exact congrArg₂ (fun u v => B u v) hx hy
  exact ⟨fun n => T (gn n), T g₀, (T.continuous.tendsto g₀).comp hLim,
    fun n => hRead (gn n) (g n) (hgn n), hRead g₀ b hg₀⟩

end MeasuredProducts


section FixedChartTransfer

variable {X : Type*} [NormedAddCommGroup X]

private theorem strongLp_by_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (Model 4)}
    {f : ℕ → Model 4 → X} {g : Model 4 → X}
    (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    StrongLp p μ f g :=
  ⟨fun n => (hf n).toLp (f n), hg.toLp g,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr h,
    fun n => (hf n).coeFn_toLp, hg.coeFn_toLp⟩

private theorem compact_continuous_mem_top {C : Set (Model 4)} (hC : IsCompact C)
    {f : Model 4 → X} (hf : ContinuousOn f C) :
    MemLp f ∞ (volume.restrict C) := by
  obtain ⟨M,hM⟩ := hC.bddAbove_image hf.norm
  apply memLp_top_of_bound (hf.aestronglyMeasurable hC.measurableSet) M
  filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with x hx
  exact hM ⟨x,hx,rfl⟩

private theorem strongLp_const {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (Model 4)}
    {g : Model 4 → X} (h : MemLp g p μ) : StrongLp p μ (fun _ => g) g :=
  ⟨fun _ => h.toLp g, h.toLp g, tendsto_const_nhds, fun _ => h.coeFn_toLp, h.coeFn_toLp⟩

private theorem strongLp_replace {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (Model 4)}
    {f f' : ℕ → Model 4 → X} {g g' : Model 4 → X}
    (hf : StrongLp p μ f g) (h₁ : ∀ n, f n =ᵐ[μ] f' n) (h₂ : g =ᵐ[μ] g') :
    StrongLp p μ f' g' := by
  obtain ⟨a,b,hLim,ha,hb⟩ := hf
  exact ⟨a,b,hLim,fun n => (ha n).trans (h₁ n),hb.trans h₂⟩

private theorem strongLp_finite_sum {I : Type*} [Fintype I]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (Model 4)}
    {f : I → ℕ → Model 4 → X} {g : I → Model 4 → X}
    (h : ∀ i, StrongLp p μ (f i) (g i)) :
    StrongLp p μ (fun n x => ∑ i, f i n x) (fun x => ∑ i, g i x) := by
  classical
  have aux (s : Finset I) :
      StrongLp p μ (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact strongLp_const (g := fun _ : Model 4 => (0 : X)) MemLp.zero
    | insert i S hNotMem hInd =>
        simpa only [Finset.sum_insert hNotMem] using strongLp_add (h i) hInd
  exact aux Finset.univ

end FixedChartTransfer


section RealOriginalFrameOps

open CovariantSobolev

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]

private def conjugateReal (F : V ≃ₗᵢ[ℂ] W) (A : V →L[ℂ] V) : W →L[ℝ] W :=
  (F.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((A.restrictScalars ℝ).comp
      (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))

private theorem conjugateReal_apply (F : V ≃ₗᵢ[ℂ] W) (A : V →L[ℂ] V) (x : W) :
    conjugateReal F A x = F (A (F.symm x)) := rfl

end RealOriginalFrameOps

private abbrev FrameOperator := SU2Model →L[ℝ] SU2Model

private def directional (i : Fin 4) (f : Model 4 → FrameOperator) (z : Model 4) : FrameOperator :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)


section ScalarFrameRecoding

variable 
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem strongLp_smul_column {C : Set (Model 4)} (hC : IsCompact C)
    [Fact (1 ≤ (2 : ℝ≥0∞))] {w : Model 4 → F} (hw : ContinuousOn w C)
    {s : ℕ → Model 4 → ℝ} {t : Model 4 → ℝ}
    (h : StrongLp 2 (volume.restrict C) s t) :
    StrongLp 2 (volume.restrict C) (fun n z => s n z • w z) (fun z => t z • w z) := by
  exact strongLp_fixedLeft (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
    (compact_continuous_mem_top hC hw) h

private theorem strongLp_recode {I : Type*} [Fintype I]
    {O C : Set (Model 4)} (hC : IsCompact C) (hCO : C ⊆ O)
    [Fact (1 ≤ (2 : ℝ≥0∞))]
    (w : I → Model 4 → F) (hw : ∀ l, ContinuousOn (w l) O)
    (s : I → ℕ → Model 4 → ℝ) (t : I → Model 4 → ℝ)
    (hs : ∀ l, StrongLp 2 (volume.restrict C) (s l) (t l))
    (f : ℕ → Model 4 → F) (g : Model 4 → F)
    (hf : ∀ n z, z ∈ O → (∑ l, s l n z • w l z) = f n z)
    (hg : ∀ z, z ∈ O → (∑ l, t l z • w l z) = g z) :
    StrongLp 2 (volume.restrict C) f g := by
  have hSum := strongLp_finite_sum (fun l => strongLp_smul_column hC ((hw l).mono hCO) (hs l))
  apply strongLp_replace hSum
  · intro n
    filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with z hz
    exact hf n z (hCO hz)
  · filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with z hz
    exact hg z (hCO hz)

omit [NormedSpace ℝ F] in
private theorem continuousOn_memLp_two {C : Set (Model 4)} (hC : IsCompact C)
    {w : Model 4 → F} (hw : ContinuousOn w C) : MemLp w 2 (volume.restrict C) := by
  let _ : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt hC.measure_lt_top)
  exact (compact_continuous_mem_top hC hw).mono_exponent le_top

end ScalarFrameRecoding


section SmoothFrameReadout

open KnotHolonomy.Dots.Development.GaugeGeometry
open private originalFiberSmooth actualFrame frameVector frameVector_smoothOn
  frameSet frameSet_open frameForward_smoothAt from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G)

private def realFrameSandwich :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    ∀ (c q : ASDGeometry.Complement G), (E.Fiber q →L[ℝ] E.Fiber q) →L[ℝ] FrameOperator := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  intro c q
  let W := actualFrame E c q
  let ahead := W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let back := W.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact (ContinuousLinearMap.compL ℝ SU2Model (E.Fiber q) SU2Model ahead).comp
    ((ContinuousLinearMap.compL ℝ SU2Model (E.Fiber q) (E.Fiber q)).flip back)

set_option linter.style.haveILetI false in
private theorem smooth_realFrame_read :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := E.bundle.normedFiber;
    letI := E.bundle.hermitianFiber;
    letI := E.bundle.realNormedFiber;
    letI := E.bundle.scalarTower;
    letI := E.bundle.totalTopology;
    letI := E.bundle.fiberBundle;
    letI := E.bundle.complexVectorBundle;
    letI := E.bundle.realVectorBundle;
    letI := E.bundle.smoothVectorBundle;
    ∀ (c : P) (U : Set P) (O : Set (Model 4)),
      IsOpen U → O ⊆ (extChartAt (𝓡 4) c).target →
      MapsTo (extChartAt (𝓡 4) c).symm O (U ∩ frameSet E c) →
      ∀ (T : ∀ p : P, E.Fiber p →L[ℝ] E.Fiber p),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FrameOperator)) ∞
        (fun p => (⟨p,T p⟩ : TotalSpace FrameOperator (fun p => E.Fiber p →L[ℝ] E.Fiber p))) U →
      ContDiffOn ℝ ∞ (fun z => realFrameSandwich E c ((extChartAt (𝓡 4) c).symm z)
        (T ((extChartAt (𝓡 4) c).symm z))) O := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := originalFiberSmooth E
  intro c U O hU ht hTo T hT
  let e := extChartAt (𝓡 4) c
  apply (contDiffOn_clm_apply).mpr
  intro v z hz
  let q := e.symm z
  have hq := hTo hz
  have hInv := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c z (ht hz)).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) c).mem_nhds (ht hz)))
  let σ : ASDAdjoint.OriginalSection E := fun p => T p (frameVector E c v p)
  have hσ := (hT q hq.1).contMDiffAt (hU.mem_nhds hq.1)
  have hv := (frameVector_smoothOn E c v q hq.2).contMDiffAt ((frameSet_open E c).mem_nhds hq.2)
  have hs := hσ.clm_bundle_apply hv
  have hRead := (frameForward_smoothAt E c q hq.2 σ ∞ le_rfl hs).comp z hInv
  exact ((contMDiffAt_iff_contDiffAt).mp hRead).contDiffWithinAt

end SmoothFrameReadout


section NativeFrameRecoding

open CovariantSobolev
open private frameSet from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G)

set_option linter.style.haveILetI false in
private theorem literal_slots_strong_in_real_frame :
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 4)]
    {r p : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (incl : ∀ q : P, V q →L[ℝ] (E.Fiber q →L[ℝ] E.Fiber q)),
  ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,FrameOperator)) ∞
    (fun v : TotalSpace F V =>
      (⟨v.proj, incl v.proj v.snd⟩ :
        TotalSpace FrameOperator (fun q => E.Fiber q →L[ℝ] E.Fiber q))) →
  ∀ (c : P) (O : Set (Model 4)),
    O ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) c →
    MapsTo (extChartAt (𝓡 4) c).symm O (frameSet E c) →
  ∀ (C : Set (Model 4)), IsCompact C → C ⊆ O →
  ∀ (β : Fin p → Fin 4) (A : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p),
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))],
  (∀ l, StrongLp 2 (volume.restrict C)
    (fun n => CovariantWeakSobolev.tensorCoefficient F b (A n) c β l)
    (CovariantWeakSobolev.tensorCoefficient F b a c β l)) →
  let read (T : Tensor (n := 4) (V := V) p) (z : Model 4) :=
     let q := (extChartAt (𝓡 4) c).symm z
     realFrameSandwich E c q (incl q (T q (fun j => chartFrame c z (β j))));
  StrongLp 2 (volume.restrict C) (fun n => read (A n)) (read a) := by
  classical
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro F _ _ V _ _ _ _ _ _ r p b incl hIncl c O hO hFrame C hC hCO β A a _ hSlots read
  let e := extChartAt (𝓡 4) c
  let τ := trivializationAt F V c
  haveI : MemTrivializationAtlas τ := inferInstanceAs (MemTrivializationAtlas (trivializationAt F V c))
  let w (l : Fin r) (z : Model 4) : FrameOperator :=
    realFrameSandwich E c (e.symm z) (incl (e.symm z) (τ.localFrame b l (e.symm z)))
  have hw (l : Fin r) : ContDiffOn ℝ ∞ (w l) O := by
    exact smooth_realFrame_read E c τ.baseSet O τ.open_baseSet (fun _ hz => (hO hz).1)
      (fun _ hz => ⟨(hO hz).2,hFrame hz⟩) (fun q => incl q (τ.localFrame b l q))
      (hIncl.comp_contMDiffOn (τ.contMDiffOn_localFrame_baseSet (I := 𝓡 4) ∞ b l))
  have hSum (T : Tensor (n := 4) (V := V) p) (z : Model 4) (hz : z ∈ O) :
      (∑ l, CovariantWeakSobolev.tensorCoefficient F b T c β l z • w l z) = read T z := by
    let q := e.symm z
    let v := T q (fun j => chartFrame c z (β j))
    have hq : q ∈ τ.baseSet := (hO hz).2
    let L := (realFrameSandwich E c q).comp (incl q)
    have hrepr : v = ∑ l, CovariantWeakSobolev.tensorCoefficient F b T c β l z • τ.localFrame b l q := by
      let σ (x : P) : V x := if hx : x = q then hx.symm ▸ v else 0
      have hv : σ q = v := by simp [σ]
      have h := τ.eq_sum_localFrameCoeff_smul (I := 𝓡 4) (b := b) (s := σ) hq
      have hval (l : Fin r) :
          τ.localFrameCoeff (𝓡 4) b l q v =
          CovariantWeakSobolev.tensorCoefficient F b T c β l z := by
        rw [← hv, Trivialization.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 4) (e := τ) (b := b) hq σ l, hv]
        change (b.map (τ.linearEquivAt (R := ℝ) q hq).symm).repr v l = _
        rw [Module.Basis.map_repr]
        rfl
      rw [hv] at h
      simpa only [hval] using h
    have h := congrArg L hrepr
    simpa only [map_sum,map_smul,w,read,L,ContinuousLinearMap.comp_apply] using h.symm
  exact strongLp_recode hC hCO w (fun l => (hw l).continuousOn) _ _ hSlots _ _
    (fun n z hz => hSum (A n) z hz) (fun z hz => hSum a z hz)

end NativeFrameRecoding


section SameAdjointCoreLimits

open CovariantSobolev
open private strongChartLimit strong_chart_of_metric_reads unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

set_option maxHeartbeats 1600000 in
set_option linter.style.haveILetI false in
private theorem same_configuration_has_its_strong_chart_first_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  S.GeometryConditions →
  ∀ (x : S.Configuration),
    ∃ (A : ASDAdjoint.CovariantTensor E 1) (dA : ASDAdjoint.CovariantTensor E 2)
        (s : ℕ → ASDAdjoint.CovariantTensor E 1) (hs : ∀ n, SmoothTensor F (s n)),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 (S.order-1) (fun _ => 1) x A ∧
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val b A dA ∧
      strongChartLimit b s A ∧
      strongChartLimit b (fun n => AdjointFirstCovariantTensor.firstTensor E J g D.val (s n) (hs n)) dA := by
  classical
  intro K disk ν omega S G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  intro g μ Aref D b F W hGeom x
  let order := S.order - 1
  have ho : 0 < order := by
    have hm := hGeom.order_admissible
    omega
  let j₀ : Fin order := ⟨0,ho⟩
  obtain ⟨T,hWeighted,_,hPhys⟩ :=
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hGeom 1 order x
  let coreMap := ASDDomains.jetMap E J S.atlas g μ Aref D 1 order
  have hx : x.val ∈ closure (Set.range coreMap) := x.property
  obtain ⟨v,hv⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hv.1
  have hCore : Tendsto (fun n => coreMap (a n)) atTop (𝓝 x.val) :=
    hv.2.congr fun n => (ha n).symm
  let smooth (n : ℕ) (j : Fin (order+1)) : Tensor (n := 4) (V := W) (tensorRank 1 j.val) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (a n).val.val (a n).val.property.1 j.val
  have hs (n : ℕ) (j : Fin (order+1)) : SmoothTensor F (smooth n j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref D (a n).val.val (a n).val.property.1 j.val
  have hInput (j : Fin (order+1)) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := W) F g q b (T.val j q) = (x.val.ofLp j) q :=
    (unweighted_tensor_readout b g (T.val j) q).symm.trans (hWeighted j q)
  have hSmoothRead (n : ℕ) (j : Fin (order+1)) :
      ∀ᵐ q ∂μ, ((coreMap (a n)).ofLp j) q =
        CFCMetricReadout.originalTensorReadout (V := W) F g q b (smooth n j q) := by
    filter_upwards [((a n).val.property.2 j).coeFn_toLp] with q hq
    change (((a n).val.property.2 j).toLp _) q = _
    rw [hq]
    have hT := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref D (a n).val.val
      (a n).val.property.1 j.val q
    rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value
      (p := tensorRank 1 j.val) F g q b) (smooth n j q)]
    simp only [CovariantSobolev.weightedJet, one_mul]
    congr 1
    funext i
    exact congrArg (fun y : W q => metricFiberCoefficient F b q y i.2)
      (congrFun hT (fun k => metricFrame g q (i.1 k))).symm
  have hStrong (j : Fin (order+1)) : strongChartLimit b (fun n => smooth n j) (T.val j) := by
    let proj : ASDDomains.JetSpace μ 1 order →L[ℝ]
        Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ :=
      PiLp.proj 2 _ j
    have hL : Tendsto (fun n => (coreMap (a n)).ofLp j) atTop (𝓝 (x.val.ofLp j)) :=
      (proj.continuous.tendsto x.val).comp hCore
    apply strong_chart_of_metric_reads S hGeom _ _ _ _ hL (fun n => hs n j)
    intro n
    filter_upwards [hSmoothRead n j] with q hq
    rw [map_sub, ← hq, hInput j q]
  refine ⟨T.val j₀.castSucc,T.val j₀.succ,fun n => smooth n j₀.castSucc,
    fun n => hs n j₀.castSucc, ?_, T.property.2.1 j₀, hStrong j₀.castSucc, ?_⟩
  · let A₀ : ASDAdjoint.CovariantTensor E 1 := T.val 0
    have hscale : (fun q : P => (1 : ℝ) • A₀ q) = A₀ :=
      funext fun q => one_smul ℝ (A₀ q)
    have hslot : A₀ = T.val j₀.castSucc := rfl
    have hReal := hPhys (fun _ => 1)
    change ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 order (fun _ => 1) x
      (fun q : P => (1 : ℝ) • A₀ q) at hReal
    exact (hscale.trans hslot) ▸ hReal
  · have step (n : ℕ) :
        AdjointFirstCovariantTensor.firstTensor E J g D.val (smooth n j₀.castSucc) (hs n j₀.castSucc) =
          smooth n j₀.succ := by
      change AdjointFirstCovariantTensor.firstTensor E J g D.val
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (a n).val.val (a n).val.property.1 0) _ =
          AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (a n).val.val (a n).val.property.1 (0 + 1)
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    simpa only [step] using hStrong j₀.succ

end SameAdjointCoreLimits


section GaugeChartLimits

open CovariantSobolev PositiveWeakJetLimits EndPositiveJetLimitRecovery
open private first_metric_read_injective smooth_first_is_native_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

open private originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

set_option maxHeartbeats 1650000 in
set_option linter.style.haveILetI false in
private theorem same_gauge_has_its_strong_chart_first_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let m := S.order;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let R (v : Core) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val);
  let first (v : Core) := EndHigherCovariantJets.smoothEndJetTensor E H g A D (R v) v.property.2.1 1;
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩;
  let ChartStrong {p : ℕ} (u : ℕ → Tensor p) (U : Tensor p) :=
    ∀ (a : P) (β : Fin p → Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) a →
      StrongLp 2 (volume.restrict C)
        (fun n => CovariantWeakSobolev.tensorCoefficient F b (u n) a β l)
        (CovariantWeakSobolev.tensorCoefficient F b U a β l);
  S.GeometryConditions →
  ∀ (x : S.Gauge) (T : ASDWeightedGauge.WeakJets E m) (hm : 0 < m),
    ASDWeightedGauge.WeakJetRealization E H g μ A D m x.val.1 x.val.2 T →
    ∃ s : ℕ → Core,
      ChartStrong (fun n => R (s n)) (ASDWeightedGauge.gaugeTensor E x.val.1) ∧
      ChartStrong (fun n => first (s n)) (T ⟨1,by omega⟩) := by
  classical
  intro K disk ν omega S G P E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  intro g μ A D m F V b Core Tensor R first
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro ChartStrong hGeom x T hm hReal
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨v,K,_,_,hv,hK,_,_,_⟩ :=
    GaugeZeroWeakStep.actualGauge_all_weakDerivatives E H S.atlas g μ A D m hGeom.volume x
  have hFirstEq : ∀ᵐ q ∂μ, (fun q => EndTensorBorelInverse.pointInverse E H (p := 1) g
      standardEndBasis q (K j q)) q = T j.succ q := by
    filter_upwards [(hK j).2.1, hReal.2.2 j] with q hq hq'
    let B : Tensor 1 := fun p => EndTensorBorelInverse.pointInverse E H (p := 1) g
      standardEndBasis p (K j p)
    let W : Tensor 1 := T j.succ
    have hr : CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g b (fun _ => 1) B q =
        CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g b (fun _ => 1) W q :=
      hq.trans hq'.symm
    change B q = W q
    apply first_metric_read_injective g b q
    simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul] at hr ⊢
    exact hr
  refine ⟨v,?_,?_⟩
  · intro a β l C hC hsub
    obtain ⟨hf₀,hf,hConv⟩ :=
      GaugeZeroJetCompactLimit.gauge_zero_chart_compact_l2 E H S.atlas g μ A D m x v hv a C hC hsub β l
    exact strongLp_by_eLpNorm hf hf₀ hConv
  intro a β l C hC hs
  let readN (n : ℕ) := coreNativeLp E H S.atlas g μ A D m
    ASDWeightedGauge.endCoefficientDimension standardEndBasis (v n) j
  let ext (k : Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDWeightedGauge.endCoefficientDimension) 0 1) 2 μ) :=
    chartCoefficientExtension E H g standardEndBasis b k a β l
  have hMem (k) : MemLp (ext k) 2 (volume.restrict C) :=
    chartExtension_memLp E H g μ hGeom.volume standardEndBasis b a β l C hC hs k
  obtain ⟨c,hc,hBound⟩ :=
    chartExtension_lebesgue_eLpNorm_bound E H g μ hGeom.volume standardEndBasis b a β l C hC hs
  have hDist : Tendsto (fun n => edist (readN n) (K j)) atTop (𝓝 0) := by
    simpa only [edist_self] using ((hK j).1.edist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => K j) atTop (𝓝 (K j))))
  have hNorm : Tendsto (fun n => eLpNorm (ext (readN n) - ext (K j)) 2 (volume.restrict C))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((ENNReal.continuous_const_mul hc).tendsto 0).comp hDist) (fun _ => bot_le)
    intro n
    exact hBound _ _
  have hConv := strongLp_by_eLpNorm (fun n => hMem (readN n)) (hMem (K j)) hNorm
  refine strongLp_replace hConv (fun n =>
    coreNativeLp_chartCoefficient_ae E H S.atlas g μ A D m hGeom.volume (v n) j a β l C hC hs) ?_
  have hNative := chartCoefficientExtension_ae_restrict E H g standardEndBasis b (K j) a β l C hC hs
  refine hNative.trans ?_
  have hPull := originalCompactChart_aeFromMetricVolume G g μ hGeom.volume a C hC
    (fun z hz => (hs hz).1) _ hFirstEq
  filter_upwards [hPull] with z hz
  let y := (extChartAt (𝓡 4) a).symm z
  let Y := fun k : Fin 1 => chartFrame a z (β k)
  exact congrArg (fun Q : TangentSpace (𝓡 4) y [×1]→L[ℝ] V y =>
    b.repr ((trivializationAt F V a) ⟨y,Q Y⟩).2 l) hz

end GaugeChartLimits


section PointOrdinaryDerivative

open CovariantSobolev ContinuousLinearMap
open KnotHolonomy.Dots.Development.GaugeGeometry
open private originalFiberSmooth actualFrame frameVector frameVector_smoothOn
  frameSet frameSet_open frameForward_smoothAt globalize_original_section from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameRealCoefficient reference_native_connection_in_frame frameRead coordinateConnection from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G)

set_option maxHeartbeats 650000 in
set_option linter.style.haveILetI false in
private theorem smooth_frame_ordinary_derivative :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := E.bundle.normedFiber;
    letI := E.bundle.hermitianFiber;
    letI := E.bundle.realNormedFiber;
    letI := E.bundle.scalarTower;
    letI := E.bundle.totalTopology;
    letI := E.bundle.fiberBundle;
    letI := E.bundle.complexVectorBundle;
    letI := E.bundle.realVectorBundle;
    letI := E.bundle.smoothVectorBundle;
    ∀ (Aref : ASDConfiguration.SmoothSU2Connection E) (c : P)
      (Op : ∀ p : P, E.Fiber p →L[ℂ] E.Fiber p)
      (dOp : ∀ p : P, TangentSpace (𝓡 4) p → (E.Fiber p →L[ℂ] E.Fiber p)),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FrameOperator)) ∞
      (fun q => (⟨q,(Op q).restrictScalars ℝ⟩ :
        TotalSpace FrameOperator (fun q => E.Fiber q →L[ℝ] E.Fiber q))) →
    (∀ (σ : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (p : P) (v : TangentSpace (𝓡 4) p),
      dOp p v (σ p) = Aref.val.val (fun y => Op y (σ y)) p v - Op p (Aref.val.val σ p v)) →
    let e := extChartAt (𝓡 4) c;
    let O := e.target ∩ e.symm ⁻¹' frameSet E c;
    let read (z : Model 4) := conjugateReal (actualFrame E c (e.symm z)) (Op (e.symm z));
    let Γ := referenceFrameRealCoefficient E Aref c e.symm;
    ∀ (z : Model 4), z ∈ O → ∀ i : Fin 4,
      let v := EuclideanSpace.basisFun (Fin 4) ℝ i;
      let q := e.symm z;
      directional i read z =
        conjugateReal (actualFrame E c q) (dOp q (chartFrame c z i)) -
          (Γ z v * read z - read z * Γ z v) := by
  classical
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := originalFiberSmooth E
  intro Aref c Op dOp hHom hAction e O read Γ
  let A := Aref.val.val
  let S₀ := frameSet E c
  have hS₀ : IsOpen S₀ := frameSet_open E c
  have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) c) hS₀
  have hApplication (σ : ASDAdjoint.OriginalSection E)
      (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.Fiber)) S₀) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p,Op p (σ p)⟩ : TotalSpace SU2Model E.Fiber)) S₀ := by
    intro p hp
    exact ((hHom p).clm_bundle_apply ((hσ p hp).contMDiffAt (hS₀.mem_nhds hp))).contMDiffWithinAt
  have hRead : ContDiffOn ℝ ∞ read O :=
    smooth_realFrame_read E c Set.univ O isOpen_univ inter_subset_left
      (fun _ hz => ⟨mem_univ _,hz.2⟩) _ hHom.contMDiffOn
  intro z hz i v q
  have hAt : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c z hz.1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) c).mem_nhds hz.1))
  have hInv : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z).IsInvertible := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hz.1)
  let W := actualFrame E c q
  let X := nativeChartCoordinateField (𝓡 4) c v
  have hX : X q = chartFrame c z i := nativeChartCoordinateField_inverseChart (𝓡 4) c v hz.1
  have hPull : _root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) e.symm X z = v := by
    let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
    let C := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z
    have hCV : C (L.symm v) = X q := hX.symm
    change L (C.inverse (X q)) = v
    rw [hInv.inverse_apply_eq.mpr hCV.symm, L.apply_symm_apply]
  have hreadDiff := ((hRead z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  ext s : 1
  obtain ⟨σ,hσ,hGerm⟩ := globalize_original_section E S₀ hS₀ (frameVector E c s)
    (frameVector_smoothOn E c s) q hz.2
  let Tσ : ASDAdjoint.OriginalSection E := fun p => Op p (σ p)
  have hAG := reference_native_connection_in_frame E Aref c e.symm z hz.2
    (hAt.mdifferentiableAt (by simp)) hInv X σ hσ.contMDiffOn
  have hATG := reference_native_connection_in_frame E Aref c e.symm z hz.2
    (hAt.mdifferentiableAt (by simp)) hInv X Tσ (hApplication σ hσ.contMDiffOn)
  unfold coordinateConnection at hAG hATG
  rw [hPull] at hAG hATG
  have hNear : ∀ᶠ x in 𝓝 z, σ (e.symm x) = frameVector E c s (e.symm x) :=
    hAt.continuousAt.tendsto.eventually hGerm
  have hg₁ : frameRead E c e.symm σ =ᶠ[𝓝 z] fun _ => s := by
    filter_upwards [hNear] with x hx
    change actualFrame E c (e.symm x) (σ (e.symm x)) = s
    rw [hx]
    exact (actualFrame E c (e.symm x)).apply_symm_apply s
  have hg₂ : frameRead E c e.symm Tσ =ᶠ[𝓝 z] fun y => read y s := by
    filter_upwards [hNear] with x hx
    change actualFrame E c (e.symm x) (Op (e.symm x) (σ (e.symm x))) = _
    rw [hx]
    rfl
  have hValue₁ := hg₁.eq_of_nhds
  have hValue₂ := hg₂.eq_of_nhds
  rw [hg₁.fderiv_eq, fderiv_const_apply, zero_apply, zero_add, hValue₁] at hAG
  rw [hg₂.fderiv_eq,hValue₂] at hATG
  have hEval : fderiv ℝ (fun y => read y s) z v = directional i read z s := by
    rw [fderiv_clm_apply hreadDiff (differentiableAt_const s)]
    simp [directional,v]
  rw [hEval] at hATG
  have hσq : σ q = W.symm s :=
    mem_of_mem_nhds (x := q) (s := {p : P | σ p = frameVector E c s p}) hGerm
  change W (A σ q (X q)) = Γ z v s at hAG
  change W (A Tσ q (X q)) = directional i read z s + Γ z v (read z s) at hATG
  have hAct := congrArg W (hAction σ hσ q (X q))
  rw [map_sub] at hAct
  change W (dOp q (X q) (σ q)) =
    W (A Tσ q (X q)) - W (Op q (A σ q (X q))) at hAct
  have hOp : W (Op q (A σ q (X q))) = read z (W (A σ q (X q))) := by
    change _ = W (Op q (W.symm (W (A σ q (X q)))))
    rw [W.symm_apply_apply]
  rw [hOp,hAG,hATG,hX,hσq] at hAct
  change directional i read z s = W (dOp q (chartFrame c z i) (W.symm s)) -
    (Γ z v (read z s) - read z (Γ z v s))
  rw [hAct]
  abel

end PointOrdinaryDerivative


section AdjointOrdinaryRows

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open private actualFrame frameSet frameSet_open from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameRealCoefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

set_option maxHeartbeats 650000 in
set_option linter.style.haveILetI false in
private theorem smooth_adjoint_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  ∀ (a : ASDAdjoint.CovariantTensor E 1) (ha : SmoothTensor ASDAdjoint.AdjointModel a)
    (c : P) (j : Fin 4),
  let e := extChartAt (𝓡 4) c;
  let O := e.target ∩ e.symm ⁻¹' frameSet E c;
  let r (i : Fin 4) (z : Model 4) := referenceFrameRealCoefficient E S.reference c e.symm z
    (EuclideanSpace.basisFun (Fin 4) ℝ i);
  let A (k : Fin 4) (z : Model 4) :=
    conjugateReal (actualFrame E c (e.symm z)) (ASDAdjoint.AdjointFiber.toEnd _
      (a (e.symm z) ![chartFrame c z k]));
  let d := AdjointFirstCovariantTensor.firstTensor E J S.metricData.metric S.nativeAdjoint.val a ha;
  ContDiffOn ℝ ∞ (A j) O ∧
  ∀ (z : Model 4), z ∈ O → ∀ i : Fin 4,
    directional i (A j) z =
      conjugateReal (actualFrame E c (e.symm z)) (ASDAdjoint.AdjointFiber.toEnd _
        (d (e.symm z) ![chartFrame c z i,chartFrame c z j])) +
      (∑ k : Fin 4, christoffel S.metricData.metric c z k i j • A k z) -
      (r i z * A j z - A j z * r i z) := by
  classical
  intro K disk ν omega S G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro a ha c j e O r A d
  let g := S.metricData.metric
  let Y (k : Fin 4) := nativeChartCoordinateField (𝓡 4) c (EuclideanSpace.basisFun (Fin 4) ℝ k)
  let σ : ASDAdjoint.Section E := fun p => a p (fun _ => Y j p)
  have hY (k : Fin 4) (p : P) (hp : p ∈ e.source) :
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Y k x⟩ : TangentBundle (𝓡 4) P)) p :=
    LeviCivitaSmooth.coordinateField_smoothAt c (EuclideanSpace.basisFun (Fin 4) ℝ k) hp
  have hYz (k : Fin 4) {z : Model 4} (hz : z ∈ e.target) :
      Y k (e.symm z) = chartFrame c z k :=
    nativeChartCoordinateField_inverseChart (𝓡 4) c (EuclideanSpace.basisFun (Fin 4) ℝ k) hz
  have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun p => (⟨p,σ p⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) e.source := by
    exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha e.source
      (isOpen_extChartAt_source c) (fun _ : Fin 1 => Y j)
      (fun _ p hp => (hY j p hp).contMDiffWithinAt)
  have hRead (z : Model 4) (hz : z ∈ O) :
      realFrameSandwich E c (e.symm z) ((ASDAdjoint.AdjointFiber.toEnd _ (σ (e.symm z))).restrictScalars ℝ) =
      A j z := by
    change conjugateReal (actualFrame E c (e.symm z)) (ASDAdjoint.AdjointFiber.toEnd _
      (a (e.symm z) (fun _ => Y j (e.symm z)))) = A j z
    rw [hYz j hz.1]
    congr 3
    funext l
    fin_cases l
    rfl
  have hSmooth := smooth_realFrame_read E c e.source O (isOpen_extChartAt_source c)
    inter_subset_left (fun z hz => ⟨e.map_target hz.1,hz.2⟩)
    (fun p => (ASDAdjoint.AdjointFiber.toEnd _ (σ p)).restrictScalars ℝ)
    (J.inclusion_smooth.comp_contMDiffOn hσ)
  refine ⟨hSmooth.congr (fun z hz => (hRead z hz).symm),?_⟩
  intro z hz i
  let q := e.symm z
  have hq : q ∈ e.source := e.map_target hz.1
  let X : Fin 2 → VectorField (n := 4) (M := P) := ![Y i,Y j]
  have hX (k : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p, X k p⟩ : TangentBundle (𝓡 4) P)) q := by
    fin_cases k
    · exact (hY i q hq).mdifferentiableAt (by simp)
    · exact (hY j q hq).mdifferentiableAt (by simp)
  have hstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
    E J g S.nativeAdjoint.val a ha q X hX
  have hSlot (w : VectorField (n := 4) (M := P)) :
      Function.update (fun _ : Fin 1 => Y j) 0 w = fun _ => w := by
    funext k
    fin_cases k
    simp
  have hEval : (fun k : Fin 2 => X k q) = ![chartFrame c z i,chartFrame c z j] := by
    funext k
    fin_cases k
    · exact hYz i hz.1
    · exact hYz j hz.1
  rw [hEval] at hstep
  have hNative : S.nativeAdjoint.val σ q (Y i q) =
      d q ![chartFrame c z i,chartFrame c z j] + a q ![leviCivitaFormula g (Y j) (Y i) q] := by
    have hTail : (fun k : Fin 1 => X k.succ) = fun _ => Y j := by
      funext k
      fin_cases k
      rfl
    have hZeroX : X 0 = Y i := rfl
    have hTailZero : X (Fin.succ (0 : Fin 1)) = Y j := rfl
    have hCopy (v : TangentSpace (𝓡 4) q) :
        (fun _ : Fin 1 => v) = ![v] := by
      funext k
      fin_cases k
      rfl
    have hxEval : (fun p : P => a p (fun k : Fin 1 => X k.succ p)) = σ := by
      funext p
      exact congrArg (a p) (funext fun k => congrFun (congrFun hTail k) p)
    unfold CovariantSobolev.covariantStep at hstep
    simp only [Fin.sum_univ_one] at hstep
    change S.nativeAdjoint.val (fun p : P => a p (fun k : Fin 1 => X k.succ p)) q (X 0 q) -
      a q (fun k => Function.update (fun l : Fin 1 => X l.succ) 0
        (leviCivitaFormula g (X (Fin.succ (0 : Fin 1))) (X 0)) k q) = _ at hstep
    rw [hxEval,hZeroX,hTailZero,hTail,hSlot,hCopy] at hstep
    exact eq_add_of_sub_eq hstep
  have hLC := EndTensorChartWeakGreen.chartCoordinate_leviCivita g c z hz.1 i j
  have hLCslot : a q ![leviCivitaFormula g (Y j) (Y i) q] =
      ∑ k : Fin 4, christoffel g c z k i j • a q ![chartFrame c z k] := by
    let R := (a q).toMultilinearMap.toLinearMap (fun _ : Fin 1 => chartFrame c z j) 0
    have hR (v : TangentSpace (𝓡 4) q) : R v = a q ![v] := by
      change (a q) (Function.update _ _ v) = _
      congr 1
      funext l
      fin_cases l
      simp
    calc
      _ = R (leviCivitaFormula g (Y j) (Y i) q) := (hR _).symm
      _ = R (∑ k : Fin 4, christoffel g c z k i j • chartFrame c z k) := congrArg R hLC
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [R.map_smul, hR]
  obtain ⟨σg,hσg,hσeq⟩ := original_local_smooth_section_has_global_germ
    (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) e.source
    (isOpen_extChartAt_source c) q hq σ hσ
  have hD := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hσg q).mdifferentiableAt (by simp))
    (((hσ q hq).contMDiffAt ((isOpen_extChartAt_source c).mem_nhds hq)).mdifferentiableAt (by simp))
    Filter.univ_mem hσeq
  have hHom := J.inclusion_smooth.comp hσg
  have hPoint := smooth_frame_ordinary_derivative E S.reference c
    (fun p => ASDAdjoint.AdjointFiber.toEnd _ (σg p))
    (fun p v => ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val σg p v))
    hHom (fun s hs p v => S.nativeAdjoint.property.2 σg s hσg hs p v) z hz i
  have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) (frameSet_open E c)
  have hφ := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c z hz.1).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) c).mem_nhds hz.1)).continuousAt
  have hGerm : (fun y => conjugateReal (actualFrame E c (e.symm y)) (ASDAdjoint.AdjointFiber.toEnd _
      (σg (e.symm y)))) =ᶠ[𝓝 z] A j := by
    filter_upwards [hφ.tendsto.eventually hσeq,hO.mem_nhds hz] with y hy hyO
    rw [hy]
    exact hRead y hyO
  have hEqDiff : directional i (fun y => conjugateReal (actualFrame E c (e.symm y))
      (ASDAdjoint.AdjointFiber.toEnd _ (σg (e.symm y)))) z = directional i (A j) z := by
    unfold directional
    rw [hGerm.fderiv_eq]
  let w : Model 4 → FrameOperator := fun y => conjugateReal (actualFrame E c (e.symm y))
    (ASDAdjoint.AdjointFiber.toEnd _ (σg (e.symm y)))
  change directional i w z = conjugateReal (actualFrame E c q)
    (ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val σg q (chartFrame c z i))) -
      (r i z * w z - w z * r i z) at hPoint
  have hValue : w z = A j z := hGerm.eq_of_nhds
  have hNS : S.nativeAdjoint.val σg q (chartFrame c z i) =
      d q ![chartFrame c z i,chartFrame c z j] +
        ∑ k : Fin 4, christoffel g c z k i j • a q ![chartFrame c z k] := by
    calc
      _ = S.nativeAdjoint.val σ q (chartFrame c z i) := DFunLike.congr_fun hD _
      _ = S.nativeAdjoint.val σ q (Y i q) :=
        congrArg (S.nativeAdjoint.val σ q) (hYz i hz.1).symm
      _ = _ := hNative.trans (congrArg (fun v => d q ![chartFrame c z i,chartFrame c z j] + v) hLCslot)
  rw [show directional i w z = _ from hEqDiff, hValue, hNS] at hPoint
  let L := (realFrameSandwich E c q).comp (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q))
  change directional i (A j) z = L (_ + ∑ k : Fin 4, christoffel g c z k i j • _) - _ at hPoint
  change directional i (A j) z =
    L (d q ![chartFrame c z i,chartFrame c z j]) +
    (∑ k : Fin 4, christoffel g c z k i j • L (a q ![chartFrame c z k])) -
      (r i z * A j z - A j z * r i z)
  simpa only [map_add,map_sum,map_smul] using hPoint

end AdjointOrdinaryRows


open CovariantSobolev ContinuousLinearMap
open private strongChartLimit smooth_coefficient_locallyL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private referenceFrameRealCoefficient referenceFrameCoefficient reference_frame_coefficients_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private actualFrame frameSet frameSet_open gammaForm gamma frameColumn from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_first_is_native_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

private theorem strong_commutator {C : Set (Model 4)} (hC : IsCompact C)
    [Fact (1 ≤ (2 : ℝ≥0∞))] {r : Model 4 → FrameOperator} (hr : ContinuousOn r C)
    {a : ℕ → Model 4 → FrameOperator} {a₀ : Model 4 → FrameOperator}
    (h : StrongLp 2 (volume.restrict C) a a₀) :
    StrongLp 2 (volume.restrict C) (fun n z => r z * a n z - a n z * r z)
      (fun z => r z * a₀ z - a₀ z * r z) := by
  let L := ContinuousLinearMap.compL ℝ SU2Model SU2Model SU2Model
  have hFixed := compact_continuous_mem_top hC hr
  exact strongLp_sub (strongLp_fixedLeft L hFixed h)
    (strongLp_fixedLeft L.flip hFixed h)

set_option maxHeartbeats 2200000 in
set_option linter.style.haveILetI false in
theorem the_same_original_weak_first_jets_have_their_ordinary_frame_approximation :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
  let m := S.order;
  let L := ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model;
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩;
  let Strong (C : Set (Model 4)) (f : ℕ → Model 4 → L) (f₀ : Model 4 → L) :=
    let μC := (volume : Measure (Model 4)).restrict C;
    ∃ (v : ℕ → Lp L 2 μC) (v₀ : Lp L 2 μC),
      Tendsto v atTop (𝓝 v₀) ∧ (∀ n, (v n : Model 4 → L) =ᵐ[μC] f n) ∧
      (v₀ : Model 4 → L) =ᵐ[μC] f₀;
  let Δ (i : Fin 4) (f : Model 4 → L) (z : Model 4) :=
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i);
  let Approx (O : Set (Model 4)) (f : Model 4 → L) (df : Fin 4 → Model 4 → L) :=
    ∃ s : ℕ → Model 4 → L,
      (∀ n, ContDiffOn ℝ ∞ (s n) O) ∧
      (∀ C : Set (Model 4), IsCompact C → C ⊆ O → Strong C s f) ∧
      ∀ i : Fin 4, ∀ C : Set (Model 4), IsCompact C → C ⊆ O →
        Strong C (fun n => Δ i (s n)) (df i);
  ∀ (x : S.Configuration) (u : S.Gauge) (T : ASDWeightedGauge.WeakJets E m) (hm : 0 < m),
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T →
    ∃ (A : ASDAdjoint.CovariantTensor E 1) (dA : ASDAdjoint.CovariantTensor E 2),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x A ∧
      CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis A dA ∧
      ∀ c : P,
        let e := extChartAt (𝓡 4) c;
        let q := e.symm;
        let O := e.target ∩ q ⁻¹' ((Subtype.val ⁻¹'
          KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.frameDomain E c.val) ∩
          (trivializationAt ad (ASDAdjoint.Fiber E) c).baseSet ∩
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).baseSet);
        let W := fun x : P =>
          KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame E c.val x.val;
        let X := chartFrame c;
        let read (z : Model 4) (B : E.Fiber (q z) →L[ℂ] E.Fiber (q z)) : L :=
          ((W (q z)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
            ((B.restrictScalars ℝ).comp
              ((W (q z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ));
        let r (i : Fin 4) (z : Model 4) : L :=
          (LinearMap.toContinuousLinearMap
            ((((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ))
              (fun j => W (q z) (Aref
                (fun y : P => (W y).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))
                (q z) (X z i))))).restrictScalars ℝ;
        let a (j : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.AdjointFiber.toEnd _ (A (q z) ![X z j]));
        let da (i j : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.AdjointFiber.toEnd _ (dA (q z) ![X z i,X z j]));
        let b (i j : Fin 4) (z : Model 4) := ∑ k : Fin 4, CovariantSobolev.christoffel g c z k i j • a k z;
        let U (z : Model 4) := read z (u.val.1.map (q z)).toContinuousLinearMap;
        let D (i : Fin 4) (z : Model 4) := read z
          (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) ![X z i]));
        (∀ j : Fin 4, Approx O (fun z => r j z + a j z)
          (fun i z => Δ i (r j) z + da i j z + b i j z - (r i z * a j z - a j z * r i z))) ∧
        Approx O U (fun i z => D i z - (r i z * U z - U z * r i z)) := by

  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro m L
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro Strong Δ Approx x u T hm hT
  obtain ⟨A,dA,s,hs,hA,hdA,hS,hFirstStrong⟩ := same_configuration_has_its_strong_chart_first_slots S hGeom x
  obtain ⟨v,hV,hDV⟩ := same_gauge_has_its_strong_chart_first_slots S hGeom u T hm hT
  refine ⟨A,dA,hA,hdA,?_⟩
  intro c e q O W X read r a da b U D
  let JF := ASDAdjoint.Fiber E
  let EF := ASDWeightedGauge.EndFiber E
  let en := ASDWeightedGauge.EndModel
  let left (p : P) := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber p)
  let right (p : P) : EF p →L[ℝ] (E.Fiber p →L[ℝ] E.Fiber p) :=
    (ContinuousLinearMap.restrictScalarsL ℂ (E.Fiber p) (E.Fiber p) ℝ ℝ).comp
      ((ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber p)).toContinuousLinearMap.restrictScalars ℝ)
  let O' := e.target ∩ q ⁻¹' frameSet E c
  have hO'O : O ⊆ O' := fun _ hz => ⟨hz.1,hz.2.1.1⟩
  have hO' : IsOpen O' :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c) (frameSet_open E c)
  have hAO : O ⊆ CovariantWeakSobolev.chartDomain (n := 4) ad (V := JF) c :=
    fun _ hz => ⟨hz.1,hz.2.1.2⟩
  have hEO : O ⊆ CovariantWeakSobolev.chartDomain (n := 4) en (V := EF) c :=
    fun _ hz => ⟨hz.1,hz.2.2⟩
  let vdir (i : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i
  let Γ := referenceFrameRealCoefficient E S.reference c q
  have hΓ (i : Fin 4) : r i = fun z => Γ z (vdir i) := by
    funext z
    rfl
  have hr (i : Fin 4) : ContDiffOn ℝ ∞ (r i) O' := by
    rw [hΓ]
    have h := reference_frame_coefficients_smooth E S.reference c q O' hO'
      ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c).mono inter_subset_left)
      (fun _ hz => hz.2)
    have hR : ContDiff ℝ ∞ (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ) :=
      (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).contDiff
    exact hR.comp_contDiffOn (h.clm_apply contDiffOn_const)
  have hdr (i j : Fin 4) : ContDiffOn ℝ ∞ (directional i (r j)) O' :=
    ((hr j).fderiv_of_isOpen hO' (by simp)).clm_apply contDiffOn_const
  have slotOne (z : Model 4) (i : Fin 4) :
      (fun k : Fin 1 => X z (![i] k)) = ![X z i] := by
    funext k
    fin_cases k
    rfl
  let s₁ (n : ℕ) := AdjointFirstCovariantTensor.firstTensor E J g Dref.val (s n) (hs n)
  have hs₁ (n : ℕ) : SmoothTensor ad (s₁ n) :=
    AdjointFirstTensorSmooth.firstTensor_smooth E J g Dref.val (s n) (hs n)
      (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Aref Dref)
  let an (n : ℕ) (j : Fin 4) (z : Model 4) := read z (ASDAdjoint.AdjointFiber.toEnd _
    (s n (q z) ![X z j]))
  let dan (n : ℕ) (i j : Fin 4) (z : Model 4) := read z (ASDAdjoint.AdjointFiber.toEnd _
    (s₁ n (q z) ![X z i,X z j]))
  have hJslots {p : ℕ} (w : ℕ → Tensor (n := 4) (V := JF) p) (hw : ∀ n, SmoothTensor ad (w n))
      (w₀ : Tensor (n := 4) (V := JF) p) (h : strongChartLimit ASDDomains.coefficientBasis w w₀)
      (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) (β : Fin p → Fin 4) :=
    literal_slots_strong_in_real_frame E ASDDomains.coefficientBasis left J.inclusion_smooth
      c O hAO (fun _ hz => hz.2.1.1) C hC hCO β w w₀ (fun l => by
        obtain ⟨hm₀,hlim⟩ := h c β l C hC (hCO.trans hAO)
        exact strongLp_by_eLpNorm
          (fun n => smooth_coefficient_locallyL2 ASDDomains.coefficientBasis (w n) (hw n)
            c β l C hC (hCO.trans hAO)) hm₀ hlim)
  have hAS (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) (j : Fin 4) :
      StrongLp 2 (volume.restrict C) (fun n => an n j) (a j) := by
    have h := hJslots s hs A hS C hC hCO ![j]
    refine strongLp_replace h (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · change read z (ASDAdjoint.AdjointFiber.toEnd _ (s n (q z) (fun k : Fin 1 => X z (![j] k)))) = an n j z
      rw [slotOne]
    · change read z (ASDAdjoint.AdjointFiber.toEnd _ (A (q z) (fun k : Fin 1 => X z (![j] k)))) = a j z
      rw [slotOne]
  have hDS (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) (i j : Fin 4) :
      StrongLp 2 (volume.restrict C) (fun n => dan n i j) (da i j) := by
    have h := hJslots s₁ hs₁ dA hFirstStrong C hC hCO ![i,j]
    have hidx (z : Model 4) : (fun k : Fin 2 => X z (![i,j] k)) = ![X z i,X z j] := by
      funext k
      fin_cases k <;> rfl
    refine strongLp_replace h (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · change read z (ASDAdjoint.AdjointFiber.toEnd _ (s₁ n (q z) (fun k : Fin 2 => X z (![i,j] k)))) = dan n i j z
      rw [hidx]
    · change read z (ASDAdjoint.AdjointFiber.toEnd _ (dA (q z) (fun k : Fin 2 => X z (![i,j] k)))) = da i j z
      rw [hidx]
  let Gₙ (n : ℕ) : ASDWeightedGauge.EndSection E := fun p => ((v n).val.map p).toContinuousLinearMap
  let TT (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val)
  let dTT (n : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g Aref S.nativeEnd (TT n)
    (v n).property.2.1 1
  let Un (n : ℕ) (z : Model 4) := read z ((v n).val.map (q z)).toContinuousLinearMap
  let Dn (n : ℕ) (i : Fin 4) (z : Model 4) :=
    read z (ASDAdjoint.FrobeniusEnd.toEnd _ (dTT n (q z) ![X z i]))
  have hUS (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) :
      StrongLp 2 (volume.restrict C) Un U :=
    literal_slots_strong_in_real_frame E ASDWeightedGauge.endCoefficientBasis right H.inclusion_smooth
      c O hEO (fun _ hz => hz.2.1.1) C hC hCO Fin.elim0 TT
      (ASDWeightedGauge.gaugeTensor E u.val.1) (fun l => hV c Fin.elim0 l C hC (hCO.trans hEO))
  have hUDS (C : Set (Model 4)) (hC : IsCompact C) (hCO : C ⊆ O) (i : Fin 4) :
      StrongLp 2 (volume.restrict C) (fun n => Dn n i) (D i) := by
    have h := literal_slots_strong_in_real_frame E ASDWeightedGauge.endCoefficientBasis right H.inclusion_smooth
      c O hEO (fun _ hz => hz.2.1.1) C hC hCO ![i] dTT
      (T ⟨1,by omega⟩) (fun l => hDV c ![i] l C hC (hCO.trans hEO))
    refine strongLp_replace h (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · change read z (ASDAdjoint.FrobeniusEnd.toEnd _ (dTT n (q z) (fun k : Fin 1 => X z (![i] k)))) = Dn n i z
      rw [slotOne]
    · change read z (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ (q z) (fun k : Fin 1 => X z (![i] k)))) = D i z
      rw [slotOne]
  have hGaugeSmooth (n : ℕ) := smooth_first_is_native_derivative S (v n).val (v n).property.2.1
  have hGaugeHom (n : ℕ) := H.inclusion_smooth.comp (hGaugeSmooth n).1
  have hUnSmooth (n : ℕ) : ContDiffOn ℝ ∞ (Un n) O' :=
    smooth_realFrame_read E c univ O' isOpen_univ inter_subset_left
      (fun _ hz => ⟨mem_univ _,hz.2⟩) _ (hGaugeHom n).contMDiffOn
  constructor
  · intro j
    let seq (n : ℕ) (z : Model 4) := r j z + an n j z
    have hN (n : ℕ) := smooth_adjoint_rows S (s n) (hs n) c j
    refine ⟨seq,fun n => ((hr j).add (hN n).1).mono hO'O,?_,?_⟩
    · intro C hC hCO
      exact strongLp_add (strongLp_const (continuousOn_memLp_two hC ((hr j).continuousOn.mono
        (hCO.trans hO'O)))) (hAS C hC hCO j)
    · intro i C hC hCO
      have hv : StrongLp 2 (volume.restrict C)
          (fun n z => ∑ k : Fin 4, christoffel g c z k i j • an n k z)
          (b i j) := by
        exact strongLp_finite_sum (fun k : Fin 4 => strongLp_fixedLeft
          (ContinuousLinearMap.lsmul ℝ ℝ (E := FrameOperator))
          (compact_continuous_mem_top hC
            ((ChartLeviCivita.christoffel_smooth g c k i j).continuousOn.mono
              (fun z hz => (hCO hz).1))) (hAS C hC hCO k))
      have h0 := strongLp_add (strongLp_const (continuousOn_memLp_two hC ((hdr i j).continuousOn.mono
        (hCO.trans hO'O)))) (hDS C hC hCO i j)
      have hSum := strongLp_sub (strongLp_add h0 hv)
        (strong_commutator hC ((hr i).continuousOn.mono (hCO.trans hO'O)) (hAS C hC hCO j))
      refine strongLp_replace hSum (fun n => ?_) (EventuallyEq.rfl)
      filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with z hz
      have hz' := hO'O (hCO hz)
      have hDr : DifferentiableAt ℝ (r j) z :=
        ((hr j z hz').contDiffAt (hO'.mem_nhds hz')).differentiableAt (by simp)
      have hDa : DifferentiableAt ℝ (an n j) z :=
        (((hN n).1 z hz').contDiffAt (hO'.mem_nhds hz')).differentiableAt (by simp)
      have hdir : directional i (seq n) z = directional i (r j) z + directional i (an n j) z := by
        exact DFunLike.congr_fun (fderiv_fun_add (f := r j) (g := an n j) hDr hDa) (vdir i)
      have hP := (hN n).2 z hz' i
      change directional i (an n j) z = dan n i j z +
        (∑ k : Fin 4, christoffel g c z k i j • an n k z) -
        (Γ z (vdir i) * an n j z - an n j z * Γ z (vdir i)) at hP
      have hri := congrFun (hΓ i) z
      rw [← hri] at hP
      change directional i (r j) z + dan n i j z +
        (∑ k : Fin 4, christoffel g c z k i j • an n k z) -
        (r i z * an n j z - an n j z * r i z) = directional i (seq n) z
      rw [hdir,hP]
      abel
  · refine ⟨Un,fun n => (hUnSmooth n).mono hO'O,hUS,?_⟩
    intro i C hC hCO
    have hSum := strongLp_sub (hUDS C hC hCO i)
      (strong_commutator hC ((hr i).continuousOn.mono (hCO.trans hO'O)) (hUS C hC hCO))
    refine strongLp_replace hSum (fun n => ?_) (EventuallyEq.rfl)
    filter_upwards [ae_restrict_mem hC.measurableSet (μ := volume)] with z hz
    have hP := smooth_frame_ordinary_derivative E S.reference c
      (fun p => ((v n).val.map p).toContinuousLinearMap)
      (fun p v => ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val (Gₙ n) p v))
      (hGaugeHom n)
      (fun σ hσ p v₀ => S.nativeEnd.property.2 (Gₙ n) σ (hGaugeSmooth n).1 hσ p v₀)
      z (hO'O (hCO hz)) i
    have hF := (hGaugeSmooth n).2 (q z) (X z i)
    change dTT n (q z) ![X z i] = S.nativeEnd.val (Gₙ n) (q z) (X z i) at hF
    have hri := congrFun (hΓ i) z
    change directional i (Un n) z =
      read z (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val (Gₙ n) (q z) (X z i))) -
        (Γ z (vdir i) * Un n z - Un n z * Γ z (vdir i)) at hP
    rw [← hF, ← hri] at hP
    exact hP.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations
