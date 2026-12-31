import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open private ordered_inner actual_metric_volume_locally_finite from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private nativeBracketHasFixedCFCValue from KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private compactGreen contractTrace from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedCoulombGraphHasItsActualPhysicalWeakTests
universe u

/-- No measurability of the rough contraction is assumed. An a.e. sublimit
gives it before the L² times L² estimate is applied to the full sequence. -/
private theorem closedPairing {P X Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Z] (μ : Measure P)
    (x : ℕ → Lp X 2 μ) (z : ℕ → Lp Z 2 μ) (x₀ : Lp X 2 μ) (z₀ : Lp Z 2 μ)
    (B : P → ℝ) (F : ℕ → P → ℝ) (f : P → ℝ)
    (hx : Tendsto x atTop (𝓝 x₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (hB : MemLp B 2 μ) (hF : ∀ n, Integrable (F n) μ ∧ (∫ q, F n q ∂μ) = 0)
    (h : ∀ n, ∀ᵐ q ∂μ, ‖F n q - f q‖ ≤
      (‖x n q - x₀ q‖ + ‖z n q - z₀ q‖) * B q) :
    Integrable f μ ∧ (∫ q, f q ∂μ) = 0 := by
  let d := fun n q => ‖x n q - x₀ q‖ + ‖z n q - z₀ q‖
  have hd : Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0) := by
    have hp := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hx).add
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hz)
    rw [zero_add] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => bot_le) ?_
    intro n
    let a := (⇑(x n) - ⇑x₀)
    let b := (⇑(z n) - ⇑z₀)
    have ha : AEStronglyMeasurable a μ :=
      (Lp.aestronglyMeasurable (x n)).sub (Lp.aestronglyMeasurable x₀)
    have hb : AEStronglyMeasurable b μ :=
      (Lp.aestronglyMeasurable (z n)).sub (Lp.aestronglyMeasurable z₀)
    change eLpNorm ((fun q => ‖a q‖) + fun q => ‖b q‖) 2 μ ≤
      eLpNorm a 2 μ + eLpNorm b 2 μ
    exact (eLpNorm_add_le (μ := μ) (f := fun q => ‖a q‖) (g := fun q => ‖b q‖)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (le_of_eq (congrArg₂ (· + ·) (eLpNorm_norm a ha) (eLpNorm_norm b hb)))
  have hm : TendstoInMeasure μ d atTop (0 : P → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simpa only [sub_zero] using hd)
  obtain ⟨k,_,hk⟩ := hm.exists_seq_tendsto_ae
  have hf : AEStronglyMeasurable f μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hF (k i)).1.1)
    filter_upwards [hk,ae_all_iff.mpr h] with q hq he
    change Tendsto (fun i => d (k i) q) atTop (𝓝 0) at hq
    have hq' := hq.mul_const (B q)
    rw [zero_mul] at hq'
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq'
        (fun _ => norm_nonneg _) (fun i => he (k i)))
  have ht : Tendsto (fun i => eLpNorm (F i - f) 1 μ) atTop (𝓝 0) := by
    have hb := ENNReal.Tendsto.mul_const hd (Or.inr hB.eLpNorm_ne_top)
    rw [zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) ?_
    intro i
    refine le_trans (b := eLpNorm (d i • B) 1 μ)
      (eLpNorm_mono_ae ((hF i).1.1.sub hf) ?_)
      (eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one)
    filter_upwards [h i] with q hq
    exact hq.trans (Real.le_norm_self _)
  have hi : Integrable f μ := by
    obtain ⟨i,hi⟩ := ((tendsto_order.mp ht).2 1 zero_lt_one).exists
    rw [show f = F i - (F i - f) by abel]
    exact (hF i).1.sub (memLp_one_iff_integrable.mp (hi.trans ENNReal.one_lt_top))
  have hc := tendsto_integral_of_L1' f (Eventually.of_forall fun i => (hF i).1) ht
  simp_rw [fun i => (hF i).2] at hc
  exact ⟨hi,tendsto_nhds_unique hc tendsto_const_nhds⟩

/-- The positive scalar trace of the actual closed graph pairs with the
negative of the full physical covariant test, including the rough background.
Neither the representative of the variation nor the background is smoothed. -/
theorem the_actual_closed_coulomb_graph_has_its_physical_weak_tests :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let One := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    (∀ q, 0 < φ q ∧ φ q ≤ 1) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    let Y := fun (T : ASDAdjoint.CovariantTensor E 1) (W : ASDAdjoint.CovariantTensor E 0) (q : P) =>
      ∑ i : Fin 4, inner ℝ (T q ![metricFrame g q i])
        (Dref.val (fun p => W p 0) q (metricFrame g q i) -
          originalAdjointCommutator (E.Fiber q) (W q 0) (a q ![metricFrame g q i]))
    ∀ w ∈ ASDLinearization.ClosedGraph E S.adjoint S.atlas g μ Aref Dref m φ a,
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      (∀ᵐ q ∂μ, One q (T q) = φ q • w.1.ofLp 0 q) →
    ∀ (W : ASDAdjoint.CovariantTensor E 0), SmoothTensor ad W →
      IsCompact (closure {q : P | W q 0 ≠ 0}) →
      let z₀ := (WithLp.ofLp w.2).1.ofLp 0
      let I := fun q => inner ℝ (Read q (W q)) (φ q • z₀ q) + Y T W q
      Integrable I μ ∧ (∫ q, I q ∂μ) = 0 ∧
        (z₀ = 0 → Integrable (Y T W) μ ∧ (∫ q, Y T W q ∂μ) = 0)
:= by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan One hφsm hφ A a hback Y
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
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro w hw T hT W hW hk z₀ I
  letI : IsLocallyFiniteMeasure μ := actual_metric_volume_locally_finite g μ hGeom.volume
  let V₀ := fun i : Fin (m-1+1) =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
  let V₁ := fun i : Fin (m+1) =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val) 2 μ)
  let X := ASDLinearization.SourceSpace μ m
  let Z := ASDLinearization.TargetSpace μ m
  let p₁ : Z →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) := WithLp.fstL 2 ℝ _ _
  let p₀ : Z →L[ℝ] V₀ 0 := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₀) 0).comp p₁
  let pX : X →L[ℝ] V₁ 0 := PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₁) 0
  let F := fun (R : ASDAdjoint.CovariantTensor E 1) (z : V₀ 0) (q : P) =>
    inner ℝ (Read q (W q)) (φ q • z q) + Y R W q
  have hread (q : P) (x : TangentSpace (𝓡 4) q [×0]→L[ℝ] Adj q) :
      ‖Read q x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖x v‖ ^ 2)
      (Subsingleton.elim _ _)
  have hread₁ (q : P) (x : Tan q [×1]→L[ℝ] Adj q) (i : Fin 4) :
      ‖x ![metricFrame g q i]‖ ≤ ‖One q x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hs := CFCMetricReadout.originalTensorReadout_norm_sq
      (V := Adj) ad g q b (CFCMetricReadout.originalMetricONB g q) x
    simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs
    refine le_trans ?_ hs.ge
    let t : Fin 1 → Fin 4 := fun _ => i
    have hv : ![metricFrame g q i] = (fun l : Fin 1 => metricFrame g q (t l)) := by
      funext l; fin_cases l; rfl
    rw [hv]
    exact Finset.single_le_sum (f := fun e : Fin 1 → Fin 4 =>
      ‖x (fun l => metricFrame g q (e l))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  have one_read (R : ASDAdjoint.CovariantTensor E 1) (q : P) :
      weightedJet ad g Dref.val b (fun _ => 1) R 0 q = One q (R q) := by
    apply WithLp.ofLp_injective 2
    funext t
    change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val R 0 q
      (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
      (R q (fun l => metricFrame g q (t.1 l))) t.2
    simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
  let ζ := fun q => CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
  let B := originalModelCFCCommutator ASDDomains.coefficientDimension b
  let Br := fun q => originalAdjointCommutator (E.Fiber q)
  have br (q : P) (u v : Adj q) : ζ q (Br q u v) = B (ζ q u) (ζ q v) :=
    nativeBracketHasFixedCFCValue E S.adjoint _ b q u v
  let J' (q : P) : Tan q →ₗ[ℝ] Adj q :=
    { toFun := fun v => Br q (W q 0) ((a q).toContinuousLinearMap 0 0 v)
      map_add' := by
        intro x y
        apply (ζ q).injective
        simp only [map_add,br]
      map_smul' := by
        intro c x
        apply (ζ q).injective
        simp only [RingHom.id_apply,map_smul,br] }
  have ev (R : ASDAdjoint.CovariantTensor E 1) (q : P) (v : Tan q) :
      (R q).toContinuousLinearMap 0 0 v = R q ![v] := by
    change R q (Function.update 0 (0 : Fin 1) v) = _
    apply congrArg (R q)
    funext i; fin_cases i; simp
  have hJ' (q : P) (v : Tan q) : J' q v = Br q (W q 0) (a q ![v]) :=
    congrArg (Br q (W q 0)) (ev a q v)
  have hcore : ∀ v ∈ ASDLinearization.CoreGraph E S.adjoint S.atlas g μ Aref Dref m φ a,
      ∃ R : ASDAdjoint.CovariantTensor E 1,
        (∀ᵐ q ∂μ, One q (R q) = φ q • pX v.1 q) ∧
        Integrable (F R (p₀ v.2)) μ ∧ (∫ q, F R (p₀ v.2) q ∂μ) = 0 := by
    rintro ⟨x,z⟩ ⟨v,u₀,u₂,r₀,r₂,F₂,hx,hz,_ht,hr₀,_hr₂,_hF,hcod,_hr⟩
    let T := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ v
    have hT : SmoothTensor ad T :=
      original_smooth_scalar_mul_tensor E S.adjoint φ hφsm 1 v.val.val v.val.property.1
    refine ⟨T,?_,?_⟩
    · have hsource : ∀ᵐ q ∂μ, pX x q =
          weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q := by
        have he : x = ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m v := hx
        rw [he]
        exact (v.val.property.2 (0 : Fin (m+1))).coeFn_toLp
      filter_upwards [hsource] with q he
      rw [he,one_read]
      exact map_smul (One q) (φ q) (v.val.val q)
    have hr : ∀ᵐ q ∂μ, Read q (r₀ q) = φ q • p₀ z q := by
      have he : z = WithLp.toLp 2 (u₀.val,u₂.val) := hz
      rw [he]
      filter_upwards [hr₀] with q hq
      refine Eq.trans ?_ hq
      apply WithLp.ofLp_injective 2
      funext i
      change metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2 =
        (1 : ℝ) * metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2
      rw [one_mul]
    have hf : ∀ᵐ q ∂μ, inner ℝ (W q 0) (r₀ q 0) =
        inner ℝ (Read q (W q)) (φ q • p₀ z q) := by
      filter_upwards [hr] with q hq
      have hp := hread q (W q + r₀ q)
      rw [map_add,ContinuousMultilinearMap.add_apply,norm_add_sq_real,norm_add_sq_real,
        hread q (W q),hread q (r₀ q)] at hp
      have he : inner ℝ (W q 0) (r₀ q 0) = inner ℝ (Read q (W q)) (Read q (r₀ q)) := by
        linarith only [hp]
      rw [he,hq]
    let firstT := fun q : P => (T q).toContinuousLinearMap 0 0
    have hfst (q : P) (v : Tan q) : firstT q v = T q ![v] := ev T q v
    let jet := fun q => jetAt ad g Dref.val T 1 q
    let tr := fun q => ∑ i : Fin 4, jet q ![metricFrame g q i,metricFrame g q i]
    let Φ := fun q => inner ℝ (-(tr q)) (W q 0)
    let Ξ := fun q => ∑ i : Fin 4, inner ℝ (firstT q (metricFrame g q i))
        (Dref.val (fun p => W p 0) q (metricFrame g q i))
    obtain ⟨hΦ,hΞ,he⟩ := compactGreen S hGeom Aref Dref T W hT hW hk
    change Integrable Φ μ at hΦ
    change Integrable Ξ μ at hΞ
    change (∫ q, Φ q ∂μ) = ∫ q, Ξ q ∂μ at he
    have heq : (fun q => Ξ q - Φ q) =ᵐ[μ] F T (p₀ z) := by
      filter_upwards [hcod,hf] with q hcodq hfq
      let t := tangentFrame (n := 4) q
      let d := metricFrame g q
      let c := (metricGram g q)⁻¹
      have hct : inner ℝ (W q 0) (r₀ q 0) =
          ∑ i : Fin 4, ∑ j : Fin 4, c i j *
            (inner ℝ (jet q ![t i,t j]) (W q 0) + inner ℝ (T q ![t j]) (J' q (t i))) := by
        refine contractTrace _ _ (fun i => a q ![t i]) (fun j => T q ![t j])
          (fun i => J' q (t i)) (fun i j => jet q ![t i,t j]) (fun i j => c i j)
          ?_ ?_
        · intro i s
          rw [hJ'] <;> rfl
        intro s
        rw [show (0 : Fin 0 → Tan q) = (fun i => Fin.elim0 i) from Subsingleton.elim _ _]
        exact hcodq s
      have htr : tr q = ∑ i : Fin 4, ∑ j : Fin 4, c i j • jet q ![t i,t j] := by
        let Z := AdjointFirstCovariantTensor.firstTensor E S.adjoint g Dref.val T hT q
        have hval : ⇑Z = jet q :=
          AdjointFirstCovariantTensor.firstTensor_full_value E S.adjoint g Dref.val T hT q
        have hz := actual_metric_frame_trace g q Z.toMultilinearMap
        change (∑ i : Fin 4, Z ![d i,d i]) = ∑ i : Fin 4, ∑ j : Fin 4,
          c i j • Z ![t i,t j] at hz
        rw [hval] at hz
        exact hz
      have hpair : (∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i))) =
          ∑ i : Fin 4, ∑ j : Fin 4, c i j * inner ℝ (T q ![t j]) (J' q (t i)) := by
        have hb := actual_metric_frame_trace g q
          (ordered_inner (firstT q).toLinearMap (J' q))
        change (∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i))) =
          ∑ i : Fin 4, ∑ j : Fin 4, c i j * inner ℝ (firstT q (t j)) (J' q (t i)) at hb
        rw [hb]
        simp only [hfst]
      have hf' : inner ℝ (Read q (W q)) (φ q • p₀ z q) = inner ℝ (tr q) (W q 0) +
           ∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i)) := by
        rw [← hfq,hct,htr,hpair]
        simp only [sum_inner,real_inner_smul_left,mul_add,Finset.sum_add_distrib]
      change Ξ q - Φ q = inner ℝ (Read q (W q)) (φ q • p₀ z q) + Y T W q
      rw [hf']
      have hu : Y T W q = Ξ q -
          ∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i)) := by
        dsimp only [Y,Ξ,d]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [inner_sub_right,hJ']
        change _ = inner ℝ ((T q).toContinuousLinearMap 0 0 (metricFrame g q i)) _ -
          inner ℝ ((T q).toContinuousLinearMap 0 0 (metricFrame g q i)) _
        rw [ev] <;> rfl
      rw [hu]
      dsimp only [Φ]
      rw [inner_neg_left]
      ring
    refine ⟨(hΞ.sub hΦ).congr heq,?_⟩
    change (∫ q, F T (p₀ z) q ∂μ) = 0
    rw [← integral_congr_ae heq,integral_sub hΞ hΦ,he,sub_self]
  let N := fun q => ‖W q 0‖
  have hsect := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint W hW
  have hn : Continuous N := by
    have hi := (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S Aref Dref (fun p => W p 0) (fun p => W p 0) hsect hsect).1.continuous
    have hn' : N = fun q => Real.sqrt (inner ℝ (W q 0) (W q 0)) := by
      funext q
      rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    rw [hn']
    exact Real.continuous_sqrt.comp hi
  have hkn : IsCompact (closure {q : P | N q ≠ 0}) := by
    simpa only [N,Ne,norm_eq_zero] using hk
  have hN : MemLp N 2 μ := hn.memLp_of_hasCompactSupport (p := 2) hkn
  obtain ⟨C,hC⟩ := hkn.exists_bound_of_continuousOn hn.continuousOn
  have hB (q : P) : N q ≤ max C 0 := by
    by_cases he : N q = 0
    · rw [he]; exact le_max_right _ _
    · exact (Real.le_norm_self _).trans ((hC q (subset_closure he)).trans (le_max_left _ _))
  let d := fun q i => Dref.val (fun p => W p 0) q (metricFrame g q i)
  let Q := fun q => ∑ i : Fin 4, ‖d q i‖ ^ 2
  have hiQ : Integrable Q μ := by
    let R := fun q => AdjointFirstCovariantTensor.firstTensor E S.adjoint g Dref.val W hW q
    have hR : SmoothTensor ad R :=
      AdjointFirstTensorSmooth.firstTensor_smooth E S.adjoint g Dref.val W hW
        (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn
          E S.adjoint Aref.val.val Dref)
    have eq (q : P) (v : Tan q) : (R q).toContinuousLinearMap 0 0 v =
        Dref.val (fun p => W p 0) q v := by
      rw [ev]
      have hj : ⇑(R q) = jetAt ad g Dref.val W 1 q :=
        AdjointFirstCovariantTensor.firstTensor_full_value E S.adjoint g Dref.val W hW q
      rw [hj,show ![v] = (fun _ : Fin 1 => v) by funext i; fin_cases i; rfl]
      exact original_adjoint_scalar_first_native_jet_value E S.adjoint g Dref.val W q v
    refine (compactGreen S hGeom Aref Dref R W hR hW hk).2.1.congr ?_
    refine Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ ((R q).toContinuousLinearMap 0 0 (metricFrame g q i)) (d q i) = ‖d q i‖ ^ 2
    rw [eq]
    exact real_inner_self_eq_norm_sq _
  let H := fun q => Real.sqrt (Q q)
  have hQ (q : P) : 0 ≤ Q q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hH : MemLp H 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hiQ.1)).2
    exact hiQ.congr (Eventually.of_forall fun q => (Real.sq_sqrt (hQ q)).symm)
  have hd (q : P) (i : Fin 4) : ‖d q i‖ ≤ H q := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j : Fin 4 => ‖d q j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let A₀ := A.val.ofLp 0
  have ha : ∀ᵐ q ∂μ, One q (a q) = A₀ q := by
    filter_upwards [hback] with q hq
    refine Eq.trans ?_ (hq.trans (one_smul ℝ (A₀ q)))
    apply WithLp.ofLp_injective 2
    funext i
    change metricFiberCoefficient ad b q (a q (fun l => metricFrame g q (i.1 l))) i.2 =
      (1 : ℝ) * metricFiberCoefficient ad b q (a q (fun l => metricFrame g q (i.1 l))) i.2
    rw [one_mul]
  let L := fun q => H q + (‖B‖ * max C 0) * ‖A₀ q‖
  have hL : MemLp L 2 μ := hH.add ((Lp.memLp A₀).norm.const_mul (‖B‖ * max C 0))
  have hdiff (q : P) (hq : One q (a q) = A₀ q) (i : Fin 4) :
      ‖d q i - Br q (W q 0) (a q ![metricFrame g q i])‖ ≤ L q := by
    let u := a q ![metricFrame g q i]
    have hu : ‖u‖ ≤ ‖A₀ q‖ := (hread₁ q (a q) i).trans (le_of_eq (congrArg norm hq))
    refine (norm_sub_le _ _).trans (add_le_add (hd q i) ?_)
    change ‖Br q (W q 0) u‖ ≤ _
    rw [← (ζ q).norm_map (Br q (W q 0) u),br]
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [(ζ q).norm_map,(ζ q).norm_map]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB q) (norm_nonneg B)) hu
      (norm_nonneg _) (mul_nonneg (norm_nonneg B) (le_max_right _ _))
  let β := fun q => N q + 4 * L q
  have hβ : MemLp β 2 μ := hN.add (hL.const_mul 4)
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hw
  choose R hRn hFn using fun n => hcore (s n) (hs n)
  let xn := fun n => pX (s n).1
  let zn := fun n => p₀ (s n).2
  have hx : Tendsto xn atTop (𝓝 (pX w.1)) := (pX.continuous.tendsto _).comp ((continuous_fst.tendsto w).comp ht)
  have hz : Tendsto zn atTop (𝓝 z₀) := (p₀.continuous.tendsto _).comp ((continuous_snd.tendsto w).comp ht)
  have hlim : Integrable I μ ∧ (∫ q, I q ∂μ) = 0 := by
    apply closedPairing μ xn zn (pX w.1) z₀ β (fun n => F (R n) (zn n)) I hx hz hβ hFn
    intro n
    filter_upwards [hT,hRn n,ha] with q hq hRq haq
    let dx := ‖xn n q - pX w.1 q‖
    let dz := ‖zn n q - z₀ q‖
    have hφq := hφ q
    have hsmall {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (v : E') :
        ‖φ q • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hφq.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hφq.2
    have ht' (i : Fin 4) :
        ‖R n q ![metricFrame g q i] - T q ![metricFrame g q i]‖ ≤ dx := by
      refine (hread₁ q (R n q - T q) i).trans ?_
      rw [map_sub,hRq,hq,← smul_sub]
      exact hsmall _
    have hy : ‖Y (R n) W q - Y T W q‖ ≤ 4 * (dx * L q) := by
      dsimp only [Y]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have eq : (4 : ℝ) * (dx * L q) = ∑ _ : Fin 4, dx * L q := by simp
      rw [eq]
      apply Finset.sum_le_sum
      intro i _
      rw [← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul (ht' i) (hdiff q haq i) (norm_nonneg _) (norm_nonneg _)
    have hv : ‖inner ℝ (Read q (W q)) (φ q • zn n q) -
        inner ℝ (Read q (W q)) (φ q • z₀ q)‖ ≤ N q * dz := by
      rw [← inner_sub_right,← smul_sub]
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul (le_of_sq_le_sq (hread q (W q)).le (norm_nonneg _))
        (hsmall _) (norm_nonneg _) (norm_nonneg _)
    change ‖(inner ℝ (Read q (W q)) (φ q • zn n q) + Y (R n) W q) -
      (inner ℝ (Read q (W q)) (φ q • z₀ q) + Y T W q)‖ ≤ (dx + dz) * β q
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hv hy).trans ?_)
    have hnq : 0 ≤ N q := norm_nonneg _
    have hlq : 0 ≤ L q := (norm_nonneg _).trans (hdiff q haq 0)
    have hdx : 0 ≤ dx := norm_nonneg _
    have hdz : 0 ≤ dz := norm_nonneg _
    change N q * dz + 4 * (dx * L q) ≤ (dx + dz) * (N q + 4 * L q)
    linarith only [mul_nonneg hdx hnq, mul_nonneg hdz hlq]
  refine ⟨hlim.1,hlim.2,?_⟩
  intro he
  have heq : I =ᵐ[μ] Y T W := by
    have hzero : ∀ᵐ q ∂μ, z₀ q = 0 := by
      rw [he]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hzero] with q hq
    dsimp only [I]
    rw [hq,smul_zero,inner_zero_right,zero_add]
  exact ⟨hlim.1.congr heq, (integral_congr_ae heq).symm.trans hlim.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalClosedCoulombGraphHasItsActualPhysicalWeakTests
