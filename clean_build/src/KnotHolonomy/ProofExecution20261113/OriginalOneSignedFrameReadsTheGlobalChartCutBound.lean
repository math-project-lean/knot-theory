import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoreReadsGiveTheUncutLocalChartCutBound
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndsSupplyTheChartCutBoundAlmostEverywhere

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
open OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
open OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedFrameReadsTheGlobalChartCutBound

universe u

/- The density is held fixed. Only the six values in the chart predicate
are replaced, on one common full-measure set for the whole sequence. -/
private theorem substitute_rows
    {X V : Type*} [MeasurableSpace X] (μ : Measure X)
    (x y : ℕ → X → V) (Q : ℕ → X → V → Prop)
    (hQ : ∀ᵐ q ∂μ, ∀ n, Q n q (x n q))
    (he : ∀ᵐ q ∂μ, ∀ n, x n q = y n q) :
    (∀ n, ∀ᵐ q ∂μ, Q n q (y n q)) ∧
    (∀ᵐ q ∂μ, ∀ n, Q n q (y n q)) := by
  have hall : ∀ᵐ q ∂μ, ∀ n, Q n q (y n q) := by
    filter_upwards [hQ,he] with q hq hread
    intro n
    rw [← hread n]
    exact hq n
  exact ⟨ae_all_iff.mp hall,hall⟩

/- No extra measurability of the signed frame is needed. Its evaluation
has the same L² class and the same distance and pairing functionals. -/
private theorem evaluation_limits
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6))
    (x y : ℕ → X → EuclideanSpace ℝ (Fin 6))
    (he : ∀ n, x n =ᵐ[μ] y n) :
    (∀ n, ∀ hx : MemLp (x n) 2 μ, ∃ hy : MemLp (y n) 2 μ,
      hx.toLp (x n) = hy.toLp (y n)) ∧
    (∀ h : X → EuclideanSpace ℝ (Fin 6),
      Tendsto (fun n => ∫ q, ‖x n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) →
      Tendsto (fun n => ∫ q, ‖y n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0)) ∧
    ∀ a : ℝ,
      Tendsto (fun n => ∫ q, inner ℝ (x n q) (J (x n q)) ∂μ) atTop (𝓝 a) →
      Tendsto (fun n => ∫ q, inner ℝ (y n q) (J (y n q)) ∂μ) atTop (𝓝 a) := by
  refine ⟨?_,?_,?_⟩
  · intro n hx
    have hy : MemLp (y n) 2 μ := (memLp_congr_ae (he n)).mp hx
    exact ⟨hy,MemLp.toLp_congr hx hy (he n)⟩
  · intro h ht
    apply ht.congr
    intro n
    apply integral_congr_ae
    filter_upwards [he n] with q hq
    rw [hq]
  · intro a ht
    apply ht.congr
    intro n
    apply integral_congr_ae
    filter_upwards [he n] with q hq
    rw [hq]

theorem one_signed_frame_reads_the_global_chart_cut_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  let C := nativeCore G;
  let R := nativeEndRegion G;
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (γ : ℕ → Core) (B : ℕ → F) (v : ℕ → Lp V₂ 2 μ)
      (δ : ℕ → Lp V₁ 2 μ) (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    let β : ℕ → F := fun n => (γ n).val
    let H := actualCompletedHeight disk
    let ℓ := fun y : Completion.Ambient disk => 1 - χ (H y)
    let Γ := fun (n : ℕ) (q : P) => ℓ q.val • β n q + B n q
    let A := fun (n : ℕ) (e : Bool) (t : ℝ) (q : EndBase K e) =>
      ∑ i, w e n i t • (b e n i).val q
    let lift := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    (∀ (n : ℕ) (e : Bool) (a : NativeEndCylinder K e)
        (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
      B n (c e a).val ![lift e a v s,lift e a u r] =
        -χ' a.2.val * (s * A n e a.2.val a.1 u - r * A n e a.2.val a.1 v)) →
    let six : V → V → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let d := fun t => 1 - χ t
    let row := fun side n (x : ℝ × EndBase K side) =>
      (WithLp.toLp 2 (fun i : Fin 3 => β n (endRead side x)
        ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
    let value := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
    let curl := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
         (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
           T (0,1) - T (1,0)] : V))
    let f := fun e n (x : ℝ × EndBase K e) =>
      six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
        (d x.1 • row e n x)
    let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = β n p) →
    (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n) q) →
    (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
    (∀ n, ∀ q ∈ C, u n q = v n q) →
    (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
    (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n) q) i) →
    (∀ n side, ∀ᵐ x ∂ρ side, u n (endRead side x) = f side n x) →
    (∀ n side, ∀ᵐ x ∂ρ side, D n (endRead side x) =
      2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) →
    let bound := fun (n : ℕ) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      LocalChartCutBound S q (Γ n) Y (u n q) (D n q)
    let read := fun (γ : F) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    ∃ Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ q ∈ C, Y q = e' q) ∧
      (∀ side (p : R side), Y p.val = frame side p) ∧
      (∀ side, ∀ᵐ q ∂μ.restrict (R side), ∀ n,
        bound n q (Y q) ∧ u n q = read (Γ n) q (Y q)) ∧
      let actual := fun n (q : P) => read (Γ n) q (Y q)
      (∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Y q) (u n q) (D n q)) ∧
      (∀ᵐ q ∂μ, ∀ n, bound n q (Y q)) ∧
      (∀ n, ∀ᵐ q ∂μ, u n q = actual n q) ∧
      (∀ᵐ q ∂μ, ∀ n, bound n q (Y q) ∧ u n q = actual n q) ∧
      (∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Y q) (actual n q) (D n q)) ∧
      (∀ᵐ q ∂μ, ∀ n, LocalChartCutBound S q (Γ n) (Y q) (actual n q) (D n q)) ∧
      (∀ n, ∀ hx : MemLp (u n) 2 μ, ∃ hy : MemLp (actual n) 2 μ,
        hx.toLp (u n) = hy.toLp (actual n)) ∧
      (∀ h : P → V₂, Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) →
        Tendsto (fun n => ∫ q, ‖actual n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0)) ∧
      (∀ a : ℝ, Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 a) →
        Tendsto (fun n => ∫ q, inner ℝ (actual n q) (J (actual n q)) ∂μ) atTop (𝓝 a)) ∧
      (∀ᵐ q ∂μ.restrict C, ∀ n, actual n q = v n q ∧
        J (actual n q) = actual n q ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (∀ side, ∀ᵐ x ∂ρ side, ∀ n,
        actual n (endRead side x) = f side n x ∧
        D n (endRead side x) =
          2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) ∧
      ∀ Z : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, Z q = e' q) →
        (∀ side (p : R side), Z p.val = frame side p) →
        Z = Y ∧ ∀ᵐ q ∂μ, ∀ n, bound n q (Z q) ∧ u n q = read (Γ n) q (Z q) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ F e Dref tensor hodge readZero readOne Core τ perm J W ε e' readPositive C
    R hG c frame hf ρ z endRead hn m b w hw χ χ' hχ hd hc hbox hlo hhi V γ B v δ u D
    β H ℓ Γ A lift hB six d row value curl f E hmp hΓ hv hj huC hDC hδ hu hD bound read
  obtain ⟨_,hb,hbody,_,_⟩ :=
    OriginalPositiveCoreReadsGiveTheUncutLocalChartCutBound.positive_core_reads_give_the_uncut_local_chart_cut_bound
      S hG γ Γ hΓ v δ hv hj hδ u D huC hDC
  have hsmooth : ∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n)) :=
    fun n => (γ n).property.2.1
  have hself : ∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q :=
    fun n => (γ n).property.1
  obtain ⟨_,_,_,Y,hgram,hpos,hcore,hends,hreg,hjoin,_⟩ :=
    OriginalBothPhysicalEndsSupplyTheChartCutBoundAlmostEverywhere.both_physical_ends_supply_the_chart_cut_bound_almost_everywhere
      S hG c frame hf hn m b w hw χ χ' hχ hd hc hbox hlo hhi
      β B δ u D hsmooth hself hB hmp hδ hu hD
  obtain ⟨hper,hall⟩ := hjoin hb
  refine ⟨Y,hgram,hpos,hcore,hends,hreg,?_⟩
  intro actual
  -- Use the same partition for the vector equality as for the bound.
  obtain ⟨Y₀,_,_,_,_,hC,hμ,_,_,_,_,_,_,_,huniq⟩ :=
    signed_cylinders_determine_the_common_positive_frame_and_its_actual_reads S hG c frame hf
  have hy : Y = Y₀ := huniq Y hcore hends
  have hcentral : ∀ᵐ q ∂μ.restrict C, ∀ n,
      u n q = actual n q ∧ actual n q = v n q ∧
      J (actual n q) = actual n q ∧ D n q = 2 * ‖δ n q‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hC,hbody] with q hq hlocal
    intro n
    have he : u n q = actual n q := by
      change u n q = read (Γ n) q (Y q)
      rw [hcore q hq]
      exact (hlocal n).2.1
    have hfix : J (actual n q) = actual n q := by
      change J (read (Γ n) q (Y q)) = read (Γ n) q (Y q)
      rw [hcore q hq]
      exact (hlocal n).2.2.2.1
    exact ⟨he,he.symm.trans (huC n q hq),hfix,hDC n q hq⟩
  have hevery : ∀ᵐ q ∂μ, ∀ n, u n q = actual n q := by
    have hr (side : Bool) : ∀ᵐ q ∂μ.restrict (R side), ∀ n, u n q = actual n q := by
      filter_upwards [hreg side] with q hq
      exact fun n => (hq n).2
    have hb' : ∀ᵐ q ∂μ.restrict C, ∀ n, u n q = actual n q := by
      filter_upwards [hcentral] with q hq
      exact fun n => (hq n).1
    have hsplit : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) := hμ
    rw [hsplit,ae_add_measure_iff,ae_add_measure_iff]
    exact ⟨hb',hr false,hr true⟩
  have heq : ∀ n, u n =ᵐ[μ] actual n := ae_all_iff.mp hevery
  have hjoint : ∀ᵐ q ∂μ, ∀ n, bound n q (Y q) ∧ u n q = actual n q := by
    filter_upwards [hall,hevery] with q hq hr
    exact fun n => ⟨hq n,hr n⟩
  obtain ⟨hsub,hsuball⟩ := substitute_rows μ u actual
    (fun n q x => LocalChartCutBound S q (Γ n) (Y q) x (D n q)) hall hevery
  obtain ⟨hlp,hdist,hpair⟩ := evaluation_limits μ J u actual heq
  refine ⟨hper,hall,heq,hjoint,hsub,hsuball,hlp,hdist,hpair,?_,?_,?_⟩
  · filter_upwards [hcentral] with q hq
    exact fun n => (hq n).2
  · intro side
    have hrest : ∀ᵐ q ∂μ.restrict (R side), ∀ n, u n q = actual n q :=
      ae_restrict_of_ae hevery
    have hread : ∀ᵐ x ∂ρ side, ∀ n, u n (endRead side x) = actual n (endRead side x) :=
      (hmp side).quasiMeasurePreserving.ae hrest
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hread,hu n side,hD n side] with x hr hvx hcost
    exact ⟨(hr n).symm.trans hvx,hcost⟩
  · intro Z hzC hzR
    have hz : Z = Y := (huniq Z hzC hzR).trans hy.symm
    refine ⟨hz,?_⟩
    rw [hz]
    exact hjoint

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  let C := nativeCore G;
  let R := nativeEndRegion G;
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (γ : ℕ → Core) (B : ℕ → F) (v : ℕ → Lp V₂ 2 μ)
      (δ : ℕ → Lp V₁ 2 μ) (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    let β : ℕ → F := fun n => (γ n).val
    let H := actualCompletedHeight disk
    let ℓ := fun y : Completion.Ambient disk => 1 - χ (H y)
    let Γ := fun (n : ℕ) (q : P) => ℓ q.val • β n q + B n q
    let A := fun (n : ℕ) (e : Bool) (t : ℝ) (q : EndBase K e) =>
      ∑ i, w e n i t • (b e n i).val q
    let lift := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    (∀ (n : ℕ) (e : Bool) (a : NativeEndCylinder K e)
        (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
      B n (c e a).val ![lift e a v s,lift e a u r] =
        -χ' a.2.val * (s * A n e a.2.val a.1 u - r * A n e a.2.val a.1 v)) →
    let six : V → V → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let d := fun t => 1 - χ t
    let row := fun side n (x : ℝ × EndBase K side) =>
      (WithLp.toLp 2 (fun i : Fin 3 => β n (endRead side x)
        ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
    let value := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
    let curl := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
         (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
           T (0,1) - T (1,0)] : V))
    let f := fun e n (x : ℝ × EndBase K e) =>
      six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
        (d x.1 • row e n x)
    let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = β n p) →
    (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n) q) →
    (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
    (∀ n, ∀ q ∈ C, u n q = v n q) →
    (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
    (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n) q) i) →
    (∀ n side, ∀ᵐ x ∂ρ side, u n (endRead side x) = f side n x) →
    (∀ n side, ∀ᵐ x ∂ρ side, D n (endRead side x) =
      2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) →
    let bound := fun (n : ℕ) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      LocalChartCutBound S q (Γ n) Y (u n q) (D n q)
    let read := fun (γ : F) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    ∃ Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ q ∈ C, Y q = e' q) ∧
      (∀ side (p : R side), Y p.val = frame side p) ∧
      (∀ side, ∀ᵐ q ∂μ.restrict (R side), ∀ n,
        bound n q (Y q) ∧ u n q = read (Γ n) q (Y q)) ∧
      let actual := fun n (q : P) => read (Γ n) q (Y q)
      (∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Y q) (u n q) (D n q)) ∧
      (∀ᵐ q ∂μ, ∀ n, bound n q (Y q)) ∧
      (∀ n, ∀ᵐ q ∂μ, u n q = actual n q) ∧
      (∀ᵐ q ∂μ, ∀ n, bound n q (Y q) ∧ u n q = actual n q) ∧
      (∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Y q) (actual n q) (D n q)) ∧
      (∀ᵐ q ∂μ, ∀ n, LocalChartCutBound S q (Γ n) (Y q) (actual n q) (D n q)) ∧
      (∀ n, ∀ hx : MemLp (u n) 2 μ, ∃ hy : MemLp (actual n) 2 μ,
        hx.toLp (u n) = hy.toLp (actual n)) ∧
      (∀ h : P → V₂, Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) →
        Tendsto (fun n => ∫ q, ‖actual n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0)) ∧
      (∀ a : ℝ, Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 a) →
        Tendsto (fun n => ∫ q, inner ℝ (actual n q) (J (actual n q)) ∂μ) atTop (𝓝 a)) ∧
      (∀ᵐ q ∂μ.restrict C, ∀ n, actual n q = v n q ∧
        J (actual n q) = actual n q ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (∀ side, ∀ᵐ x ∂ρ side, ∀ n,
        actual n (endRead side x) = f side n x ∧
        D n (endRead side x) =
          2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) ∧
      ∀ Z : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, Z q = e' q) →
        (∀ side (p : R side), Z p.val = frame side p) →
        Z = Y ∧ ∀ᵐ q ∂μ, ∀ n, bound n q (Z q) ∧ u n q = read (Γ n) q (Z q) := one_signed_frame_reads_the_global_chart_cut_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedFrameReadsTheGlobalChartCutBound
