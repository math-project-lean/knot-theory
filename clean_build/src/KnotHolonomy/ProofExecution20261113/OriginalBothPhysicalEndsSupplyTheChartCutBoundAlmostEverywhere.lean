import KnotHolonomy.ProofExecution20261113.OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
import KnotHolonomy.ProofExecution20261113.OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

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
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
open OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
open OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndsSupplyTheChartCutBoundAlmostEverywhere

universe u

theorem both_physical_ends_supply_the_chart_cut_bound_almost_everywhere :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let C := nativeCore G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (α : F) (q : P) => (α q).toContinuousMultilinearMap
    let readOne := fun (α : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor α) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : V₃)
    let W := fun (v : V₃) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let k := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,k) + v (b,k,a) + v (k,a,b)
    ∀ (β B : ℕ → F) (δ : ℕ → Lp V₁ 2 μ)
      (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n))) →
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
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
    (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n) q) i) →
    (∀ n side, ∀ᵐ x ∂ρ side, u n (endRead side x) = f side n x) →
    (∀ n side, ∀ᵐ x ∂ρ side, D n (endRead side x) =
      2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) →
    let bound := fun (n : ℕ) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      LocalChartCutBound S q (Γ n) Y (u n q) (D n q)
    let read := fun (γ : F) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    (∀ n side, ∀ᵐ x ∂ρ side,
      LocalChartCutBound S (endRead side x) (Γ n) (frame side (z side x))
        (u n (endRead side x)) (D n (endRead side x))) ∧
    (∀ side, ∀ᵐ x ∂ρ side,
      let q := endRead side x
      let Y := frame side (z side x)
      1 < x.1 ∧ ∀ n, bound n q Y ∧ u n q = read (Γ n) q Y ∧
        0 ≤ D n q ∧ D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n x‖ ^ 2 ∧
        ‖u n q - d x.1 • read (β n) q Y‖ ^ 2 = ‖χ' x.1 • value side n x‖ ^ 2 ∧
        (x.1 ≤ 5 / 4 → u n q = read (β n) q Y ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
        (7 / 4 ≤ x.1 → u n q = 0 ∧ D n q = 0) ∧
        (D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0)) ∧
        (x.1 ≤ 5 / 4 → D n q = 0 → δ n q = 0)) ∧
    (∀ side, ∀ᵐ a ∂nativeEndCylinderVolume K ν side,
      let q := (c side a).val
      let Y := frame side (c side a)
      ∀ n, bound n q Y ∧ u n q = read (Γ n) q Y) ∧
    ∃ Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ q ∈ C, Y q = e' q) ∧
      (∀ side (p : R side), Y p.val = frame side p) ∧
      (∀ side, ∀ᵐ q ∂μ.restrict (R side), ∀ n,
        bound n q (Y q) ∧ u n q = read (Γ n) q (Y q)) ∧
      ((∀ n, ∀ᵐ q ∂μ.restrict C, bound n q (e' q)) →
        (∀ n, ∀ᵐ q ∂μ, bound n q (Y q)) ∧ (∀ᵐ q ∂μ, ∀ n, bound n q (Y q))) ∧
      ∀ Z : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, Z q = e' q) →
        (∀ side (p : R side), Z p.val = frame side p) →
        (∀ n, ∀ᵐ q ∂μ.restrict C, bound n q (Z q)) →
        ∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Z q) (u n q) (D n q) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ R C e τ ε e' hG c frame hf ρ z endRead hn m b w hw χ χ'
    hχ hd hc hbox hlo hhi V V₁ V₂ V₃ F Dref tensor readOne W β B δ u D
    hsmooth hself H ℓ Γ A lift hB six d row value curl f E
    hmp hδ hu hD bound read
  obtain ⟨Y,hgram,hpositive,hcore,hends,hC,_,hcyl,htime,htest,_,_,hpaste,_,hunique⟩ :=
    signed_cylinders_determine_the_common_positive_frame_and_its_actual_reads
      S hG c frame hf
  -- Only the metric jet is specified with respect to the global measure.
  -- Restriction and pullback preserve the common full-measure set.
  have hjets (side : Bool) :
      ∀ᵐ x ∂ρ side, ∀ n, ∀ i : Fin 4,
        δ n (endRead side x) i = W (readOne (β n) (endRead side x)) i := by
    have hglobal : ∀ᵐ q ∂μ, ∀ n, ∀ i : Fin 4,
        δ n q i = W (readOne (β n) q) i :=
      ae_all_iff.mpr hδ
    have hrestrict : ∀ᵐ q ∂μ.restrict (R side), ∀ n, ∀ i : Fin 4,
        δ n q i = W (readOne (β n) q) i :=
      ae_restrict_of_ae hglobal
    exact (hmp side).quasiMeasurePreserving.ae hrestrict
  let result := fun side (x : ℝ × EndBase K side) =>
    let q := endRead side x
    let F₀ := frame side (z side x)
    1 < x.1 ∧ ∀ n, bound n q F₀ ∧ u n q = read (Γ n) q F₀ ∧
      0 ≤ D n q ∧ D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n x‖ ^ 2 ∧
      ‖u n q - d x.1 • read (β n) q F₀‖ ^ 2 = ‖χ' x.1 • value side n x‖ ^ 2 ∧
      (x.1 ≤ 5 / 4 → u n q = read (β n) q F₀ ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (7 / 4 ≤ x.1 → u n q = 0 ∧ D n q = 0) ∧
      (D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0)) ∧
      (x.1 ≤ 5 / 4 → D n q = 0 → δ n q = 0)
  have hall (side : Bool) : ∀ᵐ x ∂ρ side, result side x := by
    have hvalues : ∀ᵐ x ∂ρ side, ∀ n, u n (endRead side x) = f side n x :=
      ae_all_iff.mpr (fun n => hu n side)
    have hdensities : ∀ᵐ x ∂ρ side, ∀ n, D n (endRead side x) =
        2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2) :=
      ae_all_iff.mpr (fun n => hD n side)
    filter_upwards [htime side,hjets side,hvalues,hdensities] with x hx hj hv hcost
    let a := endTimeCylinder K side x
    let y := endTimeProduct K side a
    let q := endRead side x
    have hy : y = x := hx
    have hvalid : 1 < x.1 := by
      rw [← hy]
      exact a.2.property
    refine ⟨hvalid,?_⟩
    intro n
    -- Keep q fixed while moving the prescribed product rows to y.
    have hvy : u n q = f side n y := by
      rw [hy]
      exact hv n
    have hDy : D n q =
        2 * (d y.1 ^ 2 * ‖δ n q‖ ^ 2 + ‖E side n y‖ ^ 2) := by
      rw [hy]
      exact hcost n
    obtain ⟨hbound,hread,hpos,hupper,_,hdiff,hlow,hhigh,hzero,_⟩ :=
      finite_end_corrections_give_the_actual_local_chart_cut_bound
        S hG c frame hf hn m b w hw χ χ' hχ hd hc hbox hlo hhi
        β B δ u D hsmooth hself hB n side a hvy hDy (hj n)
    have hvanish : D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0) := by
      have hr : D n q = 0 ↔ E side n y = 0 ∧ (d y.1 = 0 ∨ δ n q = 0) := hzero
      rw [hy] at hr
      exact hr
    refine ⟨hbound,hread,hpos,?_,?_,?_,?_,hvanish,?_⟩
    · have hr : D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n y‖ ^ 2 := hupper
      rw [hy] at hr
      exact hr
    · have hr : ‖u n q - d y.1 • read (β n) q (frame side (z side x))‖ ^ 2 =
          ‖χ' y.1 • value side n y‖ ^ 2 := hdiff
      rw [hy] at hr
      exact hr
    · intro ht
      apply hlow
      change y.1 ≤ 5 / 4
      rw [hy]
      exact ht
    · intro ht
      apply hhigh
      change 7 / 4 ≤ y.1
      rw [hy]
      exact ht
    · intro ht hz
      have hunit : d x.1 = 1 := by
        change 1 - χ x.1 = 1
        rw [(hlo x.1 ht).1,sub_zero]
      have hsplit := (hvanish.mp hz).2
      rw [hunit] at hsplit
      exact hsplit.resolve_left one_ne_zero
  have hend (n : ℕ) (side : Bool) : ∀ᵐ x ∂ρ side,
      bound n (endRead side x) (frame side (z side x)) := by
    filter_upwards [hall side] with x hx
    exact (hx.2 n).1
  -- Project the joint conclusion before transporting the point.
  -- The original cylinder and the global frame both retain the same
  -- witnesses; neither step requires measurability of a choice of germ.
  let test := fun (q : P) =>
    ∀ n, bound n q (Y q) ∧ u n q = read (Γ n) q (Y q)
  have htestRows (side : Bool) : ∀ᵐ x ∂ρ side, test (endRead side x) := by
    filter_upwards [hall side] with x hx
    intro n
    change bound n (z side x).val (Y (z side x).val) ∧
      u n (z side x).val = read (Γ n) (z side x).val (Y (z side x).val)
    rw [hends side (z side x)]
    exact ⟨(hx.2 n).1,(hx.2 n).2.1⟩
  have hregion (side : Bool) : ∀ᵐ q ∂μ.restrict (R side), test q :=
    (htest side test).mpr (htestRows side)
  have hcylinder (side : Bool) : ∀ᵐ a ∂nativeEndCylinderVolume K ν side,
      test (c side a).val := by
    obtain ⟨_,hT,_,hmap,_⟩ := hcyl side
    have hr : ∀ᵐ x ∂uncutRealTimeProduct K ν side, test (endRead side x) :=
      htestRows side
    rw [← hmap,hT.ae_map_iff] at hr
    filter_upwards [hr] with a ha
    change test (c side (endTimeCylinder K side (endTimeProduct K side a))).val at ha
    rw [endTimeCylinder_endTimeProduct] at ha
    exact ha
  have hjoin (hb : ∀ n, ∀ᵐ q ∂μ.restrict C, bound n q (e' q)) :
      ∀ n, ∀ᵐ q ∂μ, bound n q (Y q) :=
    fun n => hpaste (bound n) (hb n) (hend n)
  refine ⟨hend,hall,?_,Y,hgram,hpositive,hcore,hends,hregion,?_,?_⟩
  · intro side
    filter_upwards [hcylinder side] with a ha
    intro q F₀ n
    have hr : bound n (c side a).val (Y (c side a).val) ∧
        u n (c side a).val = read (Γ n) (c side a).val (Y (c side a).val) :=
      ha n
    rw [hends side (c side a)] at hr
    exact hr
  · intro hb
    exact ⟨hjoin hb,ae_all_iff.mpr (hjoin hb)⟩
  · intro Z hzC hzR hb
    have heq : Z = Y := hunique Z hzC hzR
    rw [heq]
    apply hjoin
    intro n
    filter_upwards [ae_restrict_mem hC,hb n] with q hq hlocal
    rw [hzC q hq] at hlocal
    exact hlocal

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let C := nativeCore G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (α : F) (q : P) => (α q).toContinuousMultilinearMap
    let readOne := fun (α : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor α) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : V₃)
    let W := fun (v : V₃) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let k := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,k) + v (b,k,a) + v (k,a,b)
    ∀ (β B : ℕ → F) (δ : ℕ → Lp V₁ 2 μ)
      (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n))) →
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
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
    (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n) q) i) →
    (∀ n side, ∀ᵐ x ∂ρ side, u n (endRead side x) = f side n x) →
    (∀ n side, ∀ᵐ x ∂ρ side, D n (endRead side x) =
      2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 + ‖E side n x‖ ^ 2)) →
    let bound := fun (n : ℕ) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      LocalChartCutBound S q (Γ n) Y (u n q) (D n q)
    let read := fun (γ : F) (q : P) (Y : Fin 4 → TangentSpace (𝓡 4) q) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    (∀ n side, ∀ᵐ x ∂ρ side,
      LocalChartCutBound S (endRead side x) (Γ n) (frame side (z side x))
        (u n (endRead side x)) (D n (endRead side x))) ∧
    (∀ side, ∀ᵐ x ∂ρ side,
      let q := endRead side x
      let Y := frame side (z side x)
      1 < x.1 ∧ ∀ n, bound n q Y ∧ u n q = read (Γ n) q Y ∧
        0 ≤ D n q ∧ D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n x‖ ^ 2 ∧
        ‖u n q - d x.1 • read (β n) q Y‖ ^ 2 = ‖χ' x.1 • value side n x‖ ^ 2 ∧
        (x.1 ≤ 5 / 4 → u n q = read (β n) q Y ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
        (7 / 4 ≤ x.1 → u n q = 0 ∧ D n q = 0) ∧
        (D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0)) ∧
        (x.1 ≤ 5 / 4 → D n q = 0 → δ n q = 0)) ∧
    (∀ side, ∀ᵐ a ∂nativeEndCylinderVolume K ν side,
      let q := (c side a).val
      let Y := frame side (c side a)
      ∀ n, bound n q Y ∧ u n q = read (Γ n) q Y) ∧
    ∃ Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ q ∈ C, Y q = e' q) ∧
      (∀ side (p : R side), Y p.val = frame side p) ∧
      (∀ side, ∀ᵐ q ∂μ.restrict (R side), ∀ n,
        bound n q (Y q) ∧ u n q = read (Γ n) q (Y q)) ∧
      ((∀ n, ∀ᵐ q ∂μ.restrict C, bound n q (e' q)) →
        (∀ n, ∀ᵐ q ∂μ, bound n q (Y q)) ∧ (∀ᵐ q ∂μ, ∀ n, bound n q (Y q))) ∧
      ∀ Z : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, Z q = e' q) →
        (∀ side (p : R side), Z p.val = frame side p) →
        (∀ n, ∀ᵐ q ∂μ.restrict C, bound n q (Z q)) →
        ∀ n, ∀ᵐ q ∂μ, LocalChartCutBound S q (Γ n) (Z q) (u n q) (D n q) := both_physical_ends_supply_the_chart_cut_bound_almost_everywhere.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndsSupplyTheChartCutBoundAlmostEverywhere
