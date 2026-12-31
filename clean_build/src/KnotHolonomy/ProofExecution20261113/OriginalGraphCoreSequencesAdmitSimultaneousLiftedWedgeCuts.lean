import KnotHolonomy.ProofExecution20261113.OriginalRealTwoFormsAndSignedWedgesShareTheSameSmoothAxisLift
import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesSpatiallyCompactFiniteCutApproximations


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
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (closedGraph)
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (valueRead jetRead)
open OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
open OriginalTwoCutEndsPreserveTheActualSelfDualPairing
open OriginalTwoUncutEndsGlueToTheirActualBody

open KnotHolonomy.Dots.Development
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalGraphCoreSequencesAdmitSimultaneousLiftedWedgeCuts

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/- Select on the full uniformizing source.  This choice is made before
the cutoff or finite end corrections enter, so a single input lift can
be used for both the off-axis and the axial germ calculations. -/
private theorem select_input_lift (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ Z : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ∃ l : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ l U ∧
        (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
          l y.val v = Z (ASDAdjoint.coverPoint ν C y)
            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          l (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = l z v) →
    ∃ lift : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ (lift s) U ∧
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        lift s y.val v = Z (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j)) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Z h
  refine ⟨fun s => Classical.choose (h s), ?_⟩
  intro s C U
  exact ⟨(Classical.choose_spec (h s)).1, (Classical.choose_spec (h s)).2.1⟩

/- The body has a strict margin below the start of the transition.
It gives a single neighbourhood for all rows and their exterior derivatives,
without intersecting countably many neighbourhoods. -/
private theorem common_chart_neighbourhood (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let H := actualCompletedHeight disk
    ∀ (Γ Z : ℕ → F),
    (∀ n (p : P), H p.val < 5 / 4 → Γ n p = Z n p) →
    ∀ q : P, H q.val ≤ 1 →
    let t := extChartAt (𝓡 4) q
    let z := chartAt (Model 4) q q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let coord := fun (α : F) (y : Model 4) =>
      (Complex.ofRealCLM.compContinuousAlternatingMap (α (t.symm y))).compContinuousLinearMap
        (L y)
    ∀ᶠ y in 𝓝 z, ∀ n,
      coord (Γ n) y = coord (Z n) y ∧
      extDeriv (coord (Γ n)) y = extDeriv (coord (Z n)) y := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro F H Γ Z heq q hq t z L coord
  have hsrc : q ∈ t.source := mem_extChartAt_source q
  have ht : t.target ∈ 𝓝 z :=
    (isOpen_extChartAt_target q).mem_nhds (t.map_source hsrc)
  have hi : ContinuousAt t.symm z :=
    (continuousOn_extChartAt_symm q).continuousAt ht
  have hh : Continuous (fun p : P => H p.val) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hg : ContinuousAt (fun y => H (t.symm y).val) z :=
    hh.continuousAt.comp hi
  have hl : t.symm z = q := t.left_inv hsrc
  have hlt : H (t.symm z).val < 5 / 4 := by
    rw [hl]
    exact lt_of_le_of_lt hq (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 z, ∀ n, coord (Γ n) y = coord (Z n) y := by
    filter_upwards [hg.tendsto.eventually (gt_mem_nhds hlt)] with y hy
    intro n
    dsimp only [coord]
    rw [heq n (t.symm y) hy]
  filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
  intro n
  have hsame : coord (Γ n) =ᶠ[𝓝 y] coord (Z n) := hy.mono fun _ h => h n
  refine ⟨hsame.eq_of_nhds, ?_⟩
  unfold extDeriv
  rw [hsame.fderiv_eq]

theorem graph_core_sequences_admit_simultaneous_lifted_wedge_cuts :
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
  S.GeometryConditions →
  ∀ (hn : (ν : ℝ) ≠ 0)
    (c : ∀ side, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ side, ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
  (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
  ∀ (β : ℕ → Core) (χ χ' : ℝ → ℝ),
  ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
  (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
  (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
  (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
  ∀ (m : Bool → ℕ → ℕ)
    (b : ∀ side n, Fin (m side n) →
      OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core
        (ASDGeometry.endKnot (K := K) side) ν hn)
    (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i) ∧ HasCompactSupport (w side n i) ∧
      tsupport (w side n i) ⊆ Ioi 1) →
    (∀ side n i, IsCompact (closure {q : EndBase K side |
      (b side n i).val q ≠ 0})) →
  let H := actualCompletedHeight disk
  let ℓ := fun y : M => 1 - χ (H y)
  let primitive := fun side n (t : ℝ) (p : EndBase K side) =>
    ∑ i, w side n i t • (b side n i).val p
  let velocity := fun (side : Bool) (a : NativeEndCylinder K side)
      (v : TangentSpace (𝓡 3) a.1) (r : ℝ) =>
    let p : UnitS3 × Completion.PositiveTime :=
      (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
    (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) a.1 v,r) : Model 4)
  ∃ (B : ℕ → F)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
    let Γ : ℕ → F := fun n q => ℓ q.val • (β n).val q + B n q
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
    (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
    (∀ n (q : P), q ∈ nativeCore G → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
    (∀ n (q : P), H q.val ≤ 1 → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
    (∀ q : P, H q.val ≤ 1 →
      let t := extChartAt (𝓡 4) q
      let z := chartAt (Model 4) q q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let coord := fun (α : F) (y : Model 4) =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (α (t.symm y))).compContinuousLinearMap
          (L y)
      ∀ᶠ y in 𝓝 z, ∀ n,
        coord (Γ n) y = coord (β n).val y ∧
        extDeriv (coord (Γ n)) y = extDeriv (coord (β n).val) y) ∧
    (∀ n side (a : NativeEndCylinder K side),
      ∀ (v u : TangentSpace (𝓡 3) a.1) (r t : ℝ),
        B n (c side a).val ![velocity side a v r,velocity side a u t] =
          -χ' a.2.val * (r * primitive side n a.2.val a.1 u -
            t * primitive side n a.2.val a.1 v)) ∧
    ∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
      (∀ n (q : P), 7 / 4 < τ q.val → Γ n q = 0) ∧
      ∀ n s, let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
          7 / 4 < τ (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ F e Dref tensor hodge readZero readOne Core hG hn c frame hframe
    β χ χ' hχ hd hc hbox hlo hhi m b w hw hb H ℓ primitive velocity
  -- First keep the correction and its full lift paired at each index.
  -- A second choice performed after projecting out the correction could
  -- otherwise lose the particular lift to which the support proof applies.
  have one (n : ℕ) :
      ∃ (B : F)
        (lift : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        let Γ : F := fun q => ℓ q.val • (β n).val q + B q
        CovariantSobolev.SmoothTensor ℝ (tensor Γ) ∧
        (∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let coverMap := ASDGeometry.uniformizingMap G ν C
          ContDiffOn ℝ ∞ (lift s) U ∧
          (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
            lift s y.val v = Γ (ASDAdjoint.coverPoint ν C y)
              (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
          ∀ z ∈ U, 7 / 4 ≤ H (coverMap z) → lift s z = 0) ∧
        (∀ q : P, 7 / 4 ≤ H q.val → Γ q = 0) ∧
        (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 →
          ∀ᶠ p in 𝓝 q, Γ p = (β n).val p) ∧
        ∀ side (a : NativeEndCylinder K side),
          ∀ (v u : TangentSpace (𝓡 3) a.1) (r t : ℝ),
            B (c side a).val ![velocity side a v r,velocity side a u t] =
              -χ' a.2.val * (r * primitive side n a.2.val a.1 u -
                t * primitive side n a.2.val a.1 v) := by
    have smooth : CovariantSobolev.SmoothTensor ℝ (tensor (β n).val) :=
      (β n).property.2.1
    obtain ⟨liftZ, hliftZ⟩ :=
      select_input_lift S (β n).val (β n).property.2.2.2.1
    have cut :=
      OriginalRealTwoFormsAndSignedWedgesShareTheSameSmoothAxisLift.real_two_forms_and_signed_wedges_share_the_same_smooth_axis_lift
        S hG hn (fun side => m side n) (fun side => b side n)
        (fun side => hb side n) (fun side => w side n) (fun side => hw side n)
        χ χ' hχ hd hc hbox hlo hhi c frame hframe (β n).val smooth liftZ hliftZ
    obtain ⟨B, liftB, data⟩ := cut
    let lift := fun (s : Completion.Surface disk) (z : Model 4) =>
      let coverMap := ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
      ℓ (coverMap z) • liftZ s z + liftB s z
    obtain ⟨_, _, hs, hz, _, _, hcore, _, hcover, _, _, _, _, _, _, _, hend, _⟩ := data
    refine ⟨B, lift, ?_⟩
    intro Γ
    refine ⟨hs, ?_, hz, hcore, ?_⟩
    · intro s C U coverMap
      obtain ⟨hsm, heq, hzero, _⟩ := hcover s
      exact ⟨hsm, heq, hzero⟩
    · intro side a
      exact (hend side a).1
  choose B liftΓ hcut using one
  refine ⟨B, liftΓ, ?_⟩
  intro Γ
  have hs (n : ℕ) : CovariantSobolev.SmoothTensor ℝ (tensor (Γ n)) :=
    (hcut n).1
  have hsm (n : ℕ) (s : Completion.Surface disk) :
      ContDiffOn ℝ ∞ (liftΓ n s)
        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) :=
    ((hcut n).2.1 s).1
  have hread (n : ℕ) (s : Completion.Surface disk) :
      let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j)) :=
    ((hcut n).2.1 s).2.1
  -- Keep the height comparison uniform in n, including over the axis.
  have changeHeight (τ : M → ℝ) (hτ : ∀ x, 7 / 4 < τ x → 7 / 4 < H x) :
      (∀ n (q : P), 7 / 4 < τ q.val → Γ n q = 0) ∧
      ∀ n s, let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
          7 / 4 < τ (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0 := by
    constructor
    · intro n q hq
      exact (hcut n).2.2.1 q (hτ q.val hq).le
    · intro n s C z hu hz
      exact ((hcut n).2.1 s).2.2 z hu
        (hτ (ASDGeometry.uniformizingMap G ν C z) hz).le
  obtain ⟨hz, hlz⟩ := changeHeight H (fun _ h => h)
  refine ⟨hs, hsm, hread, hz, hlz, ?_, ?_, ?_, ?_, changeHeight⟩
  · intro n q hq
    exact (hcut n).2.2.2.1 q (Or.inl hq)
  · intro n q hq
    have ht : H q.val < 5 / 4 := lt_of_le_of_lt hq (by norm_num)
    exact (hcut n).2.2.2.1 q (Or.inr ht)
  · refine common_chart_neighbourhood G Γ (fun n => (β n).val) ?_
    intro n p hp
    have hnear : ∀ᶠ r in 𝓝 p, Γ n r = (β n).val r :=
      (hcut n).2.2.2.1 p (Or.inr hp)
    exact hnear.self_of_nhds
  · intro n side a
    exact (hcut n).2.2.2.2 side a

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
  S.GeometryConditions →
  ∀ (hn : (ν : ℝ) ≠ 0)
    (c : ∀ side, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ side, ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
  (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
  ∀ (β : ℕ → Core) (χ χ' : ℝ → ℝ),
  ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
  (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
  (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
  (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
  ∀ (m : Bool → ℕ → ℕ)
    (b : ∀ side n, Fin (m side n) →
      OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core
        (ASDGeometry.endKnot (K := K) side) ν hn)
    (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i) ∧ HasCompactSupport (w side n i) ∧
      tsupport (w side n i) ⊆ Ioi 1) →
    (∀ side n i, IsCompact (closure {q : EndBase K side |
      (b side n i).val q ≠ 0})) →
  let H := actualCompletedHeight disk
  let ℓ := fun y : M => 1 - χ (H y)
  let primitive := fun side n (t : ℝ) (p : EndBase K side) =>
    ∑ i, w side n i t • (b side n i).val p
  let velocity := fun (side : Bool) (a : NativeEndCylinder K side)
      (v : TangentSpace (𝓡 3) a.1) (r : ℝ) =>
    let p : UnitS3 × Completion.PositiveTime :=
      (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
    (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) a.1 v,r) : Model 4)
  ∃ (B : ℕ → F)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
    let Γ : ℕ → F := fun n q => ℓ q.val • (β n).val q + B n q
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
    (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
    (∀ n (q : P), q ∈ nativeCore G → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
    (∀ n (q : P), H q.val ≤ 1 → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
    (∀ q : P, H q.val ≤ 1 →
      let t := extChartAt (𝓡 4) q
      let z := chartAt (Model 4) q q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let coord := fun (α : F) (y : Model 4) =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (α (t.symm y))).compContinuousLinearMap
          (L y)
      ∀ᶠ y in 𝓝 z, ∀ n,
        coord (Γ n) y = coord (β n).val y ∧
        extDeriv (coord (Γ n)) y = extDeriv (coord (β n).val) y) ∧
    (∀ n side (a : NativeEndCylinder K side),
      ∀ (v u : TangentSpace (𝓡 3) a.1) (r t : ℝ),
        B n (c side a).val ![velocity side a v r,velocity side a u t] =
          -χ' a.2.val * (r * primitive side n a.2.val a.1 u -
            t * primitive side n a.2.val a.1 v)) ∧
    ∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
      (∀ n (q : P), 7 / 4 < τ q.val → Γ n q = 0) ∧
      ∀ n s, let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
          7 / 4 < τ (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0 := graph_core_sequences_admit_simultaneous_lifted_wedge_cuts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGraphCoreSequencesAdmitSimultaneousLiftedWedgeCuts
