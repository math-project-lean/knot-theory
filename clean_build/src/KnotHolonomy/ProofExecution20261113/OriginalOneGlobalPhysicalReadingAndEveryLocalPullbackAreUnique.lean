import KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalChartCovectorsGiveOnePhysicalOneForm
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalNullSetsInEveryRegularChart

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGlobalPhysicalReadingAndEveryLocalPullbackAreUnique

universe u

section CountableCover

variable {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]

/- Only the countable subfamily is used for the intersection of full
   measure sets. The predicate itself need not be measurable. -/
private theorem global_of_source_readings
    (μ : Measure P) (U : P → Set P)
    (hopen : ∀ p, IsOpen (U p)) (hmem : ∀ p, p ∈ U p)
    (J : P → Prop) (hJ : ∀ p, ∀ᵐ q ∂μ.restrict (U p), J q) :
    ∀ᵐ q ∂μ, J q := by
  have hcover : (univ : Set P) ⊆ ⋃ p, U p := by
    intro q _
    exact mem_iUnion.mpr ⟨q, hmem q⟩
  obtain ⟨A, hcount, hsub⟩ :=
    (isLindelof_univ : IsLindelof (univ : Set P)).elim_countable_subcover
      U hopen hcover
  let _ : Countable A := hcount.to_subtype
  have hsource (p : A) : ∀ᵐ q ∂μ, q ∈ U p.val → J q :=
    (ae_restrict_iff' (hopen p.val).measurableSet).mp (hJ p.val)
  filter_upwards [ae_all_iff.mpr hsource] with q hq
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hsub (mem_univ q))
  obtain ⟨hpA, hqp⟩ := mem_iUnion.mp hp
  exact hq ⟨p, hpA⟩ hqp

end CountableCover

section Pullback

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

private def chartForward (p q : P) : Model 4 →L[ℝ] Model 4 :=
  mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p) q

private def chartBackward (p : P) (z : Model 4) : Model 4 →L[ℝ] Model 4 :=
  let e := extChartAt (𝓡 4) p
  mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z

/- The target is open for the boundaryless model, so the within derivative
   used by the physical form agrees here with the full inverse derivative. -/
private theorem backward_eq (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    chartBackward p z = mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm z := by
  unfold chartBackward
  exact mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target p).mem_nhds hz)

private theorem backward_range (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    chartBackward p z = mfderivWithin (𝓡 4) (𝓡 4)
      (extChartAt (𝓡 4) p).symm (Set.range (⇑(𝓡 4))) z := by
  rw [backward_eq p z hz, ModelWithCorners.range_eq_univ, mfderivWithin_univ]

variable [IsManifold (𝓡 4) ∞ P]

private theorem backward_forward (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) (v : Model 4) :
    chartBackward p z (chartForward p ((extChartAt (𝓡 4) p).symm z) v) = v := by
  rw [backward_range p z hz]
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
    (I := 𝓡 4) (x := p) hz
  exact congrArg (fun D : Model 4 →L[ℝ] Model 4 => D v) h

private def pulled (p : P) (α : P → Model 4 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (α ((extChartAt (𝓡 4) p).symm z)).comp (chartBackward p z)

/- Pulling back and applying to a forward derivative recovers the
   physical evaluation, without requiring any continuity of the frame. -/
private theorem pulled_eval (p : P) (α : P → Model 4 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) p).target) (v : Model 4) :
    pulled p α z (chartForward p ((extChartAt (𝓡 4) p).symm z) v) =
      α ((extChartAt (𝓡 4) p).symm z) v := by
  unfold pulled
  rw [ContinuousLinearMap.comp_apply, backward_forward p z hz v]

private theorem pulled_eval_image (p q : P)
    (hq : q ∈ (extChartAt (𝓡 4) p).source)
    (α : P → Model 4 →L[ℝ] ℝ) (v : Model 4) :
    pulled p α (extChartAt (𝓡 4) p q) (chartForward p q v) = α q v := by
  have h := pulled_eval p α _ ((extChartAt (𝓡 4) p).map_source hq) v
  rw [(extChartAt (𝓡 4) p).left_inv hq] at h
  exact h

private theorem physical_eq_on_source (p : P)
    (α β : P → Model 4 →L[ℝ] ℝ)
    (heq : EqOn (pulled p α) (pulled p β) (extChartAt (𝓡 4) p).target) :
    EqOn α β (extChartAt (𝓡 4) p).source := by
  intro q hq
  apply ContinuousLinearMap.ext
  intro v
  have h := heq ((extChartAt (𝓡 4) p).map_source hq)
  exact (pulled_eval_image p q hq α v).symm.trans
    ((congrArg (fun L : Model 4 →L[ℝ] ℝ => L (chartForward p q v)) h).trans
      (pulled_eval_image p q hq β v))

private theorem physical_eq (α β : P → Model 4 →L[ℝ] ℝ)
    (heq : ∀ p, EqOn (pulled p α) (pulled p β) (extChartAt (𝓡 4) p).target) :
    α = β := by
  funext q
  exact physical_eq_on_source q α β (heq q) (mem_extChartAt_source (I := 𝓡 4) q)

private def chartReads (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ) (U : Set (Model 4)) : Prop :=
  ∀ᵐ z ∂volume.restrict U,
    let q := (extChartAt (𝓡 4) p).symm z
    ∀ i, T z (chartForward p q (A q i)) = y q i

private theorem pullback_reads (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p : P) (α : P → Model 4 →L[ℝ] ℝ)
    (hread : ∀ᵐ z ∂volume.restrict (extChartAt (𝓡 4) p).target,
      let q := (extChartAt (𝓡 4) p).symm z
      ∀ i, α q (A q i) = y q i) :
    chartReads A y p (pulled p α) (extChartAt (𝓡 4) p).target := by
  have ht := (isOpen_extChartAt_target (I := 𝓡 4) p).measurableSet
  unfold chartReads
  filter_upwards [ae_restrict_mem (μ := volume) ht, hread] with z hz h
  let q := (extChartAt (𝓡 4) p).symm z
  change ∀ i, pulled p α z (chartForward p q (A q i)) = y q i
  intro i
  exact (pulled_eval p α z hz (A q i)).trans (h i)

end Pullback

section Transfer

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- The uniqueness supplied by the regularity argument is stated with
   its own witness T on the left. First compare the new representative
   with T on the full target and then restrict that comparison to U. -/
private def uniqueReading (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ) : Prop :=
  ∀ U : Set (Model 4), IsOpen U → U ⊆ (extChartAt (𝓡 4) p).target →
    ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
      chartReads A y p T' U → EqOn T T' U

private theorem transfer_unique (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p : P) (T B : Model 4 → Model 4 →L[ℝ] ℝ)
    (hu : uniqueReading A y p T)
    (hc : ContinuousOn B (extChartAt (𝓡 4) p).target)
    (hr : chartReads A y p B (extChartAt (𝓡 4) p).target) :
    uniqueReading A y p B := by
  have hTB := hu _ (isOpen_extChartAt_target (I := 𝓡 4) p) (Subset.rfl) B hc hr
  intro U ho hs T' hc' hr' z hz
  exact (hTB (hs hz)).symm.trans (hu U ho hs T' hc' hr' hz)

variable [IsManifold (𝓡 4) ∞ P]

private theorem unique_from_pullbacks (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (α β : P → Model 4 →L[ℝ] ℝ)
    (hu : ∀ p, uniqueReading A y p (pulled p α))
    (hc : ∀ p, ContinuousOn (pulled p β) (extChartAt (𝓡 4) p).target)
    (hr : ∀ p, chartReads A y p (pulled p β) (extChartAt (𝓡 4) p).target) :
    β = α := by
  symm
  apply physical_eq
  intro p
  exact hu p _ (isOpen_extChartAt_target (I := 𝓡 4) p) (Subset.rfl)
    (pulled p β) (hc p) (hr p)

end Transfer

theorem one_global_physical_reading_and_every_local_pullback_are_unique :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let c := fun p : P => extChartAt (𝓡 4) p;
  let j : ∀ (_p q : P), TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
    fun p q => mfderiv (𝓡 4) (𝓡 4) (c p) q;
  let F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ (y : P → Model 4),
  let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
    fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
  (∀ p : P, ∃ T : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ T (c p).target ∧
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, T w (F p w i) = y ((c p).symm w) i) ∧
    ∀ U : Set (Model 4), IsOpen U → U ⊆ (c p).target →
      ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
        (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F p w i) = y ((c p).symm w) i) →
        EqOn T T' U) →
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp (E p z)) (c p).target) ∧
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) ∧
    (∀ p : P, ∀ᵐ w ∂volume.restrict (c p).target, ∀ i,
      ((α ((c p).symm w)).comp (E p w)) (F p w i) = y ((c p).symm w) i) ∧
    (∀ p : P, ∀ U : Set (Model 4), IsOpen U → U ⊆ (c p).target →
      ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
        (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F p w i) = y ((c p).symm w) i) →
        EqOn (fun w => (α ((c p).symm w)).comp (E p w)) T' U) ∧
    (∀ α' : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContinuousOn (fun z => (α' ((c p).symm z)).comp (E p z)) (c p).target) →
      (∀ᵐ q ∂μ, ∀ i, α' q (e q i) = y q i) → α' = α) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ e hS hFrames c j F y E hlocal
  let _ := G.ambientSecondCountable
  obtain ⟨α, hα, hsource⟩ :=
    OriginalTheActualLocalChartCovectorsGiveOnePhysicalOneForm.the_actual_local_chart_covectors_give_one_physical_one_form
      S hS hFrames y hlocal
  have hglobal : ∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i :=
    global_of_source_readings μ (fun p => (c p).source)
      (fun p => isOpen_extChartAt_source (I := 𝓡 4) p)
      (fun p => mem_extChartAt_source (I := 𝓡 4) p)
      (fun q => ∀ i, α q (e q i) = y q i) hsource
  have htransport (p : P) (J : P → Prop) (hJ : ∀ᵐ q ∂μ, J q) :
      ∀ᵐ w ∂volume.restrict (c p).target, J ((c p).symm w) := by
    have hnull :=
      OriginalTheSamePhysicalNullSetsInEveryRegularChart.the_same_physical_null_sets_in_every_regular_chart
        S hS hFrames p
    exact (hnull.2.1 J).mp (ae_restrict_of_ae hJ)
  have hreads (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (hβ : ∀ᵐ q ∂μ, ∀ i, β q (e q i) = y q i) (p : P) :
      chartReads e y p (pulled p β) (c p).target :=
    pullback_reads e y p β
      (htransport p (fun q => ∀ i, β q (e q i) = y q i) hβ)
  have hu (p : P) : uniqueReading e y p (pulled p α) := by
    obtain ⟨T, _, _, hT⟩ := hlocal p
    exact transfer_unique e y p T (pulled p α) hT
      (hα p).continuousOn (hreads α hglobal p)
  refine ⟨α, hα, hglobal, hreads α hglobal, hu, ?_⟩
  intro β hc hβ
  exact unique_from_pullbacks e y α β hu hc (hreads β hβ)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let c := fun p : P => extChartAt (𝓡 4) p;
  let j : ∀ (_p q : P), TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
    fun p q => mfderiv (𝓡 4) (𝓡 4) (c p) q;
  let F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ (y : P → Model 4),
  let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
    fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
  (∀ p : P, ∃ T : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ T (c p).target ∧
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, T w (F p w i) = y ((c p).symm w) i) ∧
    ∀ U : Set (Model 4), IsOpen U → U ⊆ (c p).target →
      ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
        (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F p w i) = y ((c p).symm w) i) →
        EqOn T T' U) →
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp (E p z)) (c p).target) ∧
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) ∧
    (∀ p : P, ∀ᵐ w ∂volume.restrict (c p).target, ∀ i,
      ((α ((c p).symm w)).comp (E p w)) (F p w i) = y ((c p).symm w) i) ∧
    (∀ p : P, ∀ U : Set (Model 4), IsOpen U → U ⊆ (c p).target →
      ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
        (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F p w i) = y ((c p).symm w) i) →
        EqOn (fun w => (α ((c p).symm w)).comp (E p w)) T' U) ∧
    (∀ α' : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContinuousOn (fun z => (α' ((c p).symm z)).comp (E p z)) (c p).target) →
      (∀ᵐ q ∂μ, ∀ i, α' q (e q i) = y q i) → α' = α) := one_global_physical_reading_and_every_local_pullback_are_unique.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGlobalPhysicalReadingAndEveryLocalPullbackAreUnique
