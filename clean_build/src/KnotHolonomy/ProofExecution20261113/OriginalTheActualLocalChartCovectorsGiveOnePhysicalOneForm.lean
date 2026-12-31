import KnotHolonomy.ProofExecution20261113.OriginalAnyTwoSmoothChartReadingsAgreeOnTheActualPhysicalFrame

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalChartCovectorsGiveOnePhysicalOneForm

universe u

section ChangeOfChart

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- Both derivatives are recorded in the model vector space. The base of
   the inverse derivative is the inverse image of the actual argument.
   In particular we keep the target set in its definition. -/
private def chartForward (p q : P) : Model 4 →L[ℝ] Model 4 :=
  mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p) q

private def chartBackward (p : P) (z : Model 4) : Model 4 →L[ℝ] Model 4 :=
  let e := extChartAt (𝓡 4) p
  mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z

private def overlap (p r : P) : Set (Model 4) :=
  (extChartAt (𝓡 4) p).target ∩
    (extChartAt (𝓡 4) p).symm ⁻¹' (extChartAt (𝓡 4) r).source

private def changeChart (p r : P) : Model 4 → Model 4 :=
  (extChartAt (𝓡 4) r) ∘ (extChartAt (𝓡 4) p).symm

private theorem overlap_open (p r : P) : IsOpen (overlap p r) :=
  (continuousOn_extChartAt_symm (I := 𝓡 4) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) p) (isOpen_extChartAt_source (I := 𝓡 4) r)

private theorem image_in_overlap (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source) :
    extChartAt (𝓡 4) p q ∈ overlap p r := by
  let e := extChartAt (𝓡 4) p
  refine ⟨e.map_source hp, ?_⟩
  change e.symm (e q) ∈ (extChartAt (𝓡 4) r).source
  rw [e.left_inv hp]
  exact hr

private theorem transition_at_image (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source) :
    changeChart p r (extChartAt (𝓡 4) p q) = extChartAt (𝓡 4) r q := by
  let e := extChartAt (𝓡 4) p
  exact congrArg (fun y => extChartAt (𝓡 4) r y) (e.left_inv hp)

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

private theorem forward_backward (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) (v : Model 4) :
    chartForward p ((extChartAt (𝓡 4) p).symm z) (chartBackward p z v) = v := by
  rw [backward_range p z hz]
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := 𝓡 4) (x := p) hz
  exact congrArg (fun D : Model 4 →L[ℝ] Model 4 => D v) h

private theorem inverse_smooth (p : P) {z : Model 4}
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) p).symm z :=
  (contMDiffWithinAt_extChartAt_symm_target p hz).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)

private theorem transition_smooth (p r : P) (z : Model 4) (hz : z ∈ overlap p r) :
    ContDiffAt ℝ ∞ (changeChart p r) z := by
  have hr : (extChartAt (𝓡 4) p).symm z ∈ (chartAt (Model 4) r).source := by
    rw [← extChartAt_source (𝓡 4) r]
    exact hz.2
  have hc := contMDiffAt_extChartAt' (I := 𝓡 4) (x := r) (n := ∞) hr
  exact (hc.comp z (inverse_smooth p hz.1)).contDiffAt

/- On the entire overlap the ordinary derivative of the transition factors
   through the tangent space of the common physical point. -/
private theorem transition_derivative (p r : P) (z : Model 4) (hz : z ∈ overlap p r) :
    fderiv ℝ (changeChart p r) z =
      (chartForward r ((extChartAt (𝓡 4) p).symm z)).comp (chartBackward p z) := by
  have hr : (extChartAt (𝓡 4) p).symm z ∈ (chartAt (Model 4) r).source := by
    rw [← extChartAt_source (𝓡 4) r]
    exact hz.2
  have hd := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓡 4) hr)
    ((inverse_smooth p hz.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  rw [backward_eq p z hz.1]
  exact hd

private def transported (p r : P) (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (T (changeChart p r z)).comp (fderiv ℝ (changeChart p r) z)

private theorem transported_continuous (p r : P)
    (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (hT : ContDiffOn ℝ ∞ T (extChartAt (𝓡 4) r).target) :
    ContinuousOn (transported p r T) (overlap p r) := by
  have hφ : ContDiffOn ℝ ∞ (changeChart p r) (overlap p r) :=
    fun z hz => (transition_smooth p r z hz).contDiffWithinAt
  have hmaps : MapsTo (changeChart p r) (overlap p r) (extChartAt (𝓡 4) r).target :=
    fun _ hz => (extChartAt (𝓡 4) r).map_source hz.2
  have hD := hφ.continuousOn_fderiv_of_isOpen (overlap_open p r) (by simp)
  exact (hT.continuousOn.comp hφ.continuousOn hmaps).clm_comp hD

/- The identity holds on every tangent vector. We will first need it on
   the measured frame and then, after using uniqueness, on arbitrary vectors. -/
private theorem transported_on_vector (p r : P)
    (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ overlap p r) (v : Model 4) :
    transported p r T z (chartForward p ((extChartAt (𝓡 4) p).symm z) v) =
      T (changeChart p r z) (chartForward r ((extChartAt (𝓡 4) p).symm z) v) := by
  unfold transported
  rw [transition_derivative p r z hz, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, backward_forward p z hz.1 v]

private theorem transported_at_image (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source)
    (T : Model 4 → Model 4 →L[ℝ] ℝ) (v : Model 4) :
    transported p r T (extChartAt (𝓡 4) p q) (chartForward p q v) =
      T (extChartAt (𝓡 4) r q) (chartForward r q v) := by
  have h := transported_on_vector p r T _ (image_in_overlap p r q hp hr) v
  rw [(extChartAt (𝓡 4) p).left_inv hp, transition_at_image p r q hp] at h
  exact h

end ChangeOfChart

section Comparison

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/- Record exactly the readings used to characterize the continuous chart
   representative. No regularity of A is required. -/
private def reads (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ) (U : Set (Model 4)) : Prop :=
  ∀ᵐ z ∂volume.restrict U,
    let q := (extChartAt (𝓡 4) p).symm z
    ∀ i, T z (chartForward p q (A q i)) = y q i

private def agrees (A : P → Fin 4 → Model 4) (p r : P)
    (T T' : Model 4 → Model 4 →L[ℝ] ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict (extChartAt (𝓡 4) p).target,
    let q := (extChartAt (𝓡 4) p).symm z
    q ∈ (extChartAt (𝓡 4) r).source → ∀ i,
      T z (chartForward p q (A q i)) =
        T' (extChartAt (𝓡 4) r q) (chartForward r q (A q i))

private theorem transported_reads (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p r : P) (T T' : Model 4 → Model 4 →L[ℝ] ℝ)
    (h : reads A y p T (extChartAt (𝓡 4) p).target)
    (hcmp : agrees A p r T T') :
    reads A y p (transported p r T') (overlap p r) := by
  have hsub : overlap p r ⊆ (extChartAt (𝓡 4) p).target := inter_subset_left
  unfold reads at h ⊢
  unfold agrees at hcmp
  filter_upwards [ae_restrict_mem (μ := volume) (overlap_open p r).measurableSet,
    ae_restrict_of_ae_restrict_of_subset hsub h,
    ae_restrict_of_ae_restrict_of_subset hsub hcmp] with z hz hread heq
  let q := (extChartAt (𝓡 4) p).symm z
  change ∀ i, transported p r T' z (chartForward p q (A q i)) = y q i
  intro i
  exact (transported_on_vector p r T' z hz (A q i)).trans
    ((heq hz.2 i).symm.trans (hread i))

private def localValue (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (q : P) : Model 4 →L[ℝ] ℝ :=
  (T (extChartAt (𝓡 4) p q)).comp (chartForward p q)

private theorem common_value (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (p r : P) (T T' : Model 4 → Model 4 →L[ℝ] ℝ)
    (h : reads A y p T (extChartAt (𝓡 4) p).target)
    (huniq : ∀ U : Set (Model 4), IsOpen U → U ⊆ (extChartAt (𝓡 4) p).target →
      ∀ B : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn B U →
        reads A y p B U → EqOn T B U)
    (hT' : ContDiffOn ℝ ∞ T' (extChartAt (𝓡 4) r).target)
    (hcmp : agrees A p r T T')
    (q : P) (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source) :
    localValue p T q = localValue r T' q := by
  have heq := huniq (overlap p r) (overlap_open p r) inter_subset_left
    (transported p r T') (transported_continuous p r T' hT')
    (transported_reads A y p r T T' h hcmp)
  have hq := heq (image_in_overlap p r q hp hr)
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : Model 4 →L[ℝ] ℝ => L (chartForward p q v)) hq).trans
    (transported_at_image p r q hp hr T' v)

private theorem recover_chart (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (α : P → Model 4 →L[ℝ] ℝ)
    (hα : ∀ q ∈ (extChartAt (𝓡 4) p).source, α q = localValue p T q)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    (α ((extChartAt (𝓡 4) p).symm z)).comp (chartBackward p z) = T z := by
  rw [hα _ ((extChartAt (𝓡 4) p).map_target hz)]
  apply ContinuousLinearMap.ext
  intro v
  unfold localValue
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    forward_backward p z hz, (extChartAt (𝓡 4) p).right_inv hz]

end Comparison

section MeasuredValues

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [MeasurableSpace P] [BorelSpace P]

/- Restrict to one source before replacing the local expression. No union
   of exceptional sets indexed by the whole manifold is taken here. -/
private theorem source_values (μ : Measure P) (A : P → Fin 4 → Model 4)
    (y : P → Model 4) (p : P) (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (α : P → Model 4 →L[ℝ] ℝ)
    (hα : ∀ q ∈ (extChartAt (𝓡 4) p).source, α q = localValue p T q)
    (hread : ∀ᵐ q ∂μ.restrict (extChartAt (𝓡 4) p).source, ∀ i,
      T (extChartAt (𝓡 4) p q) (chartForward p q (A q i)) = y q i) :
    ∀ᵐ q ∂μ.restrict (extChartAt (𝓡 4) p).source, ∀ i, α q (A q i) = y q i := by
  have hs : MeasurableSet (extChartAt (𝓡 4) p).source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  filter_upwards [ae_restrict_mem (μ := μ) hs, hread] with q hq hv
  intro i
  rw [hα q hq]
  exact hv i

end MeasuredValues

theorem the_actual_local_chart_covectors_give_one_physical_one_form :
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
    (∀ p : P, ∀ᵐ q ∂μ.restrict (c p).source, ∀ i, α q (e q i) = y q i) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ e hS hFrames c j F y E hlocal
  choose T hsmooth hread hunique using hlocal
  have hpair (p r : P) :
      (∀ᵐ q ∂μ.restrict (c p).source, ∀ i,
        T p (c p q) (j p q (e q i)) = y q i) ∧
      agrees e p r (T p) (T r) :=
    OriginalAnyTwoSmoothChartReadingsAgreeOnTheActualPhysicalFrame.any_two_smooth_chart_readings_agree_on_the_actual_physical_frame
      S hS hFrames y p r (T p) (T r) (hread p) (hread r)
  let α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => (T q (c q q)).comp (j q q)
  have hα : ∀ p : P, ∀ q ∈ (c p).source, α q = localValue p (T p) q := by
    intro p q hq
    exact (common_value e y p q (T p) (T q) (hread p) (hunique p)
      (hsmooth q) (hpair p q).2 q hq (mem_extChartAt_source (I := 𝓡 4) q)).symm
  refine ⟨α, ?_, ?_⟩
  · intro p
    apply (hsmooth p).congr
    exact recover_chart p (T p) α (hα p)
  · intro p
    exact source_values μ e y p (T p) α (hα p) (hpair p p).1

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
    (∀ p : P, ∀ᵐ q ∂μ.restrict (c p).source, ∀ i, α q (e q i) = y q i) := the_actual_local_chart_covectors_give_one_physical_one_form.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalChartCovectorsGiveOnePhysicalOneForm
