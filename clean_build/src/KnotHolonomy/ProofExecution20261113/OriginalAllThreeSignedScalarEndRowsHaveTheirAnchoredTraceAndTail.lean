import KnotHolonomy.ProofExecution20261113.OriginalOneScalarPrimitiveHasItsExactEnergyAndSharpTail
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
open OriginalOneScalarPrimitiveHasItsExactEnergyAndSharpTail

namespace KnotHolonomy.ProofExecution20261113.OriginalAllThreeSignedScalarEndRowsHaveTheirAnchoredTraceAndTail

universe u

private theorem cylinder_memLp_of_the_same_rows
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q} [SFinite μ]
    {f : ℝ × Q → ℝ} (hf : Measurable f)
    (U : AxialSlice μ) (P : Lp ℝ 2 (AxialLength.prod μ))
    (hProfile : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = P (r,y))
    (hRead : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = f (r,y)) :
    MemLp f 2 (AxialLength.prod μ) := by
  have he : (fun z : ℝ × Q => P z) =ᵐ[AxialLength.prod μ] f := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable P).measurable hf)).2
    filter_upwards [hProfile,hRead] with r hp hf'
    filter_upwards [hp,hf'] with y h₁ h₂
    exact h₁.symm.trans h₂
  exact MemLp.ae_eq he (Lp.memLp P)

private theorem signed_temporal_row_reads_the_same_derivative
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (σ : ℝ) (J : AxialSlice μ) (g : ℝ → Q → ℝ)
    (hJ : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J r y = g r y) :
    ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, (σ • J) r y = σ * g r y := by
  filter_upwards [Lp.coeFn_smul σ J,hJ] with r hσ hRow
  change (σ • J) r = σ • J r at hσ
  filter_upwards [Lp.coeFn_smul σ (J r),hRow] with y hsy hj
  rw [hσ]
  change (σ • J r) y = σ • (J r y) at hsy
  rw [hsy,hj,smul_eq_mul]


/-- Carry the physical time sign through the jet and the measured profile
before selecting the trace of this scalar coefficient. -/
private theorem the_same_signed_smooth_end_has_its_actual_hilbert_trace
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (i : Fin 3) (U J : AxialSlice μ) (P₀ P₁ : Lp ℝ 2 (AxialLength.prod μ)),
        let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
        let f := fun r y => β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
        let j := fun r y => jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
        let V := ASDGeometry.endTimeSign side • J
        (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = P₀ (r,y)) →
        (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J r y = P₁ (r,y)) →
        (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = f r y) →
        (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J r y = j r y) →
        ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
          (∀ᵐ r ∂AxialLength, T (closedRadius r) = U r) ∧
          (∀ s t, T t - T s = nativeOrientedIncrement V s t) ∧
          (∀ s : ClosedNativeRadius, 1 < s.val →
            ‖T s‖ ^ 2 ≤ 2 * energyTailNorm U s.val * energyTailNorm V s.val) ∧
          Continuous T ∧
          (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ, T ⟨r,hr.le⟩ = hL.toLp (f r)) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ frame hFrame β hβ hSelf i U J P₀ P₁ z f j V hU hJ hFRead hJRead
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side) hν
  let σ := ASDGeometry.endTimeSign side
  let d := fun r y => σ * j r y
  have hNative :
      Measurable (fun w : ℝ × EndBase K side => f w.1 w.2) ∧
      Measurable (fun w : ℝ × EndBase K side => j w.1 w.2) ∧
      (∀ y, ContinuousOn (fun r => j r y) (Ioi (1 : ℝ))) ∧
      ∀ y r, 1 < r → HasDerivAt (fun t => f t y) (d r y) r :=
    actual_signed_smooth_end_coefficient_has_its_time_jet S hG side c frame hFrame β hβ hSelf i
  obtain ⟨hFm,hJm,hJc,hDer⟩ := hNative
  have hF := cylinder_memLp_of_the_same_rows hFm U P₀ hU hFRead
  have hD := (cylinder_memLp_of_the_same_rows hJm J P₁ hJ hJRead).const_smul σ
  have hD' : MemLp (fun w : ℝ × EndBase K side => d w.1 w.2) 2 (AxialLength.prod μ) := hD
  have hVRead : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, V r y = d r y :=
    signed_temporal_row_reads_the_same_derivative σ J j hJRead
  have hFm' (r : ℝ) (_hr : 1 < r) : AEStronglyMeasurable (f r) μ :=
    (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hDer' (r : ℝ) (hr : 1 < r) (y : EndBase K side) :
      HasDerivAt (fun t => f t y) (d r y) r := hDer y r hr
  have hCont' (y : EndBase K side) : ContinuousOn (fun r => d r y) (Ioi (1 : ℝ)) :=
    continuousOn_const.mul (hJc y)
  obtain ⟨T,hTa,hTinc,hTtail,hTc,hSlice,_hBalance,_hStrip⟩ :=
    the_one_scalar_primitive_has_its_exact_energy_and_sharp_tail
      f d hF hD' U V hFRead hVRead hFm' hDer' hCont'
  exact ⟨T,hTa,hTinc,hTtail,hTc,hSlice⟩

/-- At a prescribed open radius all three actual coefficient functions
represent the selected classes on a single set of full base measure. -/
private theorem simultaneous_open_read
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (f : Fin 3 → ℝ → Q → ℝ)
    (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ)
    (hSlice : ∀ i (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f i r) 2 μ,
      T i ⟨r,hr.le⟩ = hL.toLp (f i r))
    (r : ℝ) (hr : 1 < r) :
    ∀ᵐ y ∂μ, ∀ i, T i ⟨r,hr.le⟩ y = f i r y := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨hL,hEq⟩ := hSlice i r hr
  rw [hEq]
  exact hL.coeFn_toLp

/-- Tie the signed jet to both product representatives on the same
conull set as the three scalar traces. The second product represents
the unsigned jet, so the multiplier remains visible in its read. -/
private theorem simultaneous_product_read
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (σ : ℝ) (f j : Fin 3 → ℝ → Q → ℝ)
    (U J : Fin 3 → AxialSlice μ)
    (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
    (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ)
    (hAE : ∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r)
    (hU : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y))
    (hJ : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y))
    (hf : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y)
    (hj : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y) :
    ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
      T i (closedRadius r) y = P₀ i (r,y) ∧
      P₀ i (r,y) = f i r y ∧
      (σ • J i) r y = σ * P₁ i (r,y) ∧
      P₁ i (r,y) = j i r y := by
  have hRow (i : Fin 3) :
      ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
        T i (closedRadius r) y = P₀ i (r,y) ∧
        P₀ i (r,y) = f i r y ∧
        (σ • J i) r y = σ * P₁ i (r,y) ∧
        P₁ i (r,y) = j i r y := by
    have hSigned := signed_temporal_row_reads_the_same_derivative σ (J i) (j i) (hj i)
    filter_upwards [hAE,hU i,hJ i,hf i,hj i,hSigned] with r ht hu hv ha hb hd
    filter_upwards [hu,hv,ha,hb,hd] with y h₀ h₁ h₂ h₃ h₄
    have hJet := h₁.symm.trans h₃
    rw [ht i]
    exact ⟨h₀,h₀.symm.trans h₂,h₄.trans (congrArg (fun x => σ * x) hJet.symm),hJet⟩
  filter_upwards [ae_all_iff.mpr hRow] with r hr
  exact ae_all_iff.mpr hr

/-- A single actual slice fixes all increments, including the endpoint
at radius one. An alternative family need only agree on that slice. -/
private theorem anchored_at_any_open_read
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (σ : ℝ) (f : Fin 3 → ℝ → Q → ℝ)
    (J : Fin 3 → AxialSlice μ)
    (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ)
    (hInc : ∀ i s t, T i t - T i s = nativeOrientedIncrement (σ • J i) s t)
    (hSlice : ∀ i (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f i r) 2 μ,
      T i ⟨r,hr.le⟩ = hL.toLp (f i r))
    (r : ℝ) (hr : 1 < r) :
    (∀ i, ∃ hL : MemLp (f i r) 2 μ, ∀ t,
      T i t = hL.toLp (f i r) + nativeOrientedIncrement (σ • J i) ⟨r,hr.le⟩ t) ∧
    (∀ R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
      (∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) →
      (∀ᵐ y ∂μ, ∀ i, R i ⟨r,hr.le⟩ y = f i r y) →
      R = T) := by
  constructor
  · intro i
    obtain ⟨hL,hEq⟩ := hSlice i r hr
    refine ⟨hL,?_⟩
    intro t
    rw [← hEq,← hInc i ⟨r,hr.le⟩ t]
    abel
  · intro R hRinc hR
    have hT := simultaneous_open_read f T hSlice r hr
    funext i t
    have hAt : R i ⟨r,hr.le⟩ = T i ⟨r,hr.le⟩ := by
      apply Lp.ext
      filter_upwards [hR,hT] with y hRy hTy
      exact (hRy i).trans (hTy i).symm
    have hDiff := (hRinc i ⟨r,hr.le⟩ t).trans (hInc i ⟨r,hr.le⟩ t).symm
    rw [hAt] at hDiff
    calc
      R i t = R i t - T i ⟨r,hr.le⟩ + T i ⟨r,hr.le⟩ :=
        (sub_add_cancel _ _).symm
      _ = T i t - T i ⟨r,hr.le⟩ + T i ⟨r,hr.le⟩ := by rw [hDiff]
      _ = T i t := sub_add_cancel _ _

/-- The rows are chosen before extracting any almost-everywhere reads.
The first conjunct retains every individual slice and sharp tail. The
remaining statements use that family at common times and base points. -/
theorem the_three_signed_smooth_ends_have_their_simultaneous_hilbert_traces :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      ∀ (U J : Fin 3 → AxialSlice μ)
        (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y) →
        ∃ T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
          (∀ i,
            (∀ᵐ r ∂AxialLength, T i (closedRadius r) = U i r) ∧
            (∀ s t, T i t - T i s = nativeOrientedIncrement (σ • J i) s t) ∧
            (∀ s : ClosedNativeRadius, 1 < s.val →
              ‖T i s‖ ^ 2 ≤ 2 * energyTailNorm (U i) s.val *
                energyTailNorm (σ • J i) s.val) ∧
            Continuous (T i) ∧
            (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f i r) 2 μ,
              T i ⟨r,hr.le⟩ = hL.toLp (f i r))) ∧
          (∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r) ∧
          (∀ (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, ∀ i, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ (r : ℝ) (hr : 1 < r),
            (∑ i, ‖T i ⟨r,hr.le⟩‖ ^ 2) = ∑ i, ∫ y, ‖f i r y‖ ^ 2 ∂μ) ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
            T i (closedRadius r) y = P₀ i (r,y) ∧
            P₀ i (r,y) = f i r y ∧
            (σ • J i) r y = σ * P₁ i (r,y) ∧
            P₁ i (r,y) = j i r y) ∧
          (∀ (r : ℝ) (hr : 1 < r),
            (∀ i, ∃ hL : MemLp (f i r) 2 μ, ∀ t,
              T i t = hL.toLp (f i r) + nativeOrientedIncrement (σ • J i) ⟨r,hr.le⟩ t) ∧
            (∀ R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
              (∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) →
              (∀ᵐ y ∂μ, ∀ i, R i ⟨r,hr.le⟩ y = f i r y) →
              R = T)) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ σ frame hFrame β hSmooth hSelf z f j U J P₀ P₁ hU hJ hf hj
  have hSingle (i : Fin 3) :
      ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
        (∀ᵐ r ∂AxialLength, T (closedRadius r) = U i r) ∧
        (∀ s t, T t - T s = nativeOrientedIncrement (σ • J i) s t) ∧
        (∀ s : ClosedNativeRadius, 1 < s.val →
          ‖T s‖ ^ 2 ≤ 2 * energyTailNorm (U i) s.val * energyTailNorm (σ • J i) s.val) ∧
        Continuous T ∧
        (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f i r) 2 μ,
          T ⟨r,hr.le⟩ = hL.toLp (f i r)) :=
    the_same_signed_smooth_end_has_its_actual_hilbert_trace
      S hG side c frame hFrame β hSmooth hSelf i (U i) (J i) (P₀ i) (P₁ i)
        (hU i) (hJ i) (hf i) (hj i)
  let T := fun i => Classical.choose (hSingle i)
  have hSpec (i : Fin 3) := Classical.choose_spec (hSingle i)
  have hAE : ∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r :=
    ae_all_iff.mpr fun i => (hSpec i).1
  have hInc (i : Fin 3) (s t : ClosedNativeRadius) :
      T i t - T i s = nativeOrientedIncrement (σ • J i) s t :=
    (hSpec i).2.1 s t
  have hSlice (i : Fin 3) (r : ℝ) (hr : 1 < r) :
      ∃ hL : MemLp (f i r) 2 μ, T i ⟨r,hr.le⟩ = hL.toLp (f i r) :=
    (hSpec i).2.2.2.2 r hr
  have hEnergy (r : ℝ) (hr : 1 < r) :
      (∑ i, ‖T i ⟨r,hr.le⟩‖ ^ 2) = ∑ i, ∫ y, ‖f i r y‖ ^ 2 ∂μ := by
    apply Finset.sum_congr rfl
    intro i _hi
    obtain ⟨hL,hEq⟩ := hSlice i r hr
    rw [hEq]
    exact Pro002Resume.ProductL2Profile.toLp_norm_sq hL
  exact ⟨T,hSpec,hAE,simultaneous_open_read f T hSlice,hEnergy,
    simultaneous_product_read σ f j U J P₀ P₁ T hAE hU hJ hf hj,
    anchored_at_any_open_read σ f J T hInc hSlice⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      ∀ (U J : Fin 3 → AxialSlice μ)
        (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y) →
        ∃ T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
          (∀ i,
            (∀ᵐ r ∂AxialLength, T i (closedRadius r) = U i r) ∧
            (∀ s t, T i t - T i s = nativeOrientedIncrement (σ • J i) s t) ∧
            (∀ s : ClosedNativeRadius, 1 < s.val →
              ‖T i s‖ ^ 2 ≤ 2 * energyTailNorm (U i) s.val *
                energyTailNorm (σ • J i) s.val) ∧
            Continuous (T i) ∧
            (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f i r) 2 μ,
              T i ⟨r,hr.le⟩ = hL.toLp (f i r))) ∧
          (∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r) ∧
          (∀ (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, ∀ i, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ (r : ℝ) (hr : 1 < r),
            (∑ i, ‖T i ⟨r,hr.le⟩‖ ^ 2) = ∑ i, ∫ y, ‖f i r y‖ ^ 2 ∂μ) ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
            T i (closedRadius r) y = P₀ i (r,y) ∧
            P₀ i (r,y) = f i r y ∧
            (σ • J i) r y = σ * P₁ i (r,y) ∧
            P₁ i (r,y) = j i r y) ∧
          (∀ (r : ℝ) (hr : 1 < r),
            (∀ i, ∃ hL : MemLp (f i r) 2 μ, ∀ t,
              T i t = hL.toLp (f i r) + nativeOrientedIncrement (σ • J i) ⟨r,hr.le⟩ t) ∧
            (∀ R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
              (∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) →
              (∀ᵐ y ∂μ, ∀ i, R i ⟨r,hr.le⟩ y = f i r y) →
              R = T)) := the_three_signed_smooth_ends_have_their_simultaneous_hilbert_traces.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllThreeSignedScalarEndRowsHaveTheirAnchoredTraceAndTail
