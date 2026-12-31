import KnotHolonomy.ProofExecution20261113.OriginalAllThreeSignedScalarEndRowsHaveTheirAnchoredTraceAndTail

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
open OriginalAllThreeSignedScalarEndRowsHaveTheirAnchoredTraceAndTail

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothEndRowsHaveOneAnchoredSignedHilbertPrimitive

universe u

/-- The value at one is obtained by closing the zero interval. No coefficient
of the original form or of a chosen representative is evaluated there. -/
private theorem close_the_zero_interval
    {H : Type*} [NormedAddCommGroup H]
    (T : ClosedNativeRadius → H) (hT : Continuous T)
    (hZero : ∀ (r : ℝ) (hr : 1 < r), r ≤ 2 → T ⟨r,hr.le⟩ = 0) :
    ∀ s : ClosedNativeRadius, s.val ≤ 2 → T s = 0 := by
  let clip := fun r : ℝ => min r 2
  have hc : Continuous clip := continuous_id.min continuous_const
  have hClosed : IsClosed {r : ℝ | T (closedRadius (clip r)) = 0} :=
    isClosed_eq (hT.comp (closedRadius_is_continuous.comp hc)) continuous_const
  have hSub : Ioi (1 : ℝ) ⊆ {r : ℝ | T (closedRadius (clip r)) = 0} := by
    intro r hr
    have h : 1 < clip r := lt_min hr (by norm_num)
    change T (closedRadius (clip r)) = 0
    rw [closedRadius_at_open h]
    exact hZero _ h (min_le_right _ _)
  have hAll := closure_minimal hSub hClosed
  rw [closure_Ioi] at hAll
  intro s hs
  have hAt : T (closedRadius (clip s.val)) = 0 := hAll s.property
  have he : closedRadius (clip s.val) = s := by
    apply Subtype.ext
    change max (1 : ℝ) (min s.val 2) = s.val
    rw [min_eq_left hs,max_eq_right s.property]
  rw [he] at hAt
  exact hAt

/-- Extend the original estimate to the left endpoint and take its limit
on the unbounded end, using both of the actual square-integrable rows. -/
private theorem the_anchored_tail_decays
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hZero : ∀ s : ClosedNativeRadius, s.val ≤ 2 → T s = 0)
    (hTail : ∀ s : ClosedNativeRadius, 1 < s.val →
      ‖T s‖ ^ 2 ≤ 2 * energyTailNorm U s.val * energyTailNorm V s.val) :
    (∀ s : ClosedNativeRadius,
      ‖T s‖ ^ 2 ≤ 2 * energyTailNorm U s.val * energyTailNorm V s.val) ∧
      Tendsto T atTop (𝓝 0) := by
  let upper := fun r : ℝ => 2 * energyTailNorm U r * energyTailNorm V r
  have hBound (s : ClosedNativeRadius) : ‖T s‖ ^ 2 ≤ upper s.val := by
    rcases le_or_gt s.val 2 with hs | hs
    · rw [hZero s hs,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      have hU : 0 ≤ energyTailNorm U s.val := Real.sqrt_nonneg _
      have hV : 0 ≤ energyTailNorm V s.val := Real.sqrt_nonneg _
      exact mul_nonneg (mul_nonneg (by norm_num) hU) hV
    · exact hTail s (lt_trans (by norm_num) hs)
  refine ⟨hBound,?_⟩
  have hLimit : Tendsto upper atTop (𝓝 0) := by
    simpa only [upper,mul_zero] using
      ((actual_native_tail_energy_tendsto_zero U).const_mul (2 : ℝ)).mul
        (actual_native_tail_energy_tendsto_zero V)
  have hRoot : Tendsto (fun s : ClosedNativeRadius => Real.sqrt (upper s.val))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp
        (hLimit.comp closed_nativeRadius_to_real_tendsto_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRoot (fun _ => norm_nonneg _)
  intro s
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hBound s)

/-- Read an actual open slice, then use the pointwise zero hypothesis there
before applying continuity. This avoids a common exceptional set in radius. -/
private theorem open_reads_determine_the_closed_zero_strip
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (f : ℝ → Q → ℝ) (T : ClosedNativeRadius → Lp ℝ 2 μ)
    (hCont : Continuous T)
    (hRead : ∀ (r : ℝ) (hr : 1 < r),
      ∃ hL : MemLp (f r) 2 μ, T ⟨r,hr.le⟩ = hL.toLp (f r))
    (hf : ∀ r : ℝ, 1 < r → r ≤ 2 → ∀ y, f r y = 0) :
    (∀ s : ClosedNativeRadius, s.val ≤ 2 → T s = 0) ∧
    (∀ (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, T ⟨r,hr.le⟩ y = f r y) := by
  have hActual (r : ℝ) (hr : 1 < r) : ∀ᵐ y ∂μ, T ⟨r,hr.le⟩ y = f r y := by
    obtain ⟨hL,hValue⟩ := hRead r hr
    rw [hValue]
    exact hL.coeFn_toLp
  refine ⟨close_the_zero_interval T hCont ?_,hActual⟩
  intro r hr hr'
  apply Lp.ext
  filter_upwards [hActual r hr,Lp.coeFn_zero ℝ 2 μ] with y hT h0
  exact hT.trans ((hf r hr hr' y).trans h0.symm)

/-- Testing the signed primitive against a spatial vector commutes with the
interval integral, including intervals crossing the initial constant strip. -/
private theorem test_the_actual_increment
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hInc : ∀ s t, T t - T s = nativeOrientedIncrement V s t)
    (s t : ClosedNativeRadius) :
    IntervalIntegrable (fun r => V r) AxialLength s.val t.val ∧
    ‖T t - T s‖ ≤ Real.sqrt |t.val - s.val| *
      Real.sqrt (∫ r in Ioc (min s.val t.val) (max s.val t.val), ‖V r‖ ^ 2 ∂AxialLength) ∧
    ∀ v : H, inner ℝ v (T t - T s) =
      ∫ r in s.val..t.val, inner ℝ v (V r) ∂AxialLength := by
  have h := actual_closed_halfline_integral_of_the_same_L2_row_has_its_strip_bound
    V s.val t.val s.property t.property
  rw [hInc s t]
  refine ⟨h.1,h.2,?_⟩
  intro v
  simpa only [nativeOrientedIncrement,innerSL_apply_apply] using
    ((innerSL ℝ v).intervalIntegral_comp_comm h.1).symm

/-- In the interior of the strip the very same classical time jet vanishes.
The nonsingular sign is removed only after differentiating the actual read. -/
private theorem the_initial_time_jet_vanishes
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (f j : ℝ → Q → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (J : AxialSlice μ)
    (hf : ∀ r : ℝ, 1 < r → r ≤ 2 → ∀ y, f r y = 0)
    (hDer : ∀ y r, 1 < r → HasDerivAt (fun t => f t y) (σ * j r y) r)
    (hJ : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J r y = j r y) :
    (∀ r : ℝ, 1 < r → r < 2 → ∀ y, j r y = 0) ∧
    (∀ᵐ r ∂AxialLength, r < 2 → J r = 0) := by
  have hActual (r : ℝ) (hr : 1 < r) (hr' : r < 2) (y : Q) : j r y = 0 := by
    have hLocal : (fun t => f t y) =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hr hr'] with t ht
      exact hf t ht.1 ht.2.le y
    have hD : HasDerivAt (fun t => f t y) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hLocal
    exact (mul_eq_zero.mp ((hDer y r hr).unique hD)).resolve_left hσ
  refine ⟨hActual,?_⟩
  filter_upwards [hJ,ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioi 1) measurableSet_Ioi] with r hr hOpen
  intro hr'
  apply Lp.ext
  filter_upwards [hr,Lp.coeFn_zero ℝ 2 μ] with y hy h0
  exact hy.trans ((hActual r hOpen hr' y).trans h0.symm)

/-- All rows are fixed at once. The interval identities, the restricted energy
and the uniqueness assertion refer to that one choice throughout. -/
theorem the_smooth_end_has_one_anchored_signed_hilbert_primitive :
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
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (z (t,y)).val = 0) →
      ∀ (U J : Fin 3 → AxialSlice μ)
        (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y) →
        ∃ T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (σ • J i) s t) ∧
          (∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r) ∧
          (∀ i, Continuous (T i)) ∧
          (∀ i (s : ClosedNativeRadius), s.val ≤ 2 → T i s = 0) ∧
          (∀ i (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ i t, T i t = nativeOrientedIncrement (σ • J i) ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ t) ∧
          (∀ i (s : ClosedNativeRadius),
            ‖T i s‖ ^ 2 ≤ 2 * energyTailNorm (U i) s.val *
              energyTailNorm (σ • J i) s.val) ∧
          (∀ i, Tendsto (T i) atTop (𝓝 0)) ∧
          (∀ i (s t : ClosedNativeRadius), s.val ≤ 2 →
            T i t = nativeOrientedIncrement (σ • J i) s t) ∧
          (∀ᵐ r ∂AxialLength, r ≤ 2 → ∀ i, U i r = 0) ∧
          (∀ i (a : Set ℝ),
            (∫ r in a, ‖T i (closedRadius r)‖ ^ 2 ∂AxialLength) =
              ∫ r in a, ‖U i r‖ ^ 2 ∂AxialLength) ∧
          (∀ i (s t : ClosedNativeRadius), s.val ≤ 2 → t.val ≤ 2 →
            nativeOrientedIncrement (σ • J i) s t = 0) ∧
          (∀ i (s t : ClosedNativeRadius),
            IntervalIntegrable (fun r => (σ • J i) r) AxialLength s.val t.val ∧
            ‖T i t - T i s‖ ≤ Real.sqrt |t.val - s.val| *
              Real.sqrt (∫ r in Ioc (min s.val t.val) (max s.val t.val),
                ‖(σ • J i) r‖ ^ 2 ∂AxialLength) ∧
            ∀ v : Lp ℝ 2 μ, inner ℝ v (T i t - T i s) =
              ∫ r in s.val..t.val, inner ℝ v ((σ • J i) r) ∂AxialLength) ∧
          (∀ i (r : ℝ), 1 < r → r < 2 → ∀ y, j i r y = 0) ∧
          (∀ᵐ r ∂AxialLength, r < 2 → ∀ i, J i r = 0) ∧
          (∀ R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
            (∀ i, R i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
            (∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) →
            R = T) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ σ frame hFrame β hSmooth hSelf z f j hZero U J P₀ P₁ hU hJ hf hj
  obtain ⟨T,hSpec,hAE,_hJoint⟩ :=
    the_three_signed_smooth_ends_have_their_simultaneous_hilbert_traces
      S hG side c frame hFrame β hSmooth hSelf U J P₀ P₁ hU hJ hf hj
  have hInc (i : Fin 3) (s t : ClosedNativeRadius) :
      T i t - T i s = nativeOrientedIncrement (σ • J i) s t :=
    (hSpec i).2.1 s t
  have hCont (i : Fin 3) : Continuous (T i) :=
    (hSpec i).2.2.2.1
  have hZeroF (i : Fin 3) (r : ℝ) (hr : 1 < r) (hr' : r ≤ 2) (y : EndBase K side) :
      f i r y = 0 := by
    change β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ] = 0
    let x := z (r,y)
    let read := fun b : TangentSpace (𝓡 4) x.val [⋀^Fin 2]→L[ℝ] ℝ =>
      b ![frame x 0,frame x i.succ]
    exact congrArg read (hZero r hr hr' y)
  have hClosed (i : Fin 3) :=
    open_reads_determine_the_closed_zero_strip (f i) (T i) (hCont i)
      (hSpec i).2.2.2.2 (hZeroF i)
  have hStrip (i : Fin 3) (s : ClosedNativeRadius) (hs : s.val ≤ 2) :
      T i s = 0 :=
    (hClosed i).1 s hs
  have hStart (i : Fin 3) : T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0 :=
    hStrip i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ (by change (1 : ℝ) ≤ 2; norm_num)
  have hDecay (i : Fin 3) :=
    the_anchored_tail_decays (U i) (σ • J i) (T i) (hStrip i) (hSpec i).2.2.1
  have hAnchored (i : Fin 3) (s t : ClosedNativeRadius) (hs : s.val ≤ 2) :
      T i t = nativeOrientedIncrement (σ • J i) s t := by
    rw [← hInc i s t,hStrip i s hs,sub_zero]
  have hOne (i : Fin 3) (t : ClosedNativeRadius) :
      T i t = nativeOrientedIncrement (σ • J i) ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ t := by
    rw [← hInc i _ t,hStart i,sub_zero]
  have hVanishing : ∀ᵐ r ∂AxialLength, r ≤ 2 → ∀ i, U i r = 0 := by
    filter_upwards [hAE] with r hr
    intro hr' i
    rw [← hr i]
    exact hStrip i (closedRadius r) (max_le (by norm_num) hr')
  have hEnergy (i : Fin 3) (a : Set ℝ) :
      (∫ r in a, ‖T i (closedRadius r)‖ ^ 2 ∂AxialLength) =
        ∫ r in a, ‖U i r‖ ^ 2 ∂AxialLength := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hAE] with r hr
    rw [hr i]
  have hFlat (i : Fin 3) (s t : ClosedNativeRadius) (hs : s.val ≤ 2) (ht : t.val ≤ 2) :
      nativeOrientedIncrement (σ • J i) s t = 0 := by
    rw [← hAnchored i s t hs,hStrip i t ht]
  have hσ : σ ≠ 0 := by
    cases side <;> norm_num [σ,ASDGeometry.endTimeSign]
  have hDer (i : Fin 3) (y : EndBase K side) (r : ℝ) (hr : 1 < r) :
      HasDerivAt (fun t => f i t y) (σ * j i r y) r :=
    (actual_signed_smooth_end_coefficient_has_its_time_jet
      S hG side c frame hFrame β hSmooth hSelf i).2.2.2 y r hr
  have hJet (i : Fin 3) :=
    the_initial_time_jet_vanishes (f i) (j i) σ hσ (J i) (hZeroF i) (hDer i) (hj i)
  have hAllJet : ∀ᵐ r ∂AxialLength, ∀ i, r < 2 → J i r = 0 :=
    ae_all_iff.mpr fun i => (hJet i).2
  have hNoJet : ∀ᵐ r ∂AxialLength, r < 2 → ∀ i, J i r = 0 := by
    filter_upwards [hAllJet] with r hr
    exact fun h i => hr i h
  have hUnique (R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ)
      (hR : ∀ i, R i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
      (hRinc : ∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) :
      R = T := by
    funext i t
    calc
      R i t = R i t - R i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ := by rw [hR i,sub_zero]
      _ = nativeOrientedIncrement (σ • J i) ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ t :=
        hRinc i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ t
      _ = T i t := (hOne i t).symm
  exact ⟨T,hStart,hInc,hAE,hCont,hStrip,fun i => (hClosed i).2,
    hOne,fun i => (hDecay i).1,fun i => (hDecay i).2,hAnchored,
    hVanishing,hEnergy,hFlat,fun i => test_the_actual_increment (σ • J i) (T i) (hInc i),
    fun i => (hJet i).1,hNoJet,hUnique⟩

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
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (z (t,y)).val = 0) →
      ∀ (U J : Fin 3 → AxialSlice μ)
        (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y)) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y) →
        (∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y) →
        ∃ T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (σ • J i) s t) ∧
          (∀ᵐ r ∂AxialLength, ∀ i, T i (closedRadius r) = U i r) ∧
          (∀ i, Continuous (T i)) ∧
          (∀ i (s : ClosedNativeRadius), s.val ≤ 2 → T i s = 0) ∧
          (∀ i (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ i t, T i t = nativeOrientedIncrement (σ • J i) ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ t) ∧
          (∀ i (s : ClosedNativeRadius),
            ‖T i s‖ ^ 2 ≤ 2 * energyTailNorm (U i) s.val *
              energyTailNorm (σ • J i) s.val) ∧
          (∀ i, Tendsto (T i) atTop (𝓝 0)) ∧
          (∀ i (s t : ClosedNativeRadius), s.val ≤ 2 →
            T i t = nativeOrientedIncrement (σ • J i) s t) ∧
          (∀ᵐ r ∂AxialLength, r ≤ 2 → ∀ i, U i r = 0) ∧
          (∀ i (a : Set ℝ),
            (∫ r in a, ‖T i (closedRadius r)‖ ^ 2 ∂AxialLength) =
              ∫ r in a, ‖U i r‖ ^ 2 ∂AxialLength) ∧
          (∀ i (s t : ClosedNativeRadius), s.val ≤ 2 → t.val ≤ 2 →
            nativeOrientedIncrement (σ • J i) s t = 0) ∧
          (∀ i (s t : ClosedNativeRadius),
            IntervalIntegrable (fun r => (σ • J i) r) AxialLength s.val t.val ∧
            ‖T i t - T i s‖ ≤ Real.sqrt |t.val - s.val| *
              Real.sqrt (∫ r in Ioc (min s.val t.val) (max s.val t.val),
                ‖(σ • J i) r‖ ^ 2 ∂AxialLength) ∧
            ∀ v : Lp ℝ 2 μ, inner ℝ v (T i t - T i s) =
              ∫ r in s.val..t.val, inner ℝ v ((σ • J i) r) ∂AxialLength) ∧
          (∀ i (r : ℝ), 1 < r → r < 2 → ∀ y, j i r y = 0) ∧
          (∀ᵐ r ∂AxialLength, r < 2 → ∀ i, J i r = 0) ∧
          (∀ R : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ,
            (∀ i, R i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
            (∀ i s t, R i t - R i s = nativeOrientedIncrement (σ • J i) s t) →
            R = T) := the_smooth_end_has_one_anchored_signed_hilbert_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothEndRowsHaveOneAnchoredSignedHilbertPrimitive
