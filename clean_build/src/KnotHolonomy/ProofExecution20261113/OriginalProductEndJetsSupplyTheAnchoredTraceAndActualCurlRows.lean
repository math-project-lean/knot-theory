import KnotHolonomy.ProofExecution20261113.OriginalSmoothEndRowsHaveOneAnchoredSignedHilbertPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
import Mathlib.Tactic.FinCases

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
open OriginalSmoothEndRowsHaveOneAnchoredSignedHilbertPrimitive
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (HalfRows GraphBaseMeasure curlRows divRow)

namespace KnotHolonomy.ProofExecution20261113.OriginalProductEndJetsSupplyTheAnchoredTraceAndActualCurlRows

universe u

/-- One physical row, with the product and iterated reads kept separate.
The latter follows by disintegration of the given equality, without extra
measurability hypotheses on the coefficient of the frame. -/
private theorem read_the_product_row
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q} [SFinite μ] [IsSeparable μ]
    (P : Lp ℝ 2 (AxialLength.prod μ)) (f : ℝ → Q → ℝ)
    (hP : ∀ᵐ w ∂(AxialLength.prod μ), P w = f w.1 w.2) :
    let U := originalNativeTimeProfile (μ := μ) (E := ℝ) P
    ‖U‖ = ‖P‖ ∧
    (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = P (r,y)) ∧
    (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = f r y) ∧
    (∀ a : Set ℝ, MeasurableSet a →
      (∫ r in a, ‖U r‖ ^ 2 ∂AxialLength) =
        ∫ w : ℝ × Q, ‖P w‖ ^ 2 ∂((AxialLength.restrict a).prod μ)) := by
  intro U
  have hRead : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U r y = P (r,y) :=
    originalNativeTimeProfile_reads_all_same_original_coefficients P
  have hTrue : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, P (r,y) = f r y :=
    Measure.ae_ae_of_ae_prod hP
  refine ⟨(originalNativeTimeProfile (μ := μ) (E := ℝ)).norm_map P,hRead,?_,
    originalNativeTimeProfile_preserves_same_measured_restricted_energy P⟩
  filter_upwards [hRead,hTrue] with r hr ht
  filter_upwards [hr,ht] with y hy hz
  exact hy.trans hz

/-- The signed velocity, alternating derivatives and negative trace are
formed on the product first. All nine entries use the same exceptional set. -/
private theorem product_jet_operations
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (σ : ℝ) (P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
    (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
    (j : Fin 3 → ℝ → Q → ℝ) (d : Fin 3 → Fin 3 → ℝ → Q → ℝ)
    (hj : ∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₁ i w = j i w.1 w.2)
    (hd : ∀ k i, ∀ᵐ w ∂(AxialLength.prod μ), PY k i w = d k i w.1 w.2) :
    let C : Fin 3 → Lp ℝ 2 (AxialLength.prod μ) :=
      ![PY 1 2 - PY 2 1,PY 2 0 - PY 0 2,PY 0 1 - PY 1 0]
    let D := -(∑ i : Fin 3, PY i i)
    let c := fun r y => ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
    (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), (σ • P₁ i) w = σ * j i w.1 w.2) ∧
    (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), C i w = c w.1 w.2 i) ∧
    (∀ᵐ w ∂(AxialLength.prod μ), D w = -(∑ i : Fin 3, d i i w.1 w.2)) := by
  intro C D c
  let p : Fin 3 → Fin 3 × Fin 3 := ![(1,2),(2,0),(0,1)]
  let m : Fin 3 → Fin 3 × Fin 3 := ![(2,1),(0,2),(1,0)]
  have hD : ∀ᵐ w ∂(AxialLength.prod μ), ∀ k i, PY k i w = d k i w.1 w.2 :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hd k)
  refine ⟨?_,?_,?_⟩
  · intro i
    filter_upwards [Lp.coeFn_smul σ (P₁ i),hj i] with w hw ht
    change (σ • P₁ i) w = σ • P₁ i w at hw
    rw [hw,ht,smul_eq_mul]
  · intro i
    have hC : C i = PY (p i).1 (p i).2 - PY (m i).1 (m i).2 := by
      fin_cases i <;> rfl
    have hc (r : ℝ) (y : Q) :
        c r y i = d (p i).1 (p i).2 r y - d (m i).1 (m i).2 r y := by
      fin_cases i <;> rfl
    filter_upwards [hD,Lp.coeFn_sub (PY (p i).1 (p i).2) (PY (m i).1 (m i).2)]
      with w hw hs
    rw [hC,hs,Pi.sub_apply,hw,hw,hc]
  · filter_upwards [hD,Lp.coeFn_neg (∑ i : Fin 3, PY i i),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => PY i i)] with w hw hn hs
    change (-(∑ i : Fin 3, PY i i)) w = _
    rw [hn,Pi.neg_apply,hs,Finset.sum_apply]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hw i i)

/-- The mixed term used in the curl pairing is invariant under the actual
radius-first isometry. In particular both arguments come from one product. -/
private theorem profile_preserves_the_signed_curl_pairing
    (Kb : Representative) (ν : ℕ)
    (L : Lp ℝ 2 (AxialLength.prod (GraphBaseMeasure Kb ν)) →ₗᵢ[ℝ] HalfRows Kb ν)
    (σ : ℝ) (P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod (GraphBaseMeasure Kb ν)))
    (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod (GraphBaseMeasure Kb ν))) :
    let J := fun i => L (P₁ i)
    let Y := fun k i => L (PY k i)
    let C : Fin 3 → Lp ℝ 2 (AxialLength.prod (GraphBaseMeasure Kb ν)) :=
      ![PY 1 2 - PY 2 1,PY 2 0 - PY 0 2,PY 0 1 - PY 1 0]
    let D := -(∑ i : Fin 3, PY i i)
    (∀ i, σ • J i = L (σ • P₁ i)) ∧
    (∀ i, curlRows Kb ν Y i = L (C i)) ∧
    divRow Kb ν Y = L D ∧
    (∑ i : Fin 3, inner ℝ (σ • J i) (curlRows Kb ν Y i)) =
      ∑ i : Fin 3, inner ℝ (σ • P₁ i) (C i) := by
  intro J Y C D
  have hJ (i : Fin 3) : σ • J i = L (σ • P₁ i) :=
    (map_smul L σ (P₁ i)).symm
  have hC (i : Fin 3) : curlRows Kb ν Y i = L (C i) := by
    fin_cases i
    · exact (map_sub L (PY 1 2) (PY 2 1)).symm
    · exact (map_sub L (PY 2 0) (PY 0 2)).symm
    · exact (map_sub L (PY 0 1) (PY 1 0)).symm
  have hD : divRow Kb ν Y = L D := by
    change -(∑ i : Fin 3, L (PY i i)) = L (-(∑ i : Fin 3, PY i i))
    rw [map_neg,map_sum]
  refine ⟨hJ,hC,hD,?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [hJ i,hC i]
  exact L.inner_map_map _ _

/-- The geometric integrand is recovered without assuming any additional
pointwise choice for a completed product or time profile. -/
private theorem product_pairing_reads_the_actual_integrand
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (V C : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
    (v c : Fin 3 → ℝ → Q → ℝ)
    (hV : ∀ i, ∀ᵐ w ∂(AxialLength.prod μ), V i w = v i w.1 w.2)
    (hC : ∀ i, ∀ᵐ w ∂(AxialLength.prod μ), C i w = c i w.1 w.2) :
    (∑ i : Fin 3, inner ℝ (V i) (C i)) =
      ∑ i : Fin 3, ∫ w : ℝ × Q, inner ℝ (v i w.1 w.2) (c i w.1 w.2)
        ∂(AxialLength.prod μ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV i,hC i] with w hv hc
  rw [hv,hc]

private theorem gather_rows
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {A B : Fin 3 → ℝ → Q → Prop}
    (hA : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, A i r y)
    (hB : ∀ i, ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, B i r y) :
    ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i, A i r y ∧ B i r y := by
  filter_upwards [ae_all_iff.mpr hA,ae_all_iff.mpr hB] with r ha hb
  exact ae_all_iff.mpr fun i => (ha i).and (hb i)

/-- The same product coefficient data determine the time primitive, the
spatial derivatives, their signed contraction and the physical pairing. -/
theorem the_product_end_jets_supply_the_anchored_trace_and_actual_curl_rows :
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
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂(AxialLength.prod μ), PY k i w = d k i w.1 w.2) →
        let C : Fin 3 → Lp ℝ 2 (AxialLength.prod μ) :=
          ![PY 1 2 - PY 2 1,PY 2 0 - PY 0 2,PY 0 1 - PY 1 0]
        let D := -(∑ i : Fin 3, PY i i)
        ∃ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 → Fin 3 → AxialSlice μ)
          (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ),
          ((∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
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
            R = T)) ∧
          (∀ i, ‖U i‖ = ‖P₀ i‖) ∧
          (∀ i, ‖J i‖ = ‖P₁ i‖) ∧
          (∀ k i, ‖Y k i‖ = ‖PY k i‖) ∧
          (∀ a : Set ℝ, MeasurableSet a →
            (∀ i, (∫ r in a, ‖T i (closedRadius r)‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖P₀ i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ)) ∧
            (∀ i, (∫ r in a, ‖J i r‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖P₁ i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ)) ∧
            (∀ k i, (∫ r in a, ‖Y k i r‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖PY k i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ))) ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
            (∀ i, U i r y = P₀ i (r,y) ∧ U i r y = f i r y) ∧
            (∀ i, J i r y = P₁ i (r,y) ∧ J i r y = j i r y) ∧
            (∀ k i, Y k i r y = PY k i (r,y) ∧ Y k i r y = d k i r y)) ∧
          (∀ i, ‖σ • J i‖ = ‖σ • P₁ i‖) ∧
          (∀ i, ‖curlRows Kb ν Y i‖ = ‖C i‖) ∧
          ‖divRow Kb ν Y‖ = ‖D‖ ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
            (∀ i, (σ • J i) r y = (σ • P₁ i) (r,y) ∧
              (σ • J i) r y = σ * j i r y) ∧
            (∀ i, curlRows Kb ν Y i r y = C i (r,y) ∧
              curlRows Kb ν Y i r y = curl r y i) ∧
            divRow Kb ν Y r y = D (r,y) ∧
            divRow Kb ν Y r y = -(∑ i : Fin 3, d i i r y)) ∧
          (∑ i : Fin 3, inner ℝ (σ • J i) (curlRows Kb ν Y i)) =
            (∑ i : Fin 3, inner ℝ (σ • P₁ i) (C i)) ∧
          (∑ i : Fin 3, inner ℝ (σ • J i) (curlRows Kb ν Y i)) =
            ∑ i : Fin 3, ∫ w : ℝ × EndBase K side,
              inner ℝ (σ * j i w.1 w.2) (curl w.1 w.2 i) ∂(AxialLength.prod μ) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ σ frame hFrame β hSmooth hSelf z f j hZero Kb d curl P₀ P₁ PY hf hj hd C D
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  let _ : IsSeparable μ := inferInstance
  let L : Lp ℝ 2 (AxialLength.prod μ) →ₗᵢ[ℝ] AxialSlice μ :=
    originalNativeTimeProfile (μ := μ) (E := ℝ)
  let U := fun i => L (P₀ i)
  let J := fun i => L (P₁ i)
  let Y := fun k i => L (PY k i)
  have hU (i : Fin 3) := read_the_product_row (P₀ i) (f i) (hf i)
  have hJ (i : Fin 3) := read_the_product_row (P₁ i) (j i) (hj i)
  have hY (k i : Fin 3) := read_the_product_row (PY k i) (d k i) (hd k i)
  have hU₀ (i : Fin 3) : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = P₀ i (r,y) :=
    (hU i).2.1
  have hU₁ (i : Fin 3) : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, U i r y = f i r y :=
    (hU i).2.2.1
  have hJ₀ (i : Fin 3) : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = P₁ i (r,y) :=
    (hJ i).2.1
  have hJ₁ (i : Fin 3) : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, J i r y = j i r y :=
    (hJ i).2.2.1
  obtain ⟨T,hT⟩ := the_smooth_end_has_one_anchored_signed_hilbert_primitive
    S hG side c frame hFrame β hSmooth hSelf hZero U J P₀ P₁ hU₀ hJ₀ hU₁ hJ₁
  have hYBoth (k : Fin 3) :
      ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
        Y k i r y = PY k i (r,y) ∧ Y k i r y = d k i r y :=
    gather_rows (μ := μ) (fun i => (hY k i).2.1) (fun i => (hY k i).2.2.1)
  have hAllY : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ k i,
      Y k i r y = PY k i (r,y) ∧ Y k i r y = d k i r y := by
    filter_upwards [ae_all_iff.mpr hYBoth] with r hr
    exact ae_all_iff.mpr hr
  have hAll : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
      (∀ i, U i r y = P₀ i (r,y) ∧ U i r y = f i r y) ∧
      (∀ i, J i r y = P₁ i (r,y) ∧ J i r y = j i r y) ∧
      (∀ k i, Y k i r y = PY k i (r,y) ∧ Y k i r y = d k i r y) := by
    filter_upwards [gather_rows hU₀ hU₁,gather_rows hJ₀ hJ₁,hAllY] with r hu hv hy
    exact hu.and (hv.and hy)
  obtain ⟨hPV,hPC,hPD⟩ := product_jet_operations σ P₁ PY j d hj hd
  obtain ⟨hVMap,hCMap,hDMap,hPair⟩ :=
    profile_preserves_the_signed_curl_pairing Kb ν L σ P₁ PY
  have hV (i : Fin 3) :=
    read_the_product_row (σ • P₁ i) (fun r y => σ * j i r y) (hPV i)
  have hC (i : Fin 3) :=
    read_the_product_row (C i) (fun r y => curl r y i) (hPC i)
  have hD := read_the_product_row D (fun r y => -(∑ i : Fin 3, d i i r y)) hPD
  have hAllV : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
      (σ • J i) r y = (σ • P₁ i) (r,y) ∧ (σ • J i) r y = σ * j i r y := by
    apply gather_rows
    · intro i
      have he : σ • J i = L (σ • P₁ i) := hVMap i
      rw [he]
      exact (hV i).2.1
    · intro i
      have he : σ • J i = L (σ • P₁ i) := hVMap i
      rw [he]
      exact (hV i).2.2.1
  have hAllC : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, ∀ i,
      curlRows Kb ν Y i r y = C i (r,y) ∧ curlRows Kb ν Y i r y = curl r y i := by
    apply gather_rows
    · intro i
      have he : curlRows Kb ν Y i = L (C i) := hCMap i
      rw [he]
      exact (hC i).2.1
    · intro i
      have he : curlRows Kb ν Y i = L (C i) := hCMap i
      rw [he]
      exact (hC i).2.2.1
  have hAllD : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
      divRow Kb ν Y r y = D (r,y) ∧ divRow Kb ν Y r y = -(∑ i : Fin 3, d i i r y) := by
    have he : divRow Kb ν Y = L D := hDMap
    rw [he]
    filter_upwards [hD.2.1,hD.2.2.1] with r hp ht
    exact hp.and ht
  refine ⟨U,J,Y,T,hT,fun i => (hU i).1,fun i => (hJ i).1,
    fun k i => (hY k i).1,?_,hAll,?_,?_,?_,?_,hPair,?_⟩
  · intro a ha
    refine ⟨?_,fun i => (hJ i).2.2.2 a ha,fun k i => (hY k i).2.2.2 a ha⟩
    intro i
    refine Eq.trans ?_ ((hU i).2.2.2 a ha)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hT.2.2.1] with r hr
    exact congrArg (fun x : Lp ℝ 2 μ => ‖x‖ ^ 2) (hr i)
  · intro i
    exact (congrArg norm (hVMap i)).trans (hV i).1
  · intro i
    exact (congrArg norm (hCMap i)).trans (hC i).1
  · exact (congrArg norm hDMap).trans hD.1
  · filter_upwards [hAllV,hAllC,hAllD] with r hv hc hd'
    exact hv.and (hc.and hd')
  · exact hPair.trans (product_pairing_reads_the_actual_integrand
      (fun i => σ • P₁ i) C (fun i r y => σ * j i r y)
      (fun i r y => curl r y i) hPV hPC)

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
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂(AxialLength.prod μ), PY k i w = d k i w.1 w.2) →
        let C : Fin 3 → Lp ℝ 2 (AxialLength.prod μ) :=
          ![PY 1 2 - PY 2 1,PY 2 0 - PY 0 2,PY 0 1 - PY 1 0]
        let D := -(∑ i : Fin 3, PY i i)
        ∃ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 → Fin 3 → AxialSlice μ)
          (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ),
          ((∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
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
            R = T)) ∧
          (∀ i, ‖U i‖ = ‖P₀ i‖) ∧
          (∀ i, ‖J i‖ = ‖P₁ i‖) ∧
          (∀ k i, ‖Y k i‖ = ‖PY k i‖) ∧
          (∀ a : Set ℝ, MeasurableSet a →
            (∀ i, (∫ r in a, ‖T i (closedRadius r)‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖P₀ i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ)) ∧
            (∀ i, (∫ r in a, ‖J i r‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖P₁ i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ)) ∧
            (∀ k i, (∫ r in a, ‖Y k i r‖ ^ 2 ∂AxialLength) =
              ∫ w, ‖PY k i w‖ ^ 2 ∂((AxialLength.restrict a).prod μ))) ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
            (∀ i, U i r y = P₀ i (r,y) ∧ U i r y = f i r y) ∧
            (∀ i, J i r y = P₁ i (r,y) ∧ J i r y = j i r y) ∧
            (∀ k i, Y k i r y = PY k i (r,y) ∧ Y k i r y = d k i r y)) ∧
          (∀ i, ‖σ • J i‖ = ‖σ • P₁ i‖) ∧
          (∀ i, ‖curlRows Kb ν Y i‖ = ‖C i‖) ∧
          ‖divRow Kb ν Y‖ = ‖D‖ ∧
          (∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ,
            (∀ i, (σ • J i) r y = (σ • P₁ i) (r,y) ∧
              (σ • J i) r y = σ * j i r y) ∧
            (∀ i, curlRows Kb ν Y i r y = C i (r,y) ∧
              curlRows Kb ν Y i r y = curl r y i) ∧
            divRow Kb ν Y r y = D (r,y) ∧
            divRow Kb ν Y r y = -(∑ i : Fin 3, d i i r y)) ∧
          (∑ i : Fin 3, inner ℝ (σ • J i) (curlRows Kb ν Y i)) =
            (∑ i : Fin 3, inner ℝ (σ • P₁ i) (C i)) ∧
          (∑ i : Fin 3, inner ℝ (σ • J i) (curlRows Kb ν Y i)) =
            ∑ i : Fin 3, ∫ w : ℝ × EndBase K side,
              inner ℝ (σ * j i w.1 w.2) (curl w.1 w.2 i) ∂(AxialLength.prod μ) := the_product_end_jets_supply_the_anchored_trace_and_actual_curl_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalProductEndJetsSupplyTheAnchoredTraceAndActualCurlRows
