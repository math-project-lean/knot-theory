import KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

open private readValue readCurl
  from KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
open private modePair
  from KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode
open private oneTensor spatialCurl extract_signed_spatial_rows componentPairIntegral strongPairGreen
  from KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualBoundedCurlTests

universe u

/-- Reassemble the physical Euclidean row from its three actual scalar
components, using the continuous coordinate injections into PiLp. -/
private theorem memLp_fin_three_read
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (f : Q → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ i : Fin 3, MemLp (fun q => f q i) 2 μ) :
    MemLp f 2 μ := by
  let ins (i : Fin 3) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  have hsum : MemLp (fun q => ∑ i : Fin 3, ins i (f q i)) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => (ins i).comp_memLp' (hf i))
  apply hsum.ae_eq
  apply Eventually.of_forall
  intro q
  apply PiLp.ext
  intro i
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ i
  change pr (∑ j : Fin 3, ins j (f q j)) = pr (f q)
  rw [map_sum]
  change (∑ j : Fin 3, (ins j (f q j)) i) = f q i
  have hCoord (j : Fin 3) : (ins j (f q j)) i = if i = j then f q j else 0 := by
    simp [ins, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite]
  simp only [hCoord]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- On either original end the signed scalar L² classes also give the
unsigned physical spatial row; the same side sign squares to one. -/
private theorem memLp_of_signed_end_read
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (side : Bool) (f : Q → EuclideanSpace ℝ (Fin 3))
    (R : Fin 3 → Lp ℝ 2 μ)
    (hR : ∀ i : Fin 3, ∀ᵐ q ∂μ, R i q = (ASDGeometry.endTimeSign side • f q) i) :
    MemLp f 2 μ := by
  let σ := ASDGeometry.endTimeSign side
  have hσσ : σ * σ = 1 := by
    cases side <;> norm_num [σ, ASDGeometry.endTimeSign]
  apply memLp_fin_three_read
  intro i
  apply ((Lp.memLp (R i)).const_mul σ).ae_eq
  filter_upwards [hR i] with q hq
  change σ * R i q = f q i
  change R i q = (σ • f q) i at hq
  rw [hq, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hσσ, one_mul]

/-- The actual smooth samples have finite spatial value and curl rows on
almost every axial slice. The same signed end pairing holds for every smooth
bounded physical test with both rows in L², including tests reaching the axis. -/
theorem the_same_signed_end_samples_and_limits_have_their_actual_bounded_curl_green :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let Kb := ASDGeometry.endKnot (K := K) side
    let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG.metric.1)
    let μ := endBaseVolume K ν side
    let Slice := AxialSlice μ
    let curlRows := fun (r : Fin 3 → Fin 3 → Slice) =>
      (![r 1 2 - r 2 1, r 2 0 - r 0 2, r 0 1 - r 1 0] : Fin 3 → Slice)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (β : ℕ → (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ n, SmoothTensor ℝ (fun q => (β n q).toContinuousMultilinearMap)) →
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        ∀ (U : ℕ → Fin 3 → Slice) (J : ℕ → Fin 3 → Fin 3 → Slice)
          (u v : Fin 3 → Slice),
          let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
          (∀ n i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            U n i t q = β n (z (t,q)).val ![frame (z (t,q)) 0,frame (z (t,q)) i.succ]) →
          (∀ n j i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            J n j i t q = jetAt ℝ g D (fun w => (β n w).toContinuousMultilinearMap)
              1 (z (t,q)).val ![frame (z (t,q)) j.succ,frame (z (t,q)) 0,frame (z (t,q)) i.succ]) →
          (∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i))) →
          (∀ i, Tendsto (fun n => curlRows (J n) i) atTop (𝓝 (v i))) →
          ∀ (b : (q : EndBase K side) → TangentSpace (𝓡 3) q →L[ℝ] ℝ), SmoothTensor ℝ (fun q =>
            ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (b q)) →
            MemLp (readValue Kb ν b) 2 μ →
            MemLp (readCurl Kb ν hn b) 2 μ →
            ∀ B : ℝ, 0 ≤ B → (∀ q, ‖readValue Kb ν b q‖ ≤ B) →
            ∃ b₀ b₁ : Fin 3 → Lp ℝ 2 μ,
              (∀ i, ∀ᵐ q ∂μ, b₀ i q = readValue Kb ν b q i) ∧
              (∀ i, ∀ᵐ q ∂μ, b₁ i q = readCurl Kb ν hn b q i) ∧
              (∀ n, ∀ᵐ t ∂Axial,
                modePair (curlRows (J n)) b₀ t = modePair (U n) b₁ t) ∧
              (∀ᵐ t ∂Axial, modePair v b₀ t = modePair u b₁ t) ∧
              ((∀ q, readCurl Kb ν hn b q = 0) →
                ∀ᵐ t ∂Axial, modePair v b₀ t = 0) := by
  classical
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D Kb hn μ Slice curlRows frame hFrame β hβ hSelf U J u v z hU hJ hUlim hVlim b hb hb0 hb1 B hB hBound
  have hν : 0 < ν := hG.metric.1
  let pr (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ i
  let B₀ (i : Fin 3) := (pr i).compLpL 2 μ (hb0.toLp _)
  let B₁ (i : Fin 3) := (pr i).compLpL 2 μ (hb1.toLp _)
  have hB₀ (i : Fin 3) : ∀ᵐ q ∂μ, B₀ i q = readValue Kb ν b q i := by
    filter_upwards [(pr i).coeFn_compLpL (hb0.toLp _),hb0.coeFn_toLp] with q he hq
    exact he.trans (congrArg (pr i) hq)
  have hB₁ (i : Fin 3) : ∀ᵐ q ∂μ, B₁ i q = readCurl Kb ν hn b q i := by
    filter_upwards [(pr i).coeFn_compLpL (hb1.toLp _),hb1.coeFn_toLp] with q he hq
    exact he.trans (congrArg (pr i) hq)
  have hGT (n : ℕ) : ∀ᵐ t ∂Axial,
      modePair (spatialCurl (J n)) B₀ t = modePair (U n) B₁ t := by
    obtain ⟨a,ha,haRows⟩ := extract_signed_spatial_rows S hG hn side c
      frame hFrame (β n) (hβ n) (hSelf n)
    let σ := ASDGeometry.endTimeSign side
    have hJAll (j : Fin 3) : ∀ᵐ t ∂Axial, ∀ i : Fin 3, ∀ᵐ q ∂μ,
        J n j i t q = jetAt ℝ g D (fun w => (β n w).toContinuousMultilinearMap)
          1 (z (t,q)).val ![frame (z (t,q)) j.succ,frame (z (t,q)) 0,frame (z (t,q)) i.succ] :=
      ae_all_iff.mpr (hJ n j)
    have hSubOne (j i l k : Fin 3) : ∀ᵐ t ∂Axial,
        (J n j i - J n l k) t = J n j i t - J n l k t :=
      Lp.coeFn_sub _ _
    have hSubAll : ∀ᵐ t ∂Axial, ∀ j i l k : Fin 3,
        (J n j i - J n l k) t = J n j i t - J n l k t :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
        ae_all_iff.mpr fun l => ae_all_iff.mpr (hSubOne j i l)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1 : ℝ))),
      ae_all_iff.mpr (hU n),ae_all_iff.mpr hJAll,hSubAll] with t ht hU₀ hJ₀ hSubT
    let τ : Completion.PositiveTime := ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩
    have hU₁ (i : Fin 3) : ∀ᵐ q ∂μ, U n i t q =
        (σ • readValue Kb ν (a τ) q) i :=
      (hU₀ i).mono fun q hq => hq.trans ((haRows t ht q).1 i)
    have hJ₁ (j i : Fin 3) : ∀ᵐ q ∂μ, J n j i t q =
        σ * jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hn)
          (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
          (oneTensor (a τ)) 1 q ![patchedConeFrame Kb (ν : ℝ) 1 q j,
            patchedConeFrame Kb (ν : ℝ) 1 q i] :=
      (hJ₀ j i).mono fun q hq => hq.trans ((haRows t ht q).2 j i)
    let N (q : EndBase K side) (j i : Fin 3) :=
      jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hn)
        (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
        (oneTensor (a τ)) 1 q ![patchedConeFrame Kb (ν : ℝ) 1 q j,
          patchedConeFrame Kb (ν : ℝ) 1 q i]
    have hSub (j i l k : Fin 3) : ∀ᵐ q ∂μ, (J n j i - J n l k) t q =
        σ * (N q j i - N q l k) := by
      rw [hSubT j i l k]
      filter_upwards [Lp.coeFn_sub (J n j i t) (J n l k t),hJ₁ j i,hJ₁ l k] with q hq ha hb
      change J n j i t q = σ * N q j i at ha
      change J n l k t q = σ * N q l k at hb
      change (J n j i t - J n l k t) q = J n j i t q - J n l k t q at hq
      rw [hq,ha,hb,mul_sub]
    have hCurl (i : Fin 3) : ∀ᵐ q ∂μ, spatialCurl (J n) i t q =
        (σ • readCurl Kb ν hn (a τ) q) i := by
      fin_cases i
      · exact hSub 1 2 2 1
      · exact hSub 2 0 0 2
      · exact hSub 0 1 1 0
    have ha0 : MemLp (readValue Kb ν (a τ)) 2 μ :=
      memLp_of_signed_end_read side _ (fun i => U n i t) hU₁
    have ha1 : MemLp (readCurl Kb ν hn (a τ)) 2 μ :=
      memLp_of_signed_end_read side _ (fun i => spatialCurl (J n) i t) hCurl
    -- Only the fixed test is bounded. Its slot must precede the actual slice.
    have hGreen₀ :=
      OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing.the_original_end_bounded_scalar_curl_has_its_actual_axis_green_pairing
        Kb ν hν hn b (a τ) hb (ha τ) hb0 ha0 hb1 ha1 B hB hBound
    have hGreen :
        (∫ q, inner ℝ (readValue Kb ν b q) (readCurl Kb ν hn (a τ) q) ∂μ) =
          (∫ q, inner ℝ (readValue Kb ν (a τ) q) (readCurl Kb ν hn b q) ∂μ) := hGreen₀.2.2
    change (∑ i, inner ℝ (spatialCurl (J n) i t) (B₀ i)) =
      ∑ i, inner ℝ (U n i t) (B₁ i)
    rw [componentPairIntegral _ _ _ _ hCurl hB₀,componentPairIntegral _ _ _ _ hU₁ hB₁]
    simp only [real_inner_smul_left,integral_const_mul]

    have hComm :
        (∫ q, inner ℝ (readCurl Kb ν hn (a τ) q) (readValue Kb ν b q) ∂μ) =
          (∫ q, inner ℝ (readValue Kb ν b q) (readCurl Kb ν hn (a τ) q) ∂μ) :=
      integral_congr_ae (Eventually.of_forall fun q => real_inner_comm _ _)
    rw [hComm,hGreen]
  have hGlim := strongPairGreen hUlim hVlim B₀ B₁ hGT
  refine ⟨B₀,B₁,hB₀,hB₁,hGT,hGlim,?_⟩
  intro hz
  have hz₁ (i : Fin 3) : B₁ i = 0 := by
    apply Lp.ext

    have hZ : (⇑(B₁ i)) =ᵐ[μ] (0 : EndBase K side → ℝ) :=
      (hB₁ i).mono fun q hq => hq.trans (congrArg (pr i) (hz q))
    have hZeroRead : (⇑(0 : Lp ℝ 2 μ)) =ᵐ[μ] (0 : EndBase K side → ℝ) := Lp.coeFn_zero _ _ _
    exact hZ.trans hZeroRead.symm
  exact hGlim.mono fun t ht => by simpa only [modePair,hz₁,inner_zero_right,Finset.sum_const_zero] using ht

end KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualBoundedCurlTests
