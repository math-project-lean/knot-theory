import KnotHolonomy.ProofExecution20261113.OriginalUnclockedTorusHasUniformPhysicalSlotSpeeds
import KnotHolonomy.ProofExecution20261113.OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSignedPrefixMassHasItsActualWholeTimeCurvatureEnergy

noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalUnclockedTorusHasUniformPhysicalSlotSpeeds
open OriginalSignedPrefixMassHasItsActualWholeTimeCurvatureEnergy
open PhysicalTangentMetric
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 19000000
set_option maxRecDepth 14000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedTubeHasUniformPhysicalCurvatureEnergy

universe u

universe w
local notation "Y0" => ℝ × ℂ
local notation "X0" => ℝ × (ℝ × ℂ)
local notation "IX" => 𝓘(ℝ,ℝ × (ℝ × ℂ))

open private physical_eval_le_full precompose_signed_clock cancel_selector_velocity from
  KnotHolonomy.ProofExecution20261113.OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy

/-- In the original uncut chart, one geometric constant controls the two-slot
curvature insertion on every closed far-end slab. The clock is the same signed
clock in its differential identity and its curvature integral. -/
theorem the_same_signed_tube_has_one_physical_L2_energy_constant_on_all_far_slabs :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    let P := NativeP S
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ (e : Bool) (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e))
        (i : Fin G.arity),
      let Q : ℝ × (ℝ × ℂ) → P :=
        fun x => (c e (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (l u : ℝ), 2 ≤ l →
        let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
          {x | x.2.val ∈ Icc l u}
        ∀ (F : ASDClosedGraph.TwoForm S.bundle),
          ((SmoothTensor ASDAdjoint.AdjointModel (fun q => (F q).toContinuousMultilinearMap)) ∨
            ∃ (b : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle),
              sameNativeSmoothPrototype S b A F) →
        ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ (a : ℝ × ℂ → ℝ), Measurable a →
          (∀ x, ‖x.2‖ ≤ 1 → a x ∈ Icc (-δ) 1) →
        ∀ (v : ℝ × ℂ → ℝ × ℂ), (∀ x, ‖v x‖ ≤ 1) →
        let k : ℝ → (ℝ × ℂ) → ℝ≥0∞ := fun s y =>
          let x := (a y*s,y)
          let T := mfderiv 𝓘(ℝ,ℝ × (ℝ × ℂ)) (𝓡 4) Q x
          ENNReal.ofReal ‖F (Q x) ![T (a y,0), T (0,v y)]‖
        (∀ (s : ℝ) (y : ℝ × ℂ), 1 < y.1 → ‖y.2‖ ≤ 1 → DifferentiableAt ℝ a y →
          let Qs := fun x : ℝ × (ℝ × ℂ) => Q (a x.2*x.1,x.2)
          let L := mfderiv 𝓘(ℝ,ℝ × (ℝ × ℂ)) (𝓡 4) Qs (s,y)
          k s y = ENNReal.ofReal ‖F (Qs (s,y)) ![L (1,0),L (0,v y)]‖) ∧
        (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
            (∫⁻ s in Icc (0 : ℝ) 1, k s (t,z)) ^ (2 : ℕ)) ≤
          ENNReal.ofReal C *
            ∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure
        := by
  classical
  intro K d ν omega S hS hν P
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  obtain ⟨c,hc,hPrior⟩ := each_original_signed_atom_has_one_prior_physical_cylinder_cost S hS hν
  refine ⟨c,hc,?_⟩
  intro e G i Q
  obtain ⟨C,hC,hCosts⟩ := hPrior e G
  obtain ⟨hQ,B,hB,hVel⟩ := the_same_unclocked_end_torus_has_a_uniform_native_velocity_bound
    S hS hν e (c e) (hc e) G i
  let g := S.metricData.metric
  let B₀ : ℝ := 16 * B ^ 2
  have nB₀ : 0 ≤ B₀ := by positivity
  refine ⟨B₀ ^ 2 * C i, mul_nonneg (sq_nonneg _) (hC i),?_⟩
  intro l u hl W F hF δ hδ hδ1 a ha ha' v hv k
  have hJu : Icc l u ⊆ Ioi (1 : ℝ) :=
    fun _ h => (by norm_num : (1 : ℝ) < 2).trans_le (hl.trans h.1)
  refine ⟨?_,?_⟩
  · intro s y ht hz hda Qs L
    obtain ⟨hL₁,hL₂⟩ := precompose_signed_clock Q a s y (v y)
      ((hQ (a y*s,y) ht hz).mdifferentiableAt (by simp)) hda
    dsimp only [k, Qs, L]
    rw [hL₁,hL₂]
    have hCancel := cancel_selector_velocity (F (Q (a y*s,y))) (a y*s,y)
      (mfderiv IX (𝓡 4) Q (a y*s,y)) (a y) (s * fderiv ℝ a y (v y)) (v y)
    exact congrArg
      (fun z : ASDAdjoint.Fiber S.bundle (Q (a y*s,y)) => ENNReal.ofReal ‖z‖)
      hCancel.symm
  let f := fun q => ENNReal.ofReal ‖readOriginalFullCurvature S F q‖
  let A := ENNReal.ofReal B₀
  have hCostF := ((hCosts i (Icc l u) measurableSet_Icc hJu).2 F hF).2
  obtain ⟨L,_hL,hLvalue,hLbound⟩ := hCostF δ hδ hδ1 a ha ha'
  have hAt (y : Y0) (ht : y.1 ∈ Icc l u) (hz : ‖y.2‖ ≤ 1) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      k s y ≤ A * (ENNReal.ofReal |a y| * f (Q (a y*s,y))) := by
    have haI := ha' y hz
    have hAbs : |a y| ≤ 1 := abs_le.mpr ⟨(neg_le_neg hδ1).trans haI.1,haI.2⟩
    have hsAbs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    have hu : a y * s ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul]
      exact (mul_le_mul hAbs hsAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)
    let x : X0 := (a y*s,y)
    let T := mfderiv IX (𝓡 4) Q x
    let U (w : X0) := (PhysicalTangent.toNative g (Q x)).symm (T w)
    let H : Fin 2 → PhysicalTangent g (Q x) :=
      ![U (a y,0), U (0,v y)]
    have hn₀ : ‖H 0‖ ≤ B * |a y| := by
      simpa [H,U,Prod.norm_def,Real.norm_eq_abs] using
        hVel x hu (hl.trans ht.1) hz ((a y,0) : X0)
    have hv₁ : ‖((0,v y) : X0)‖ ≤ 1 := by simpa [Prod.norm_def] using hv y
    have hn₁ : ‖H 1‖ ≤ B := by
      change ‖U (0,v y)‖ ≤ B
      simpa only [mul_one] using
        (hVel x hu (hl.trans ht.1) hz ((0,v y) : X0)).trans (mul_le_mul_of_nonneg_left hv₁ (by linarith))
    have hEval := physical_eval_le_full ASDAdjoint.AdjointModel g (Q x)
      ASDDomains.coefficientBasis (F (Q x)).toContinuousMultilinearMap H
    have hRead :
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g (Q x)
          ASDDomains.coefficientBasis (F (Q x)).toContinuousMultilinearMap =
        readOriginalFullCurvature S F (Q x) := by
      simp only [CFCMetricReadout.originalTensorReadout_full_value,
        readOriginalFullCurvature, CovariantWeakSobolev.weightedTensor,one_mul,g]
      rfl
    rw [hRead] at hEval
    have hSlots : (fun j => (H j).val) = ![T (a y,0),T (0,v y)] := by
      funext j
      fin_cases j <;> rfl
    rw [hSlots] at hEval
    have hMul : ‖H 0‖ * ‖H 1‖ ≤ (B * |a y|) * B :=
      mul_le_mul hn₀ hn₁ (norm_nonneg _) (by positivity)
    have hUpper := hEval.trans (mul_le_mul_of_nonneg_left hMul
      (mul_nonneg (by norm_num) (norm_nonneg _)))
    change ENNReal.ofReal ‖F (Q x) ![T (a y,0), T (0,v y)]‖ ≤
      A * (ENNReal.ofReal |a y| * f (Q x))
    rw [show A * (ENNReal.ofReal |a y| * f (Q x)) =
      ENNReal.ofReal (B₀ * (|a y| * ‖readOriginalFullCurvature S F (Q x)‖)) from by
        simp only [A,f, ENNReal.ofReal_mul nB₀, ENNReal.ofReal_mul (abs_nonneg _)]]
    apply ENNReal.ofReal_le_ofReal
    refine hUpper.trans_eq ?_
    dsimp only [B₀]
    ring
  have hInner (t : ℝ) (ht : t ∈ Icc l u) (z : ℂ)
      (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      (∫⁻ s in Icc (0 : ℝ) 1, k s (t,z)) ≤ A * L (t,z) := by
    have hn : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [hLvalue t z hn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono
      (fun s hs => hAt (t,z) ht hn s hs))
  have hOuter :
      (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (∫⁻ s in Icc (0 : ℝ) 1, k s (t,z)) ^ (2 : ℕ)) ≤
        A ^ (2 : ℕ) * (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
          L (t,z) ^ (2 : ℕ)) := by
    rw [← lintegral_const_mul' _ _ (by simp [A])]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← lintegral_const_mul' _ _ (by simp [A])]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rw [← mul_pow]
    exact pow_le_pow_left' (hInner t ht z hz) 2
  have hFinal := hLbound 2 (by norm_num)
  simp only [ENNReal.rpow_two] at hFinal
  refine hOuter.trans ((mul_le_mul_of_nonneg_left hFinal (by positivity)).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [show A = ENNReal.ofReal B₀ from rfl,
    ← ENNReal.ofReal_pow nB₀, ← ENNReal.ofReal_mul (sq_nonneg _)]

end KnotHolonomy.ProofExecution20261113.OriginalSignedTubeHasUniformPhysicalCurvatureEnergy
