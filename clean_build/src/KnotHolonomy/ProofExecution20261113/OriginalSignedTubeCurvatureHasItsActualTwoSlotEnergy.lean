import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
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
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalSignedPrefixMassHasItsActualWholeTimeCurvatureEnergy
open PhysicalTangentMetric
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 19000000
set_option maxRecDepth 14000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy

universe u

universe w
local notation "Y0" => ℝ × ℂ
local notation "X0" => ℝ × (ℝ × ℂ)
local notation "IX" => 𝓘(ℝ,ℝ × (ℝ × ℂ))

private theorem physical_eval_le_full
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] {r : ℕ}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type w} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 4)]
    (g : SmoothMetric (n := 4) P) (q : P) (b : Module.Basis (Fin r) ℝ F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (V q))
    (x : Fin 2 → PhysicalTangent g q) :
    ‖T (fun j => (x j).val)‖ ≤
      16 * ‖CFCMetricReadout.originalTensorReadout (V := V) F g q b T‖ *
        (‖x 0‖ * ‖x 1‖) := by
  classical
  let E := CFCMetricReadout.originalMetricONB g q
  let R := CFCMetricReadout.originalTensorReadout (V := V) F g q b T
  let c (j : Fin 2) (i : Fin 4) := E.repr (x j) i
  let W (i : Fin 4) := (E i).val
  have hCoord (j : Fin 2) (i : Fin 4) : |c j i| ≤ ‖x j‖ := by
    rw [← Real.norm_eq_abs, ← E.repr.norm_map (x j)]
    exact PiLp.norm_apply_le (E.repr (x j)) i
  have hX : (fun j => (x j).val) = fun j => ∑ i : Fin 4, c j i • W i := by
    funext j
    have h := congrArg (PhysicalTangent.toNative g q) (E.sum_repr (x j))
    simpa only [map_sum, map_smul,
      PhysicalTangent.toNative_apply, c, W] using h.symm
  have hR (a : Fin 2 → Fin 4) : ‖T (fun j => W (a j))‖ ≤ ‖R‖ := by
    have hSq := CFCMetricReadout.originalTensorReadout_norm_sq F g q b E T
    change ‖R‖ ^ 2 = _ at hSq
    simp only [PhysicalTangent.physicalTensor_apply] at hSq
    have hB : ‖T (fun j => W (a j))‖ ^ 2 ≤ ‖R‖ ^ 2 := by
      rw [hSq]
      exact Finset.single_le_sum (fun z _ => sq_nonneg ‖T (fun j => W (z j))‖)
        (Finset.mem_univ a)
    exact le_of_sq_le_sq hB (norm_nonneg R)
  rw [hX]
  change ‖T.toMultilinearMap (fun j => ∑ i : Fin 4, c j i • W i)‖ ≤ _
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]
  calc
    _ ≤ ∑ a : Fin 2 → Fin 4, ‖(∏ j, c j (a j)) • T (fun j => W (a j))‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin 2 → Fin 4, ‖R‖ * (‖x 0‖ * ‖x 1‖) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, Fin.prod_univ_two, mul_comm ‖R‖]
      apply mul_le_mul _ (hR a) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact mul_le_mul (hCoord 0 (a 0)) (hCoord 1 (a 1)) (abs_nonneg _) (norm_nonneg _)
    _ = 16 * ‖R‖ * (‖x 0‖ * ‖x 1‖) := by
      simp [mul_assoc]

private theorem precompose_signed_clock
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (Q : X0 → P) (a : Y0 → ℝ) (s : ℝ) (y v : Y0)
    (hQ : MDifferentiableAt IX (𝓡 4) Q (a y*s,y))
    (ha : DifferentiableAt ℝ a y) :
    let T := mfderiv IX (𝓡 4) Q (a y*s,y)
    let L := mfderiv IX (𝓡 4) (fun x : X0 => Q (a x.2*x.1,x.2)) (s,y)
    L (1,0) = T (a y,0) ∧ L (0,v) = T (s * fderiv ℝ a y v,v) := by
  let f : X0 → X0 := fun x => (a x.2*x.1,x.2)
  have hs : HasFDerivAt (fun x : X0 => a x.2)
      ((fderiv ℝ a y).comp (ContinuousLinearMap.snd ℝ ℝ Y0)) (s,y) :=
    ha.hasFDerivAt.comp (s,y) (hasFDerivAt_snd (p := (s,y)) (𝕜 := ℝ))
  have hF := (hs.mul (hasFDerivAt_fst (p := (s,y)) (𝕜 := ℝ))).prodMk
    (hasFDerivAt_snd (p := (s,y)) (𝕜 := ℝ))
  have hf : MDifferentiableAt IX IX f (s,y) :=
    hF.differentiableAt.mdifferentiableAt
  intro T L
  have hL (w : X0) : L w = T (fderiv ℝ f (s,y) w) := by
    change mfderiv IX (𝓡 4) (Q ∘ f) (s,y) w = _
    have h := mfderiv_comp_apply (I := IX) (I' := IX) (I'' := 𝓡 4) (s,y) hQ hf
      (show TangentSpace IX (s,y) from w)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hfd := hF.fderiv
  change fderiv ℝ f (s,y) = _ at hfd
  rw [hL, hL, hfd]
  exact ⟨by simp, by simp⟩

private theorem alternating_parallel_subtract
    {V Z : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid Z] [Module ℝ Z] [TopologicalSpace Z]
    (F : V [⋀^Fin 2]→L[ℝ] Z) (p w : V) (a b : ℝ) :
    F ![a • p, b • p + w] = F ![a • p,w] := by
  classical
  have h₀ (x y z : V) : Function.update ![x,y] (0 : Fin 2) z = ![z,y] := by
    funext i
    fin_cases i <;> simp
  have h₁ (x y z : V) : Function.update ![x,y] (1 : Fin 2) z = ![x,z] := by
    funext i
    fin_cases i <;> simp
  have hp : F ![p,p] = 0 :=
    F.map_eq_zero_of_eq ![p,p] (i := 0) (j := 1) (by simp) (by decide)
  have hA : F ![a • p,b • p] = a • F ![p,b • p] := by
    simpa only [h₀] using F.map_update_smul ![p,b • p] (0 : Fin 2) a p
  have hB : F ![p,b • p] = b • F ![p,p] := by
    simpa only [h₁] using F.map_update_smul ![p,p] (1 : Fin 2) b p
  have hAdd : F ![a • p,b • p + w] = F ![a • p,b • p] + F ![a • p,w] := by
    simpa only [h₁] using F.map_update_add ![a • p,p] (1 : Fin 2) (b • p) w
  simp only [hAdd,hA,hB,hp,smul_zero,zero_add]

private theorem cancel_selector_velocity
    {V Z : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid Z] [Module ℝ Z] [TopologicalSpace Z]
    (F : V [⋀^Fin 2]→L[ℝ] Z) (x : X0) (L : TangentSpace IX x →L[ℝ] V)
    (a b : ℝ) (v : Y0) :
    F ![L (a,0),L (b,v)] = F ![L (a,0),L (0,v)] := by
  have ha : L (a,0) = a • L (1,0) := by
    rw [← map_smul]
    congr 1
    change ((a,0) : X0) = a • ((1,0) : X0)
    simp
  have hb : L (b,v) = b • L (1,0) + L (0,v) := by
    rw [← map_smul, ← map_add]
    congr 1
    change ((b,v) : X0) = b • ((1,0) : X0) + ((0,v) : X0)
    simp
  rw [ha,hb]
  exact alternating_parallel_subtract F _ _ a b

/-- The exact native curvature insertion, with signed clock speed in the
first slot and both timing and disk motion in the second, on the original
end measure. Alternation cancels the selector derivative even for negative
or zero prefix length, with no selector-derivative energy hypothesis. This is an insertion-energy estimate, not a statement about
differentiation of a weighted holonomy gradient. -/
theorem the_same_native_signed_tube_insertion_has_its_original_L2_energy :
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
        (i : Fin G.arity) (l u : ℝ), 1 < l →
      let Q : ℝ × (ℝ × ℂ) → P :=
        fun x => (c e (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
      let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
        {x | x.2.val ∈ Icc l u}
      ∃ C : ℝ, 0 ≤ C ∧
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
  intro e G i l u hl Q W
  obtain ⟨C,hC,hCosts⟩ := hPrior e G
  have hJu : Icc l u ⊆ Ioi (1 : ℝ) := fun _ h => hl.trans_le h.1
  obtain ⟨hQ,hBound⟩ := the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound
    S hS hν e (c e) (hc e) G i
  obtain ⟨B,hB,hVel⟩ := hBound l u hl
  let g := S.metricData.metric
  let B₀ : ℝ := 16 * B ^ 2
  have nB₀ : 0 ≤ B₀ := by positivity
  refine ⟨B₀ ^ 2 * C i, mul_nonneg (sq_nonneg _) (hC i),?_⟩
  intro F hF δ hδ hδ1 a ha ha' v hv k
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
        hVel x hu ht hz ((a y,0) : X0)
    have hv₁ : ‖((0,v y) : X0)‖ ≤ 1 := by simpa [Prod.norm_def] using hv y
    have hn₁ : ‖H 1‖ ≤ B := by
      change ‖U (0,v y)‖ ≤ B
      simpa only [mul_one] using
        (hVel x hu ht hz ((0,v y) : X0)).trans (mul_le_mul_of_nonneg_left hv₁ (by linarith))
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

end KnotHolonomy.ProofExecution20261113.OriginalSignedTubeCurvatureHasItsActualTwoSlotEnergy
