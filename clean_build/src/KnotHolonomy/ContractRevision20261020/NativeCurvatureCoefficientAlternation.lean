import KnotHolonomy.ContractRevision20261020.NativeFixedChartHodge
import KnotHolonomy.ContractRevision20261020.NativeLocalBianchiDistribution

/-! Alternation of the SAME original curvature coefficients in the
actual fixed chart. Genuine cutoffs retain this alternation globally,
including values outside the partial chart domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal SchwartzMap

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeTwoForm_tensorCoefficient_eval
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (i j : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,j] out z =
      b.repr ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q)
        ⟨(extChartAt (𝓡 4) q).symm z,
          F ((extChartAt (𝓡 4) q).symm z) ![chartFrame q z i,chartFrame q z j]⟩).2 out := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro i j out
  have hpair : (fun l : Fin 2 => chartFrame q z (![i,j] l)) =
      ![chartFrame q z i,chartFrame q z j] := by
    funext l
    fin_cases l <;> rfl
  unfold tensorCoefficient
  rw [hpair]
  rfl

theorem nativeTwoForm_tensorCoefficient_diagonal
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (i : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,i] out z = 0 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i out
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  rw [nativeTwoForm_tensorCoefficient_eval E J b F q z i i out]
  change L ((F x) ![chartFrame q z i,chartFrame q z i]) = 0
  have h : (F x) ![chartFrame q z i,chartFrame q z i] = 0 :=
    (F x).toAlternatingMap.map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := 1) rfl (by decide)
  rw [h,map_zero]

theorem nativeTwoForm_tensorCoefficient_skew
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (i j : Fin 4) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,j] out z =
      -tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![j,i] out z := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j out
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hv : (![chartFrame q z j,chartFrame q z i] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![chartFrame q z i,chartFrame q z j] := by
    funext l
    fin_cases l <;> simp
  have h := (F x).toAlternatingMap.map_swap ![chartFrame q z j,chartFrame q z i]
    (i := (0 : Fin 2)) (j := 1) (by decide)
  rw [hv] at h
  change (F x) ![chartFrame q z i,chartFrame q z j] =
    -(F x) ![chartFrame q z j,chartFrame q z i] at h
  rw [nativeTwoForm_tensorCoefficient_eval E J b F q z i j out,
    nativeTwoForm_tensorCoefficient_eval E J b F q z j i out]
  change L ((F x) ![chartFrame q z i,chartFrame q z j]) =
    -L ((F x) ![chartFrame q z j,chartFrame q z i])
  rw [h,map_neg]

section LocalScalar
variable {n : ℕ}

theorem nativeLocalizedTwoFormDistribution_diagonal
    (U : Set (Model n)) (f : Fin n → Fin n → Model n → ℝ)
    (hf : ∀ i j, LocallyL2 U (f i j))
    (hdiag : ∀ i z, z ∈ U → f i i z = 0)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i : Fin n) :
    nativeLocalizedTwoFormDistribution U f hf psi hpsi hc hsub i i = 0 := by
  have hfun : (fun z => psi z*f i i z) = 0 := by
    funext z
    by_cases hz : z ∈ tsupport psi
    · rw [hdiag i z (hsub hz),mul_zero] <;> rfl
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul] <;> rfl
  have hLp := nativeLocalFourierSobolev_cutoff_memLp
    (nativeLocalFourierSobolev_order_zero U (f i i) (hf i i)) psi hpsi hc hsub
  have hd := nativeRealL2Distribution_ae_congr (fun z => psi z*f i i z) 0 hLp MemLp.zero
    (Eventually.of_forall fun z => congrFun hfun z)
  change nativeRealL2Distribution (fun z => psi z*f i i z) hLp = 0
  rw [hd,nativeRealL2Distribution_zero]

theorem nativeLocalizedTwoFormDistribution_skew
    (U : Set (Model n)) (f : Fin n → Fin n → Model n → ℝ)
    (hf : ∀ i j, LocallyL2 U (f i j))
    (hskew : ∀ i j z, z ∈ U → f i j z = -f j i z)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i j : Fin n) :
    nativeLocalizedTwoFormDistribution U f hf psi hpsi hc hsub i j =
      -nativeLocalizedTwoFormDistribution U f hf psi hpsi hc hsub j i := by
  have hfun : (fun z => psi z*f i j z) = -(fun z => psi z*f j i z) := by
    funext z
    by_cases hz : z ∈ tsupport psi
    · simp only [hskew i j z (hsub hz),Pi.neg_apply,mul_neg]
    · simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul,Pi.neg_apply,neg_zero]
  have hLp (i j : Fin n) := nativeLocalFourierSobolev_cutoff_memLp
    (nativeLocalFourierSobolev_order_zero U (f i j) (hf i j)) psi hpsi hc hsub
  have hd := nativeRealL2Distribution_ae_congr (fun z => psi z*f i j z)
    (-(fun z => psi z*f j i z)) (hLp i j) (hLp j i).neg
    (Eventually.of_forall fun z => congrFun hfun z)
  change nativeRealL2Distribution (fun z => psi z*f i j z) (hLp i j) =
    -nativeRealL2Distribution (fun z => psi z*f j i z) (hLp j i)
  rw [hd,nativeRealL2Distribution_neg]

end LocalScalar
end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
