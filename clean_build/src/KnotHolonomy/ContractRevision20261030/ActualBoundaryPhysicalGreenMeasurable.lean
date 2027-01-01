import KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

/-! Measurability of the literal physical current, from the original
boundary L2 representatives and the smooth physical scalar.  This is
independent of either local Green caller and does not assume a weak
equation, a global current L1 bound, or an additional field derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenMeasurable
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeProductEndSmoothOneForm NativeProductEndInverse
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualRoughEndNormalL2
open ActualCompactEndChartTests ActualEndSignedL2Readback ActualPhysicalTransposeJetMatrix
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualBoundarySuspension_cross_endFrame_inner
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (i r : Fin 4) :
    let p := nativeProductEndParameter S.completion side anchor q
    inner ℝ
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi q
        (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i q))
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psi q
        (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor r q)) =
      inner ℝ (actualScalarSignCoordinates (if side then 1 else -1) (chi p.2.val • u p.1) i)
        (actualScalarSignCoordinates (if side then 1 else -1) (psi p.2.val • v p.1) r) := by
  obtain ⟨p,ht,rfl⟩ := hq
  dsimp only
  rw [nativeProductEndParameter_point,actualParallelEndFrame_atPoint,actualParallelEndFrame_atPoint]
  have hc : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by
    cases side <;> norm_num
  have hu := actualSignedReconstruction_endCoefficient S hS circle0 side anchor
    (if side then 1 else -1) hc (fun p => chi p.2.val • u p.1) p ht i
  have hv := actualSignedReconstruction_endCoefficient S hS circle0 side anchor
    (if side then 1 else -1) hc (fun p => psi p.2.val • v p.1) p ht r
  rw [← hu,← hv,LinearIsometryEquiv.inner_map_map]
  rfl

include hS in
theorem actualPhysicalScalar_end_derivative_continuousOn
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (d : Fin 4) :
    ContinuousOn (fun q => mvfderiv (𝓡 4) f q
      (actualParallelEndFrame S.completion nu circle0 side anchor d q)) (actualPhysicalTailSet S side) := by
  have hd : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion) =>
        mvfderiv (𝓡 4) f z.proj z.2) := by
    apply contMDiffOn_univ.mp
    simpa only [preimage_univ] using native_mvfderiv_evaluation_contMDiffOn (𝓡 4)
      Set.univ isOpen_univ f hf.contMDiffOn
  have he : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,actualParallelEndFrame S.completion nu circle0 side anchor d q⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) (actualPhysicalTailSet S side) := by
    intro q hq
    exact (actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor
      S.metricData hS.metric d q (actualPhysicalTailSet_subset_end S side hq)).contMDiffWithinAt
  exact (hd.comp_contMDiffOn he).continuousOn

theorem actualBoundaryPhysicalGreenCurrent_zero_off_tail
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ actualPhysicalTailSet S side) :
    actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi f q=0 := by
  simp only [actualBoundaryPhysicalGreenCurrent,actualSignedBoundarySuspension,
    actualEndTailZeroExtension,if_neg hq,ContinuousMultilinearMap.zero_apply,
    inner_zero_left,mul_zero,Finset.sum_const_zero]

include hS in
/-- Only the original common compact time cutoff and physical smooth
scalar are used.  The fixed L2 representatives are Borel before any
weak or H1 equation is invoked. -/
theorem actualBoundaryPhysicalGreenCurrent_measurable
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) :
    Measurable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f) := by
  classical
  let U := actualPhysicalTailSet S side
  let p : U → NativeEndProduct K side := fun q =>
    nativeProductEndParameter S.completion side anchor q.val
  have hp : Continuous p := by
    have he : ContinuousOn (nativeProductEndParameter S.completion side anchor)
        (physicalEndOpen S.completion side) := fun q hq =>
      (nativeProductEndParameter_contMDiffAt S.completion side anchor q hq).continuousAt.continuousWithinAt
    exact he.comp_continuous continuous_subtype_val
      (fun q => actualPhysicalTailSet_subset_end S side q.property)
  have hc : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by
    cases side <;> norm_num
  let a : U → RealForm := fun q => actualScalarSignCoordinates (if side then 1 else -1)
    (chi (p q).2.val • u (p q).1)
  let b : U → RealForm := fun q => actualScalarSignCoordinates (if side then 1 else -1)
    (chi (p q).2.val • v (p q).1)
  have ha : Measurable a := (actualSignedBoundaryInput_measurable_memLp S hS
    (if side then 1 else -1) hc side u chi hchi hcchi).1.comp hp.measurable
  have hb : Measurable b := (actualSignedBoundaryInput_measurable_memLp S hS
    (if side then 1 else -1) hc side v chi hchi hcchi).1.comp hp.measurable
  have hd (d : Fin 4) : Measurable (fun q : U => mvfderiv (𝓡 4) f q.val
      (actualParallelEndFrame S.completion nu circle0 side anchor d q.val)) :=
    ((actualPhysicalScalar_end_derivative_continuousOn S hS circle0 side anchor f hf d).comp_continuous
      continuous_subtype_val (fun q : U => q.property)).measurable
  let j : U → ℝ := fun q => actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f q.val
  have hj : Measurable j := by
    have hsum : Measurable (fun q : U => ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          mvfderiv (𝓡 4) f q.val (actualParallelEndFrame S.completion nu circle0 side anchor d q.val) *
            inner ℝ (a q i) (b q r)) := by
      apply Finset.measurable_sum
      intro r _
      apply Finset.measurable_sum
      intro d _
      apply Finset.measurable_sum
      intro i _
      exact (measurable_const.mul (hd d)).mul
        (continuous_inner.measurable.comp
          (((PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) i).measurable.comp ha).prodMk
            ((PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) r).measurable.comp hb)))
    convert hsum using 1
    funext q
    dsimp only [j,actualBoundaryPhysicalGreenCurrent]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro i _
    rw [actualBoundarySuspension_cross_endFrame_inner S hS circle0 side anchor
      u v chi chi q.val q.property i r]
  have hm : Measurable (fun q => if hq : q ∈ U then j ⟨q,hq⟩ else 0) :=
    hj.dite measurable_const (actualPhysicalTailSet_measurable S side)
  convert hm using 1
  funext q
  by_cases hq : q ∈ U
  · simp only [dif_pos hq,j]
  · rw [dif_neg hq,actualBoundaryPhysicalGreenCurrent_zero_off_tail S circle0 side anchor
      u v chi chi f q hq]

include hS in
theorem actualBoundaryPhysicalGreenCurrent_aestronglyMeasurable
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) :
    AEStronglyMeasurable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f) S.measure :=
  (actualBoundaryPhysicalGreenCurrent_measurable S hS circle0 side anchor u v chi hchi hcchi f hf).aestronglyMeasurable

#print axioms actualBoundarySuspension_cross_endFrame_inner
#print axioms actualPhysicalScalar_end_derivative_continuousOn
#print axioms actualBoundaryPhysicalGreenCurrent_measurable
#print axioms actualBoundaryPhysicalGreenCurrent_aestronglyMeasurable
end KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenMeasurable
end
