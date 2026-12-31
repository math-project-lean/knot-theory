import Pro002V004.OriginalSignedEndCoefficientAlgebra
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeDualColumns
import Pro002V004.OriginalCompactLocalTensorReturn
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import Pro002V004.OriginalBoundaryCompactStripCoefficients

/- V004 source unit: OriginalEndCompactTensorLift -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002Resume.OriginalEndInverseSmoothness
open Pro002V004.OriginalEndColorSmoothInverse
open Pro002V004.OriginalEndNativeDualColumns
open Pro002V004.OriginalCompactLocalTensorReturn
open OriginalASDSelectedSourceUsesItsActualFrames
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndCompactTensorLift
universe u

/-- Every smooth compact coefficient array on the same actual end cylinder
has a literal compact lift in the original native core. The tensor is
constructed from the actual metric dual and original end color inverse.
The same ActualSourceFrameReads is used for its native admission. -/
theorem actual_source_frames_lift_every_same_compact_smooth_end_coefficient
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ))
    (side : Bool) (z₀ : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let I := AdjointModelIdentification.modelIdentification.val
    let color := fun q : P => I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    ∀ (U : TopologicalSpace.Opens P) (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap S.completion side (r q) = q.val) →
      (∀ q, 1 < (r q).2.val) →
      let W := actualEndRegionDirection S.completion side (ν : ℝ) z₀ U r
      ∀ (p k : ℕ)
        (z : B × ↥Completion.PositiveTime →
          PiLp 2 (fun _ : Fin p → Fin 4 => SU2HilbertTrace.HilbertSU2)),
        ContMDiff Completion.ambientEndModel
          𝓘(ℝ,PiLp 2 (fun _ : Fin p → Fin 4 => SU2HilbertTrace.HilbertSU2)) ∞ z →
        ∀ (C : Set (B × ↥Completion.PositiveTime)), IsCompact C →
          (∀ x ∉ C, z x = 0) →
          (actualEndMap S.completion side '' C) ⊆ U →
          ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
            (∀ (q : U) (τ : Fin p → Fin 4),
              color q.val (b.val.val q.val (fun j => W (τ j) q.val)) = z (r q) τ) ∧
            (∀ q ∉ actualEndMap S.completion side '' C, b.val.val q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro _P B I color U r hr hInv hFar W p k z hz C hC hZero hCU
  obtain ⟨Θ,hTheta,_hThetaSmooth,hKronecker⟩ :=
    same_original_end_has_all_its_native_smooth_dual_tensor_columns
      S hGeom hν side z₀ U r hr hInv hFar
  obtain ⟨hColorSmooth,_hColorReturn,_hColorLeft,_hColorNorm⟩ :=
    same_original_end_color_inverse_is_native_smooth S side
  have hrSmooth := same_continuous_actual_end_inverse_is_smooth
    S.completion side U r hr hInv
  let c (σ : Fin p → Fin 4) (q : P) : SU2HilbertTrace.HilbertSU2 :=
    if hq : q ∈ U then z (r ⟨q,hq⟩) σ else 0
  let T : ASDAdjoint.CovariantTensor S.bundle p :=
    fun q => ∑ σ : Fin p → Fin 4, Θ p σ (c σ q) q
  let L : Set P := actualEndMap S.completion side '' C
  have hL : IsCompact L := hC.image (actualEndMap_smooth S.completion side).continuous
  have hcZero (q : P) (hq : q ∉ L) (σ : Fin p → Fin 4) : c σ q = 0 := by
    by_cases hqU : q ∈ U
    · have hrC : r ⟨q,hqU⟩ ∉ C := by
        intro h
        exact hq ⟨r ⟨q,hqU⟩,h,hInv ⟨q,hqU⟩⟩
      simp only [c,dif_pos hqU,hZero _ hrC]
      rfl
    · simp only [c,dif_neg hqU]
  have hTZero (q : P) (hq : q ∉ L) : T q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (∑ σ : Fin p → Fin 4, Θ p σ (c σ q) q) v = 0
    simp only [ContinuousMultilinearMap.sum_apply,hTheta,hcZero q hq,map_zero,smul_zero,
      Finset.sum_const_zero]
  have hColor (σ : Fin p → Fin 4) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,(color q).inverse (c σ q)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) U := by
    have hzσ : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
        (fun x => z x σ) :=
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin p → Fin 4 => SU2HilbertTrace.HilbertSU2) σ).contDiff.contMDiff).comp hz
    have hCyl := hColorSmooth (fun x => z x σ) hzσ
    have hRegion := hCyl.comp hrSmooth
    have hRestrict : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q : U => (⟨q.val,(color q.val).inverse (c σ q.val)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) := by
      apply hRegion.congr
      intro q
      change (⟨q.val,(color q.val).inverse (c σ q.val)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)) =
        ⟨actualEndMap S.completion side (r q),
          (color (actualEndMap S.completion side (r q))).inverse (z (r q) σ)⟩
      rw [hInv q]
      simp only [c,dif_pos q.property]
      rfl
    intro q hq
    exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨q,hq⟩)).mp
      (hRestrict ⟨q,hq⟩)).contMDiffWithinAt
  have hW (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,W i q⟩ : TangentBundle (𝓡 4) P)) U := by
    intro q hq
    exact (actual_end_region_directions_are_native_smooth_at_every_region_point
      S.completion side hν.ne' z₀ U r hr hInv i q hq).contMDiffWithinAt
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
    apply same_compact_local_native_tensor_is_original_smooth
      S p T U U.isOpen L hL hCU hTZero
    intro O hO hOU V hV
    have hTerm (σ : Fin p → Fin 4) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,Θ p σ (c σ q) q (fun j => V j q)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) O := by
      have hMetric (j : Fin p) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun q => S.metricData.metric.tensor q (W (σ j) q) (V j q)) O :=
        LeviCivitaSmooth.metric_pairing_contMDiffOn S.metricData.metric O hO
          (W (σ j)) (V j) ((hW (σ j)).mono hOU) (hV j)
      have hProduct (s : Finset (Fin p)) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun q => ∏ j ∈ s, S.metricData.metric.tensor q (W (σ j) q) (V j q)) O := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using (contMDiffOn_const (c := (1 : ℝ)))
        | @insert j s hj ih =>
            apply ((hMetric j).mul ih).congr
            intro q hq
            simp only [Finset.prod_insert hj, Pi.mul_apply]
      apply ((hProduct Finset.univ).smul_section ((hColor σ).mono hOU)).congr
      intro q hq
      exact congrArg (fun a : ASDAdjoint.Fiber S.bundle q =>
        (⟨q,a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)))
        (hTheta p σ (c σ q) q (fun j => V j q))
    have hSum (s : Finset (Fin p → Fin 4)) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,∑ σ ∈ s, Θ p σ (c σ q) q (fun j => V j q)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) O := by
      induction s using Finset.induction_on with
      | empty =>
          apply ((Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 4)
            (F := ASDAdjoint.AdjointModel)
            (E := ASDAdjoint.Fiber S.bundle)).contMDiffOn).congr
          intro q hq
          simp only [Finset.sum_empty]
          rfl
      | @insert σ s hσ ih =>
          apply ((hTerm σ).add_section ih).congr
          intro q hq
          simp only [Finset.sum_insert hσ]
          rfl
    simpa only [T,ContinuousMultilinearMap.sum_apply] using hSum Finset.univ
  have hνNat : ν ≠ 0 := by intro h; simp [h] at hν
  obtain ⟨b,hb⟩ :=
    OriginalASDMeasuredPRO002CompactSmoothNativeReturn.actual_source_frames_return_every_same_compact_smooth_native_tensor
        S hFrame hGeom hνNat p k T hSmooth L hL hTZero
  refine ⟨b,?_,?_⟩
  · intro q τ
    rw [hb]
    change color q.val ((∑ σ : Fin p → Fin 4, Θ p σ (c σ q.val) q.val)
      (fun j => W (τ j) q.val)) = z (r q) τ
    simp only [ContinuousMultilinearMap.sum_apply,map_sum]
    calc
      _ = ∑ σ : Fin p → Fin 4, if σ = τ then c σ q.val else 0 := by
        apply Finset.sum_congr rfl
        intro σ hσ
        exact hKronecker p σ τ (c σ q.val) q
      _ = z (r q) τ := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          c, dif_pos q.property]
  · intro q hq
    rw [hb]
    exact hTZero q hq

end Pro002V004.OriginalEndCompactTensorLift

end -- noncomputable section for OriginalEndCompactTensorLift

