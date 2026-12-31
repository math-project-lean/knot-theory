import Pro002Resume.OriginalEndSmoothMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import Pro002V004.OriginalEndColorSmoothInverse
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeCoordinateInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

import Pro002V004.OriginalGivenEndRegionInverse

/- V004 source unit: OriginalEndNativeDualColumns -/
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndNativeDualColumns
universe u

/-- In every rank the dual of the actual end metric frame, multiplied by
the same original inverse end color, gives a native tensor column. Its
native evaluations are smooth on the original physical end, and its end
coefficients are exactly the Kronecker columns of that same frame. -/
theorem same_original_end_has_all_its_native_smooth_dual_tensor_columns
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool) (z₀ : Circle) :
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
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let I := AdjointModelIdentification.modelIdentification.val
    let color := fun q : P => I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    ∀ (U : TopologicalSpace.Opens P) (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap S.completion side (r q) = q.val) →
      (∀ q, 1 < (r q).2.val) →
      let W := actualEndRegionDirection S.completion side (ν : ℝ) z₀ U r
      ∃ Θ : ∀ p : ℕ, (Fin p → Fin 4) → SU2HilbertTrace.HilbertSU2 →
          ASDAdjoint.CovariantTensor S.bundle p,
        (∀ (p : ℕ) (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2)
          (q : P) (v : Fin p → TangentSpace (𝓡 4) q),
          Θ p σ c q v = (∏ j, S.metricData.metric.tensor q (W (σ j) q) (v j)) •
            (color q).inverse c) ∧
        (∀ (p : ℕ) (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2)
          (O : TopologicalSpace.Opens P), (O : Set P) ⊆ U →
          ∀ (V : Fin p → CovariantSobolev.VectorField (n := 4) (M := P)),
          (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun q => (⟨q,V j q⟩ : TangentBundle (𝓡 4) P)) O) →
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
            (fun q => (⟨q,Θ p σ c q (fun j => V j q)⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) O) ∧
        (∀ (p : ℕ) (σ τ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2) (q : U),
          color q.val (Θ p σ c q.val (fun j => W (τ j) q.val)) =
            if σ = τ then c else 0) := by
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
  intro _P B I color U r hr hInv hFar W
  let Θ : ∀ p : ℕ, (Fin p → Fin 4) → SU2HilbertTrace.HilbertSU2 →
      ASDAdjoint.CovariantTensor S.bundle p := fun p σ c q =>
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) ((color q).inverse c)).compContinuousLinearMap
      (fun j => S.metricData.metric.tensor q (W (σ j) q))
  have hValue (p : ℕ) (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2)
      (q : P) (v : Fin p → TangentSpace (𝓡 4) q) :
      Θ p σ c q v = (∏ j, S.metricData.metric.tensor q (W (σ j) q) (v j)) •
        (color q).inverse c := rfl
  obtain ⟨hColorSmooth,hColorReturn,_hColorLeft,_hColorNorm⟩ :=
    same_original_end_color_inverse_is_native_smooth S side
  have hrSmooth := same_continuous_actual_end_inverse_is_smooth
    S.completion side U r hr hInv
  have hs (c : SU2HilbertTrace.HilbertSU2) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,(color q).inverse c⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) U := by
    have hCyl := hColorSmooth (fun _ => c) contMDiff_const
    have hRegion := hCyl.comp hrSmooth
    have hRestrict : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q : U => (⟨q.val,(color q.val).inverse c⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) := by
      apply hRegion.congr
      intro q
      change (⟨q.val,(color q.val).inverse c⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)) =
          ⟨actualEndMap S.completion side (r q),
            (color (actualEndMap S.completion side (r q))).inverse c⟩
      rw [hInv q]
    intro q hq
    exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨q,hq⟩)).mp
      (hRestrict ⟨q,hq⟩)).contMDiffWithinAt
  have hW (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,W i q⟩ : TangentBundle (𝓡 4) P)) U := by
    intro q hq
    exact (actual_end_region_directions_are_native_smooth_at_every_region_point
      S.completion side hν.ne' z₀ U r hr hInv i q hq).contMDiffWithinAt
  have hPair (q : U) (i j : Fin 4) :
      S.metricData.metric.tensor q.val (W i q.val) (W j q.val) = if i = j then 1 else 0 := by
    simp only [W,actualEndRegionDirection_value]
    rw [← hInv q]
    have hFrame (k : Fin 4) :
        actualEndMetricFrame S side ((r q).1.val,(r q).2)
          (actual_boundary_cylinder_is_off_surface S.completion side (r q)) z₀ k =
        ASDGeometry.endVector S.completion side ((r q).1.val,(r q).2)
          (actual_boundary_cylinder_is_off_surface S.completion side (r q))
          (Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
            side (ν : ℝ) z₀ (r q) k) := by
      refine Fin.cases ?_ (fun j => ?_) k <;> rfl
    have h := same_original_full_end_frame_is_orthonormal S hGeom hν side
      ((r q).1.val,(r q).2) (hFar q)
      (actual_boundary_cylinder_is_off_surface S.completion side (r q)) z₀ i j
    rw [hFrame i,hFrame j] at h
    exact h
  have hColor (q : U) (c : SU2HilbertTrace.HilbertSU2) :
      color q.val ((color q.val).inverse c) = c := by
    have h := hColorReturn (r q) c
    change color (actualEndMap S.completion side (r q))
      ((color (actualEndMap S.completion side (r q))).inverse c) = c at h
    rw [hInv q] at h
    exact h
  refine ⟨Θ,hValue,?_,?_⟩
  · intro p σ c O hOU V hV
    have hMetric (j : Fin p) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun q => S.metricData.metric.tensor q (W (σ j) q) (V j q)) O :=
      LeviCivitaSmooth.metric_pairing_contMDiffOn S.metricData.metric O O.isOpen
        (W (σ j)) (V j) ((hW (σ j)).mono hOU) (hV j)
    have hProduct (s : Finset (Fin p)) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun q => ∏ j ∈ s, S.metricData.metric.tensor q (W (σ j) q) (V j q)) O := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (contMDiffOn_const (c := (1 : ℝ)))
      | @insert j s hj ih =>
          apply ((hMetric j).mul ih).congr
          intro q hq
          simp only [Finset.prod_insert hj, Pi.mul_apply]
    exact (hProduct Finset.univ).smul_section ((hs c).mono hOU)
  · intro p σ τ c q
    rw [hValue,map_smul,hColor]
    by_cases hστ : σ = τ
    · subst τ
      simp only [hPair,ite_true,Finset.prod_const_one,one_smul]
    · rw [if_neg hστ]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hστ
      have hZero : (∏ j, S.metricData.metric.tensor q.val (W (σ j) q.val) (W (τ j) q.val)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hPair,if_neg hj])
      rw [hZero,zero_smul]

end Pro002V004.OriginalEndNativeDualColumns

end -- noncomputable section for OriginalEndNativeDualColumns

