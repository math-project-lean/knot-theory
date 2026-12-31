import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricFramePreservesTheTangentOrientationSign
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

noncomputable section
open MeasureTheory Set Filter Function Bundle Manifold Module
open scoped MatrixOrder Matrix.Norms.L2Operator Topology ContDiff Manifold BigOperators Bundle Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open scoped Classical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasurableOrientationCorrectionReadsTheActualForms

universe u

private theorem read_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (c d : ℝ) (v w : E) :
    a ![c • v, d • w] = (c * d) * a ![v,w] := by
  have h := a.map_smul_univ ![c,d] ![v,w]
  have hv : (fun i => ![c,d] i • ![v,w] i) = ![c • v,d • w] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, Fin.prod_univ_two, smul_eq_mul] at h
  exact h

theorem measurable_orientation_correction_reads_the_actual_forms :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    Measurable τ ∧ AEStronglyMeasurable τ S.measure ∧
    ∀ q : P, 0 < ASDGeometry.orientationForm G q (e' q) ∧
      (∀ (α : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (i : Fin 4),
        α (e' q i) = ε q i * α (e q i)) ∧
      ∀ (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
        β ![e' q (ASDGeometry.pairFirst k), e' q (ASDGeometry.pairSecond k)] =
          (if k.val < 3 then τ q else 1) *
          β ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] := by
  intro K disk ν omega S G P g e τ hFrames ε e'
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  have hs := OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume S hFrames
  have hm := OriginalASDMetricFramePreservesTheTangentOrientationSign.metric_frame_preserves_the_tangent_orientation_sign S
  have ht : τ = fun q : P =>
      if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
      then (1 : ℝ) else -1 := funext fun q => (hm q).1
  have hτ : Measurable τ := by rw [ht]; exact hs.2.2.1
  refine ⟨hτ, hτ.aestronglyMeasurable, fun q => ⟨?_, ?_, ?_⟩⟩
  · have h := (ASDGeometry.orientationForm G q).toAlternatingMap.map_smul_univ (ε q) (e q)
    have hp : (∏ i, ε q i) = τ q := by simp [ε]
    rw [hp, smul_eq_mul] at h
    exact lt_of_lt_of_eq (hm q).2.1 h.symm
  · intro α i
    exact α.map_smul (ε q i) (e q i)
  · intro β k
    have hc : ε q (ASDGeometry.pairFirst k) * ε q (ASDGeometry.pairSecond k) =
        (if k.val < 3 then τ q else 1) := by
      fin_cases k <;> norm_num [ε, ASDGeometry.pairFirst, ASDGeometry.pairSecond]
    rw [← hc]
    exact read_pair β.toAlternatingMap (ε q (ASDGeometry.pairFirst k))
      (ε q (ASDGeometry.pairSecond k)) (e q (ASDGeometry.pairFirst k))
      (e q (ASDGeometry.pairSecond k))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    Measurable τ ∧ AEStronglyMeasurable τ S.measure ∧
    ∀ q : P, 0 < ASDGeometry.orientationForm G q (e' q) ∧
      (∀ (α : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (i : Fin 4),
        α (e' q i) = ε q i * α (e q i)) ∧
      ∀ (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
        β ![e' q (ASDGeometry.pairFirst k), e' q (ASDGeometry.pairSecond k)] =
          (if k.val < 3 then τ q else 1) *
          β ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] := measurable_orientation_correction_reads_the_actual_forms.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasurableOrientationCorrectionReadsTheActualForms
