import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryCoordinatesOfEveryPhysicalOneFormAreUniformlyControlledAroundTheActualCenter
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheOrdinaryCoordinatesOfEveryPhysicalOneFormAreUniformlyControlledAroundTheActualCenter
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private zeroJet_ofCore_ae unitRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization
set_option maxHeartbeats 54000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise

universe u

section Core

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The original unweighted core represents its own zeroth jet. -/
private theorem core_realization
    (S : ASDSetup.Raw.{u} disk ν omega) (A : ActualCore S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      1 (S.order - 1) (fun _ => 1) (actualCoreOf S A) A.val.val := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let ms : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  change unitRead S A.val.val =ᵐ[S.measure] (fun q => (1 : ℝ) •
    (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (actualCoreOf S A)) q)
  filter_upwards [zeroJet_ofCore_ae S 1 (S.order - 1) A] with q hq
  rw [one_smul]
  exact hq.symm

/-- Reconstruct the row in the chosen bundle frame directly from the
basis coordinates. This identity uses the literal tensor at the chart
point and holds independently of any regularity of that tensor. -/
private theorem literal_row
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b₀ := ASDDomains.coefficientBasis
    ∀ (a : ASDGeometry.Complement G) (H : ASDAdjoint.CovariantTensor E 1)
      (z : E4) (j : Fin 4),
      let q := (extChartAt (𝓡 4) a).symm z
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l) =
        (T ⟨q, H q (fun k => chartFrame a z (![j] k))⟩).2 := by
  intro G E J b₀ a H z j q T
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let args : Fin 1 → TangentSpace (𝓡 4) q :=
    fun k => chartFrame a z (![j] k)
  let value : V := (T ⟨q, H q args⟩).2
  exact b₀.sum_repr value

/-- The core carries smoothness on the full intersection of the chart
target and the inverse image of the bundle domain. Restrict that same
fact to the common window before applying the representative theorem. -/
private theorem core_continuity
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b₀ := ASDDomains.coefficientBasis
    ∀ (a : ASDGeometry.Complement G) (D : Set E4),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      D ⊆ U → ∀ A : ActualCore S,
        ContinuousOn (fun z (j : Fin 4) =>
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ A.val.val a ![j] l z • b₀ l) D := by
  intro G E J b₀ a D χ T U hD A
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  apply continuousOn_pi.mpr
  intro j
  let row := fun z : E4 =>
    (T ⟨χ.symm z, A.val.val (χ.symm z) (fun k => chartFrame a z (![j] k))⟩).2
  have hs : ContDiffOn ℝ ∞ row U := A.val.property.1 a ![j]
  have hc : ContinuousOn row D := hs.continuousOn.mono hD
  apply hc.congr
  intro z _
  exact literal_row S a A.val.val z j

/-- Evaluation in the only tensor slot is linear. The chart rows use a
function of a singleton index, whereas the desired tensor value uses a
singleton vector. Identify both with the same updated zero argument. -/
private theorem chart_velocity
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b₀ := ASDDomains.coefficientBasis
    ∀ (a : ASDGeometry.Complement G) (z v : E4),
      let q := (extChartAt (𝓡 4) a).symm z
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let u := ∑ j : Fin 4, v j • chartFrame a z j
      q ∈ T.baseSet → ∀ H : ASDAdjoint.CovariantTensor E 1,
        (∑ j : Fin 4, v j •
          (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l)) =
          T.continuousLinearMapAt ℝ q (H q ![u]) := by
  intro G E J b₀ a z v q T u hq H
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let slot := (H q).toContinuousLinearMap (fun _ => 0) 0
  let B := T.continuousLinearMapAt ℝ q
  let L := B.comp slot
  have eval (w : TangentSpace (𝓡 4) q) :
      L w = B (H q ![w]) := by
    have hu : Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) q)) 0 w =
        ![w] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    change B (H q (Function.update (fun _ => 0) 0 w)) = _
    rw [hu]
  have hv (j : Fin 4) :
      (fun k : Fin 1 => chartFrame a z (![j] k)) = ![chartFrame a z j] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hrow (j : Fin 4) :
      (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l) =
        L (chartFrame a z j) := by
    rw [literal_row S a H z j, hv j, eval]
    exact (T.continuousLinearMapAt_apply_of_mem ℝ hq (H q ![chartFrame a z j])).symm
  calc
    _ = ∑ j : Fin 4, v j • L (chartFrame a z j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hrow]
    _ = L u := by
      dsimp only [u]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
    _ = _ := eval u

end Core

/-- Estimate the directional error by the coordinate one-norm of the
actual velocity. The common constant for the rows is unchanged. -/
private theorem directional_error
    (v : E4) (r s : Fin 4 → V) (C d : ℝ)
    (h : ‖r - s‖ ≤ C * d) :
    ‖(∑ j : Fin 4, v j • r j) - (∑ j : Fin 4, v j • s j)‖ ≤
      (C * ∑ j : Fin 4, ‖v j‖) * d := by
  have hcoord (j : Fin 4) : ‖r j - s j‖ ≤ C * d :=
    (norm_le_pi_norm (r - s) j).trans h
  have hterm (j : Fin 4) :
      ‖v j • r j - v j • s j‖ ≤ ‖v j‖ * (C * d) := by
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (hcoord j) (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin 4, ‖v j • r j - v j • s j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 4, ‖v j‖ * (C * d) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = (∑ j : Fin 4, ‖v j‖) * (C * d) := (Finset.sum_mul _ _ _).symm
    _ = (C * ∑ j : Fin 4, ‖v j‖) * d := by
      rw [← mul_assoc, mul_comm _ C]

theorem every_actual_smooth_core_reading_on_the_open_window_is_the_continuous_representative_in_each_tangent_direction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let c := χ a
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l
    0 < R → Metric.closedBall c R ⊆ U →
    ∃ (D : Set E4) (C : ℝ) (f : S.Configuration → E4 → Fin 4 → V),
      IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧ 0 ≤ C ∧
      (∀ x, ContinuousOn (f x) D) ∧
      (∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        phys x H → (f x =ᵐ[(volume : Measure E4).restrict D] read H) ∧
        (ContinuousOn (read H) D → EqOn (f x) (read H) D)) ∧
      (∀ x y z, z ∈ D → ‖f x z - f y z‖ ≤ C * dist x y) ∧
      ∀ z ∈ D, ∀ v : E4,
        let u := ∑ j : Fin 4, v j • chartFrame a z j
        let F := fun x => ∑ j : Fin 4, v j • f x z j
        (∀ A : ActualCore S, F (actualCoreOf S A) =
          T.continuousLinearMapAt ℝ (χ.symm z) (A.val.val (χ.symm z) ![u])) ∧
        ∀ x y, ‖F x - F y‖ ≤ (C * ∑ j : Fin 4, ‖v j‖) * dist x y := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U c read hR hU
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  obtain ⟨D, C, f, ho, hcenter, hsub, hC, hcont, hagree, hbound⟩ :=
    one_open_neighborhood_of_each_ordinary_center_controls_all_original_configuration_readings_and_their_smooth_values
      S hg a R hR hU
  have hDU : D ⊆ U := hsub.trans (Metric.ball_subset_closedBall.trans hU)
  have hcore (A : ActualCore S) :
      EqOn (f (actualCoreOf S A)) (read A.val.val) D := by
    have hphys : phys (actualCoreOf S A) A.val.val := core_realization S A
    have hc : ContinuousOn (read A.val.val) D := core_continuity S a D hDU A
    exact (hagree (actualCoreOf S A) A.val.val hphys).2 hc
  refine ⟨D, C, f, ho, hcenter, hsub, hC, hcont, hagree, hbound, ?_⟩
  intro z hz v u F
  have hbase : χ.symm z ∈ T.baseSet := (hDU hz).2
  constructor
  · intro A
    have he : f (actualCoreOf S A) z = read A.val.val z := hcore A hz
    change (∑ j : Fin 4, v j • f (actualCoreOf S A) z j) = _
    rw [he]
    exact chart_velocity S a z v hbase A.val.val
  · intro x y
    exact directional_error v (f x z) (f y z) C (dist x y) (hbound x y z hz)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
