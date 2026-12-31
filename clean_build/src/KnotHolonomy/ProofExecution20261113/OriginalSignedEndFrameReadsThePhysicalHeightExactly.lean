import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameReadsThePhysicalHeightExactly

universe u

open private actualAmbientRamp from KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

theorem the_actual_height_derivative_has_the_original_incoming_and_outgoing_time_signs :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let Kb := ASDGeometry.endKnot (K := K) side
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let spatial := fun i : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
          (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame
            Kb (ν : ℝ) 1 b i)
      let endFrame : Fin 4 → TangentSpace Completion.ambientEndModel p :=
        Fin.cons (0, ASDGeometry.endTimeSign side) (fun i => (spatial i, 0))
      let h := fun p : ASDGeometry.Complement G => actualCompletedHeight disk p.val
      (∀ u : TangentSpace Completion.ambientEndModel p,
        mvfderiv (𝓡 4) h q (ASDGeometry.endVector G side p hp u) = u.2) ∧
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
        (∀ i : Fin 4, e (axis i) = ASDGeometry.endVector G side p hp (endFrame i)) ∧
        (∀ i j : Fin 4, S.metricData.metric.tensor q (e (axis i)) (e (axis j)) =
          if i = j then 1 else 0) ∧
        0 < ASDGeometry.orientationForm G q (fun i => e (axis i)) ∧
        mvfderiv (𝓡 4) h q (e (axis 0)) = ASDGeometry.endTimeSign side ∧
        ∀ i : Fin 3, mvfderiv (𝓡 4) h q (e (axis i.succ)) = 0 := by
  intro K disk ν omega S hGeom G
  let := G.ambientCharts
  let := G.ambientManifold
  intro side p ht hp q Kb b axis spatial endFrame h
  obtain ⟨_, _, _, _, hsmooth⟩ := actualAmbientRamp G side (fun _ => 0)
    contDiff_const (fun _ _ => rfl)
  have hh : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ h q :=
    (hsmooth q.val ⟨p, ht, rfl⟩).comp q (contMDiff_subtype_val (I := 𝓡 4)
      (U := G.complementOpen)).contMDiffAt
  have hread (u : TangentSpace Completion.ambientEndModel p) :
      mvfderiv (𝓡 4) h q (ASDGeometry.endVector G side p hp u) = u.2 := by
    obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ :=
      original_actual_end_has_same_complement_smooth_local_map G side p hp
    have hgerm : h ∘ f =ᶠ[𝓝 p] fun y : UnitS3 × Completion.PositiveTime => y.2.val := by
      filter_upwards [hU.mem_nhds hpU] with y hy
      change actualCompletedHeight disk (f y).val = _
      rw [hval y hy, actualCompletedHeight_openEnd]
    have hpoint : f p = q := Subtype.ext (hval p hpU)
    have hq := hh.mdifferentiableAt (by simp)
    have hchain := mvfderiv_comp_apply p
      (show MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) h (f p) from hpoint.symm ▸ hq)
      ((hf p hpU).mdifferentiableAt (by simp)) u
    have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_scalar_germ hgerm) u
    have htransport := congrArg (fun y : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) h y (show Model 4 from ASDGeometry.endVector G side p hp u)) hpoint
    have hs := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen p.2).comp p
      (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p)
    have hd := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2.val (L u)) hs.mfderiv
    calc
      _ = mvfderiv (𝓡 4) h (f p) (ASDGeometry.endVector G side p hp u) := htransport.symm
      _ = mvfderiv Completion.ambientEndModel (h ∘ f) p u := by
        simpa only [hdf u] using hchain.symm
      _ = mvfderiv Completion.ambientEndModel
          (fun y : UnitS3 × Completion.PositiveTime => y.2.val) p u := hder
      _ = u.2 := hd
  obtain ⟨e,he,hmetric,horient⟩ :=
    the_original_perturbed_ends_have_their_actual_signed_physical_frame S hGeom side p ht hp
  refine ⟨hread, e, he, hmetric, horient, ?_, ?_⟩
  · rw [he 0]
    exact hread (endFrame 0)
  · intro i
    rw [he i.succ]
    exact hread (endFrame i.succ)

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameReadsThePhysicalHeightExactly
