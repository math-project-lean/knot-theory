import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualCombinedTailCancellation
universe u

open private boundary_inclusion_derivative_is_invertible
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private end_unitary_read
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers
open private oriented_orthonormal_hodge
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

private def tail_matrix_action (B : Matrix2) (z : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2, B i j * z j)

private theorem tail_matrix_action_add (B C : Matrix2) (z : SU2Model) :
    tail_matrix_action (B + C) z = tail_matrix_action B z + tail_matrix_action C z := by
  apply WithLp.ofLp_injective 2
  funext i
  change (∑ j : Fin 2, (B i j + C i j) * z j) =
    (∑ j : Fin 2, B i j * z j) + ∑ j : Fin 2, C i j * z j
  simp only [add_mul, Finset.sum_add_distrib]

private theorem tail_matrix_action_zero (z : SU2Model) :
    tail_matrix_action 0 z = 0 := by
  apply WithLp.ofLp_injective 2
  funext i
  change (∑ j : Fin 2, (0 : ℂ) * z j) = 0
  simp

/-- Six cyclic pair values determine the alternating form in the same frame. -/
private theorem zero_of_cyclic_pair_values {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : Model 4 ≃L[ℝ] X) (T : X [⋀^Fin 2]→L[ℝ] Y)
    (h : ∀ l : Fin 6,
      T ![e (EuclideanSpace.single (ASDGeometry.pairFirst l) 1),
        e (EuclideanSpace.single (ASDGeometry.pairSecond l) 1)] = 0) :
    T = 0 := by
  let a (i : Fin 4) := e (EuclideanSpace.single i 1)
  have hReverse (x y : X) (hx : T ![x,y] = 0) : T ![y,x] = 0 := by
    have p := T.toAlternatingMap.map_swap (![x,y] : Fin 2 → X) (i := 0) (j := 1) (by decide)
    have hSwap : (![x,y] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![y,x] := by
      funext i
      fin_cases i <;> rfl
    rw [hSwap] at p
    change T ![y,x] = -T ![x,y] at p
    simpa only [hx, neg_zero] using p
  have hAll (i j : Fin 4) (hij : i ≠ j) : T ![a i,a j] = 0 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact h 0
      | exact h 1
      | exact h 2
      | exact h 3
      | exact h 4
      | exact h 5
      | apply hReverse
        first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
  have hB (i : Fin 4) : B i = a i := by
    simp [B, a, EuclideanSpace.basisFun_apply]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Module.Basis.ext_alternating B
  intro v hinj
  change T (fun i => B (v i)) = 0
  simp_rw [hB]
  have hv : (fun i : Fin 2 => a (v i)) = ![a (v 0),a (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact hAll _ _ (hinj.ne (by decide : (0 : Fin 2) ≠ 1))

theorem the_original_perturbed_reference_has_its_actual_combined_tail_cancellation :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions → P.CutoffConditions →
    (∀ (side : Bool)
      (b : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
      (i : Fin 3),
      let Kb := ASDGeometry.endKnot (K := K) side
      let e := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b
      (2 * Real.pi ^ 2) • ((V side).gradient (P.fixed side) (S.boundary side)).val b (e i) +
        KnotHolonomy.Dots.Development.ManifoldConnections.complementCurvature
          Kb (S.boundary side).val b
          (e (KnotHolonomy.Dots.Development.SphereIntegration.coneHodgeFirst i))
          (e (KnotHolonomy.Dots.Development.SphereIntegration.coneHodgeSecond i)) = 0) →
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F0 W0 : ASDClosedGraph.TwoForm E)
      (R0 : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F0 →
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      CobordismPerturbations.LiftRepresents S P V S.reference.val.val R0 W0 →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 3 ≤ p.2.val →
        ∀ (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          ASDClosedGraph.selfDualPart E S.metricData.metric (F0 + W0)
            (ASDGeometry.endPoint G side p hp) = 0 := by
  intro K disk ν omega S P V hGeom hCut hStationary G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F0 W0 R0 hF0 hRestriction hLift side p hTail hp
  have ht : 1 < p.2.val := by linarith
  obtain ⟨Fref, _, hUnique, hCartan⟩ :=
    OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature.the_original_perturbed_reference_has_its_actual_spatial_end_curvature
      S hGeom
  have hRef : F0 = Fref := hUnique F0 hF0
  subst F0
  let q := ASDGeometry.endPoint G side p hp
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let eb := patchedConeFrame Kb (ν : ℝ) 1 b
  let incl : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3 := Subtype.val
  let I := mfderiv (𝓡 3) (𝓡 3) incl b
  let time : TangentSpace Completion.ambientEndModel p := (0, ASDGeometry.endTimeSign side)
  let spatial (i : Fin 3) : TangentSpace Completion.ambientEndModel p := (I (eb i), 0)
  let ds := ASDGeometry.endSpatialVector G side p hp
  let dt := ASDGeometry.signedEndVelocity (p := p) side
  let push := ASDGeometry.endVector G side p hp
  let C := Fref + W0
  obtain ⟨e, hFrame, hGram, hOr⟩ :=
    OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hGeom side p ht hp
  let a (i : Fin 4) := e (EuclideanSpace.single i 1)
  have hFrameTime : a 0 = push time := hFrame 0
  have hFrameSpatial (i : Fin 3) : a i.succ = push (spatial i) := hFrame i.succ
  have hDsTime : ds time = 0 := map_zero I.inverse
  have hDsSpatial (i : Fin 3) : ds (spatial i) = eb i :=
    (boundary_inclusion_derivative_is_invertible b).inverse_apply_self (eb i)
  have hDtTime : dt time = 1 := by
    cases side <;> norm_num [dt, time, ASDGeometry.signedEndVelocity, ASDGeometry.endTimeSign]
  have hDtSpatial (i : Fin 3) : dt (spatial i) = 0 := mul_zero _
  let curv := complementCurvature Kb (S.boundary side).val b
  let grad (x : TangentSpace (𝓡 3) b) :=
    P.normalizedGradient ν V side p.2.val (R0.connection side p.2 ht) b x
  have hBump : P.bump side p.2.val = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => (not_lt_of_ge hTail) ((hCut.bump_support side h).2))
  have hGrad (x : TangentSpace (𝓡 3) b) :
      grad x = (2 * Real.pi ^ 2) • ((V side).gradient (P.fixed side) (S.boundary side)).val b x := by
    unfold grad CobordismPerturbations.Data.normalizedGradient
    rw [hCut.cutoff_one side p.2.val hTail, hBump, hRestriction side p.2 ht,
      one_smul, zero_smul, smul_zero, add_zero]
  let sumMatrix (v w : TangentSpace Completion.ambientEndModel p) : Matrix2 :=
    curv (ds v) (ds w) + (dt v • grad (ds w) - dt w • grad (ds v))
  have hMixed (i : Fin 3) : sumMatrix time (spatial i) = grad (eb i) := by
    unfold sumMatrix
    rw [hDsTime, hDsSpatial, hDtTime, hDtSpatial]
    simp only [map_zero, zero_apply, one_smul, zero_smul, sub_zero, zero_add]
  have hSpatial (i j : Fin 3) : sumMatrix (spatial i) (spatial j) = curv (eb i) (eb j) := by
    unfold sumMatrix
    rw [hDsSpatial, hDsSpatial, hDtSpatial, hDtSpatial]
    simp only [zero_smul, sub_zero, add_zero]
  obtain ⟨U, hU⟩ := end_unitary_read E side p hp
  have hUAt (z : E.Fiber q) : ASDReference.endCoefficient E side q z = U z := hU z
  have hRead (v w : TangentSpace Completion.ambientEndModel p) (z : E.Fiber q) :
      U (ASDAdjoint.AdjointFiber.toEnd _ (C q ![push v,push w]) z) =
        tail_matrix_action (sumMatrix v w) (U z) := by
    have hF : U (ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![push v,push w]) z) =
        tail_matrix_action (curv (ds v) (ds w)) (U z) := by
      have h := hCartan side p ht hp v w z
      change ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![push v,push w]) z) =
        tail_matrix_action (curv (ds v) (ds w)) (ASDReference.endCoefficient E side q z) at h
      simpa only [hUAt] using h
    have hW : U (ASDAdjoint.AdjointFiber.toEnd _ (W0 q ![push v,push w]) z) =
        tail_matrix_action (dt v • grad (ds w) - dt w • grad (ds v)) (U z) := by
      have h := hLift.2 side p ht hp v w z
      change ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (W0 q ![push v,push w]) z) =
        tail_matrix_action (dt v • grad (ds w) - dt w • grad (ds v))
          (ASDReference.endCoefficient E side q z) at h
      simpa only [hUAt] using h
    change U (ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![push v,push w]) z +
      ASDAdjoint.AdjointFiber.toEnd _ (W0 q ![push v,push w]) z) =
      tail_matrix_action (sumMatrix v w) (U z)
    unfold sumMatrix
    rw [map_add, hF, hW, tail_matrix_action_add]
  have hCycle (i : Fin 3) :
      C q ![a 0,a i.succ] + C q ![a (coneHodgeFirst i).succ,a (coneHodgeSecond i).succ] = 0 := by
    rw [hFrameTime, hFrameSpatial, hFrameSpatial, hFrameSpatial]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _
      (C q ![push time,push (spatial i)] +
        C q ![push (spatial (coneHodgeFirst i)),push (spatial (coneHodgeSecond i))]) = 0
    apply ContinuousLinearMap.ext
    intro z
    apply U.injective
    change U (ASDAdjoint.AdjointFiber.toEnd _ (C q ![push time,push (spatial i)]) z +
      ASDAdjoint.AdjointFiber.toEnd _
        (C q ![push (spatial (coneHodgeFirst i)),push (spatial (coneHodgeSecond i))]) z) = U 0
    rw [map_add, map_zero, hRead, hRead, ← tail_matrix_action_add, hMixed, hSpatial, hGrad]
    have hZero :
        (2 * Real.pi ^ 2) • ((V side).gradient (P.fixed side) (S.boundary side)).val b (eb i) +
          curv (eb (coneHodgeFirst i)) (eb (coneHodgeSecond i)) = 0 := hStationary side b i
    rw [hZero, tail_matrix_action_zero]
  have hSix (l : Fin 6) :
      C q ![a (ASDGeometry.pairFirst l),a (ASDGeometry.pairSecond l)] +
        C q ![a (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
          a (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] = 0 := by
    fin_cases l
    · exact hCycle 0
    · exact hCycle 1
    · exact hCycle 2
    · exact (add_comm _ _).trans (hCycle 0)
    · exact (add_comm _ _).trans (hCycle 1)
    · exact (add_comm _ _).trans (hCycle 2)
  refine zero_of_cyclic_pair_values e (ASDClosedGraph.selfDualPart E S.metricData.metric C q) ?_
  intro l
  change (1 / 2 : ℝ) •
    (C q ![a (ASDGeometry.pairFirst l),a (ASDGeometry.pairSecond l)] +
      ASDGeometry.hodgeAt G S.metricData.metric q (C q)
        ![a (ASDGeometry.pairFirst l),a (ASDGeometry.pairSecond l)]) = 0
  have hHodge := oriented_orthonormal_hodge E S.metricData.metric C q e hGram hOr l
  change ASDGeometry.hodgeAt G S.metricData.metric q (C q)
      ![a (ASDGeometry.pairFirst l),a (ASDGeometry.pairSecond l)] =
    C q ![a (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
      a (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] at hHodge
  rw [hHodge, hSix, smul_zero]

#print axioms the_original_perturbed_reference_has_its_actual_combined_tail_cancellation

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualCombinedTailCancellation
