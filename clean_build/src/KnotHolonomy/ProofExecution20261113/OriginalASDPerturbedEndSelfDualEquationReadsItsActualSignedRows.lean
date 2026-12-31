import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows
universe u

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

set_option linter.unusedVariables false in
def ExpectedWholeB2517 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : E.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A)
      (F W : ASDClosedGraph.TwoForm E),
      CobordismPerturbations.LiftRepresents S P V A R W →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let cone := patchedConeFrame Kb (ν : ℝ) 1 b
        let eTime := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
        let eSpace := fun j : Fin 3 =>
          ASDGeometry.endVector G side p hp
            (mfderiv (𝓡 3) (𝓡 3)
              (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b (cone j), 0)
        let read := fun (H : ASDClosedGraph.TwoForm E) (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) =>
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (H q ![v,w]) z)
        let action := fun (M : Matrix2) (z : E.Fiber q) =>
          WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * ASDReference.endCoefficient E side q z j)
        let grad := fun j : Fin 3 =>
          P.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b (cone j)
        let complement := fun j : Fin 3 => (eSpace (coneHodgeFirst j), eSpace (coneHodgeSecond j))
        (∀ j z, read W eTime (eSpace j) z = action (grad j) z) ∧
        (∀ j k z, read W (eSpace j) (eSpace k) z = 0) ∧
        (ASDClosedGraph.selfDualPart E S.metricData.metric (F + W) q = 0 →
          ∀ j z, read F eTime (eSpace j) z =
            -(read F (complement j).1 (complement j).2 z + action (grad j) z)) ∧
        (P.CutoffConditions → 3 ≤ p.2.val →
          ASDClosedGraph.selfDualPart E S.metricData.metric (F + W) q = 0 →
          ∀ j z, read F eTime (eSpace j) z =
            -(read F (complement j).1 (complement j).2 z +
              action ((2 * Real.pi ^ 2) •
                ((V side).gradient (P.fixed side) (R.connection side p.2 ht)).val b (cone j)) z))

open private oriented_orthonormal_hodge
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem end_boundary_inclusion_has_inverse {K : Representative}
    (b : KnotHolonomy.Family.KnotComplement.Complement K) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement K → UnitS3) b).IsInvertible := by
  let inc : KnotHolonomy.Family.KnotComplement.Complement K → UnitS3 := Subtype.val
  have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡 3) ∞ inc b :=
    IsImmersionAtOfComplement.of_opens (KnotHolonomy.Family.KnotComplement.complementOpen K) b
  let L : Model 3 →L[ℝ] Model 3 := mfderiv (𝓡 3) (𝓡 3) inc b
  have hInj : Function.Injective L.toLinearMap := hImm.mfderiv_injective (by simp)
  have hSurj := LinearMap.injective_iff_surjective.mp hInj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, rfl⟩

theorem the_original_perturbed_end_self_dual_equation_reads_its_actual_signed_rows :
    ExpectedWholeB2517.{u} := by
  intro K disk ν omega S P V hGeometry G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A R F W hLift side p ht hp q Kb b cone eTime eSpace read action grad complement
  let inc : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3 := Subtype.val
  let I := mfderiv (𝓡 3) (𝓡 3) inc b
  let time : TangentSpace Completion.ambientEndModel p := (0, ASDGeometry.endTimeSign side)
  let spatial (j : Fin 3) : TangentSpace Completion.ambientEndModel p := (I (cone j), 0)
  let push := ASDGeometry.endVector G side p hp
  let ds := ASDGeometry.endSpatialVector G side p hp
  let dt := ASDGeometry.signedEndVelocity (p := p) side
  have hDsSpatial (j : Fin 3) : ds (spatial j) = cone j :=
    (end_boundary_inclusion_has_inverse b).inverse_apply_self (cone j)
  have hDtTime : dt time = 1 := by
    cases side <;> norm_num [dt, time, ASDGeometry.signedEndVelocity, ASDGeometry.endTimeSign]
  have hDtSpatial (j : Fin 3) : dt (spatial j) = 0 := mul_zero _
  let sliceGradient (v : TangentSpace (𝓡 3) b) :=
    P.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b v
  have hReadLift (v w : TangentSpace Completion.ambientEndModel p) (z : E.Fiber q) :
      read W (push v) (push w) z =
        action (dt v • sliceGradient (ds w) - dt w • sliceGradient (ds v)) z :=
    hLift.2 side p ht hp v w z
  have hMixed (j : Fin 3) (z : E.Fiber q) :
      read W eTime (eSpace j) z = action (grad j) z := by
    change read W (push time) (push (spatial j)) z = _
    rw [hReadLift, hDtTime, hDtSpatial, hDsSpatial, one_smul, zero_smul, sub_zero]
  have hSpatial (j k : Fin 3) (z : E.Fiber q) :
      read W (eSpace j) (eSpace k) z = 0 := by
    change read W (push (spatial j)) (push (spatial k)) z = 0
    rw [hReadLift, hDtSpatial, hDtSpatial, zero_smul, zero_smul, sub_zero]
    apply WithLp.ofLp_injective 2
    funext i
    change (∑ l : Fin 2, (0 : ℂ) * ASDReference.endCoefficient E side q z l) = 0
    simp
  have hEquation (hSelf : ASDClosedGraph.selfDualPart E S.metricData.metric (F + W) q = 0)
      (j : Fin 3) (z : E.Fiber q) :
      read F eTime (eSpace j) z =
        -(read F (complement j).1 (complement j).2 z + action (grad j) z) := by
    obtain ⟨e, hFrame, hGram, hOrientation⟩ :=
      OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
        S hGeometry side p ht hp
    let axis (i : Fin 4) := e (EuclideanSpace.single i 1)
    have hFrameTime : axis 0 = eTime := hFrame 0
    have hFrameSpatial (j : Fin 3) : axis j.succ = eSpace j := hFrame j.succ
    let C := F + W
    have hStar (j : Fin 3) :
        ASDGeometry.hodgeAt G S.metricData.metric q (C q) ![axis 0,axis j.succ] =
          C q ![axis (coneHodgeFirst j).succ,axis (coneHodgeSecond j).succ] := by
      fin_cases j
      · exact oriented_orthonormal_hodge E S.metricData.metric C q e hGram hOrientation 0
      · exact oriented_orthonormal_hodge E S.metricData.metric C q e hGram hOrientation 1
      · exact oriented_orthonormal_hodge E S.metricData.metric C q e hGram hOrientation 2
    have hCycle (j : Fin 3) :
        C q ![eTime,eSpace j] + C q ![(complement j).1,(complement j).2] = 0 := by
      have hEval := congrArg (fun H : _ => H ![axis 0,axis j.succ]) hSelf
      change (1 / 2 : ℝ) •
        (C q ![axis 0,axis j.succ] +
          ASDGeometry.hodgeAt G S.metricData.metric q (C q) ![axis 0,axis j.succ]) = 0 at hEval
      rw [hStar j, hFrameTime, hFrameSpatial, hFrameSpatial, hFrameSpatial] at hEval
      exact (smul_eq_zero.mp hEval).resolve_left (by norm_num)
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    let frame := if side then E.outer else E.inner
    letI : frame.IsLinear ℂ := by cases side <;> dsimp [frame] <;> infer_instance
    letI : MemTrivializationAtlas frame := by cases side <;> dsimp [frame] <;> infer_instance
    have hBase : q.val ∈ frame.baseSet := by
      cases side
      · exact E.inner_end ⟨pe, rfl⟩
      · exact E.outer_end ⟨pe, rfl⟩
    let coeff := frame.continuousLinearEquivAt ℂ q.val hBase
    have hCoeff (z : E.Fiber q) : ASDReference.endCoefficient E side q z = coeff z := by
      change _ = frame.continuousLinearEquivAt ℂ q.val hBase z
      rw [Trivialization.continuousLinearEquivAt_apply]
      cases side <;> rfl
    have hReadAdd (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) :
        read C v w z = read F v w z + read W v w z := by
      change ASDReference.endCoefficient E side q
          (ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) z +
            ASDAdjoint.AdjointFiber.toEnd _ (W q ![v,w]) z) =
        ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) z) +
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (W q ![v,w]) z)
      simp only [hCoeff, map_add]
    have hReadCycle := congrArg
      (fun f => ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ f z))
      (hCycle j)
    change ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (C q ![eTime,eSpace j]) z +
          ASDAdjoint.AdjointFiber.toEnd _ (C q ![(complement j).1,(complement j).2]) z) =
      ASDReference.endCoefficient E side q 0 at hReadCycle
    simp only [hCoeff, map_add, map_zero] at hReadCycle
    have hSum : read C eTime (eSpace j) z + read C (complement j).1 (complement j).2 z = 0 := by
      simpa only [read, hCoeff] using hReadCycle
    rw [hReadAdd, hReadAdd, hMixed, show
      read W (complement j).1 (complement j).2 z = 0 from
        hSpatial (coneHodgeFirst j) (coneHodgeSecond j) z, add_zero] at hSum
    apply (eq_neg_iff_add_eq_zero).mpr
    calc
      read F eTime (eSpace j) z +
          (read F (complement j).1 (complement j).2 z + action (grad j) z) =
        (read F eTime (eSpace j) z + action (grad j) z) +
          read F (complement j).1 (complement j).2 z := by abel
      _ = 0 := hSum
  refine ⟨hMixed, hSpatial, hEquation, ?_⟩
  intro hCut hTail hSelf j z
  have hBump : P.bump side p.2.val = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => (not_lt_of_ge hTail) ((hCut.bump_support side h).2))
  have hGradTail : grad j = (2 * Real.pi ^ 2) •
      ((V side).gradient (P.fixed side) (R.connection side p.2 ht)).val b (cone j) := by
    unfold grad CobordismPerturbations.Data.normalizedGradient
    rw [hCut.cutoff_one side p.2.val hTail, hBump, one_smul, zero_smul, smul_zero, add_zero]
  rw [← hGradTail]
  exact hEquation hSelf j z

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows
