import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows
universe u

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

set_option linter.unusedVariables false in
def ExpectedWholeB2520 : Prop :=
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
        let self := ASDClosedGraph.selfDualPart E S.metricData.metric (F + W)
        (∀ j z, read W eTime (eSpace j) z = action (grad j) z) ∧
        (∀ j k z, read W (eSpace j) (eSpace k) z = 0) ∧
        (∀ j z, read F eTime (eSpace j) z +
            (read F (complement j).1 (complement j).2 z + action (grad j) z) =
          (2 : ℝ) • read self eTime (eSpace j) z) ∧
        (P.CutoffConditions → 3 ≤ p.2.val →
          ∀ j z, read F eTime (eSpace j) z +
              (read F (complement j).1 (complement j).2 z +
                action ((2 * Real.pi ^ 2) •
                  ((V side).gradient (P.fixed side) (R.connection side p.2 ht)).val b (cone j)) z) =
            (2 : ℝ) • read self eTime (eSpace j) z)

open private oriented_orthonormal_hodge
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

theorem the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows :
    ExpectedWholeB2520.{u} := by
  intro K disk ν omega S P V hGeometry G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A R F W hLift side p ht hp q Kb b cone eTime eSpace read action grad complement self
  have hRows :=
    OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows.the_original_perturbed_end_self_dual_equation_reads_its_actual_signed_rows
      S P V hGeometry A R F W hLift side p ht hp
  have hMixed (j : Fin 3) (z : E.Fiber q) :
      read W eTime (eSpace j) z = action (grad j) z := hRows.1 j z
  have hSpatial (j k : Fin 3) (z : E.Fiber q) :
      read W (eSpace j) (eSpace k) z = 0 := hRows.2.1 j k z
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
      C q ![eTime,eSpace j] + C q ![(complement j).1,(complement j).2] =
        (2 : ℝ) • self q ![eTime,eSpace j] := by
    have hEval :
        self q ![axis 0,axis j.succ] = (1 / 2 : ℝ) •
          (C q ![axis 0,axis j.succ] +
            ASDGeometry.hodgeAt G S.metricData.metric q (C q) ![axis 0,axis j.succ]) := rfl
    rw [hStar j, hFrameTime, hFrameSpatial, hFrameSpatial, hFrameSpatial] at hEval
    rw [hEval, smul_smul]
    norm_num [complement]
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  let frame := if side then E.outer else E.inner
  letI : frame.IsLinear ℂ := by cases side <;> dsimp [frame] <;> infer_instance
  letI : MemTrivializationAtlas frame := by cases side <;> dsimp [frame] <;> infer_instance
  have hBase : q.val ∈ frame.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  let coeff := frame.continuousLinearEquivAt ℂ q.val hBase
  let readCoefficients (z : E.Fiber q) :=
    (coeff.toContinuousLinearMap.restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℝ (E.Fiber q) z).comp
        (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)))
  have hReadLinear (H : ASDClosedGraph.TwoForm E) (v w : TangentSpace (𝓡 4) q)
      (z : E.Fiber q) : read H v w z = readCoefficients z (H q ![v,w]) := by
    change _ = coeff (ASDAdjoint.AdjointFiber.toEnd _ (H q ![v,w]) z)
    rw [Trivialization.continuousLinearEquivAt_apply]
    cases side <;> rfl
  have hReadAdd (v w : TangentSpace (𝓡 4) q) (z : E.Fiber q) :
      read C v w z = read F v w z + read W v w z := by
    simp only [hReadLinear]
    change readCoefficients z (F q ![v,w] + W q ![v,w]) = _
    exact map_add _ _ _
  have hResidual (j : Fin 3) (z : E.Fiber q) :
      read F eTime (eSpace j) z +
          (read F (complement j).1 (complement j).2 z + action (grad j) z) =
        (2 : ℝ) • read self eTime (eSpace j) z := by
    have hSum :
        read C eTime (eSpace j) z + read C (complement j).1 (complement j).2 z =
          (2 : ℝ) • read self eTime (eSpace j) z := by
      rw [hReadLinear C eTime (eSpace j), hReadLinear C (complement j).1 (complement j).2,
        hReadLinear self eTime (eSpace j), ← map_add, ← map_smul]
      exact congrArg (readCoefficients z) (hCycle j)
    rw [hReadAdd, hReadAdd, hMixed, show
      read W (complement j).1 (complement j).2 z = 0 from
        hSpatial (coneHodgeFirst j) (coneHodgeSecond j) z, add_zero] at hSum
    calc
      read F eTime (eSpace j) z +
          (read F (complement j).1 (complement j).2 z + action (grad j) z) =
        (read F eTime (eSpace j) z + action (grad j) z) +
          read F (complement j).1 (complement j).2 z := by abel
      _ = _ := hSum
  refine ⟨hMixed, hSpatial, hResidual, ?_⟩
  intro hCut hTail j z
  have hBump : P.bump side p.2.val = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => (not_lt_of_ge hTail) ((hCut.bump_support side h).2))
  have hGradTail : grad j = (2 * Real.pi ^ 2) •
      ((V side).gradient (P.fixed side) (R.connection side p.2 ht)).val b (cone j) := by
    unfold grad CobordismPerturbations.Data.normalizedGradient
    rw [hCut.cutoff_one side p.2.val hTail, hBump, one_smul, zero_smul, smul_zero, add_zero]
  rw [← hGradTail]
  exact hResidual j z

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows
