import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead

/-- Every actual affine ordinary rank-one component is the same anchored Hom
read followed by the original twelve-coordinate permutation. The tangent is
the genuine derivative of the very same inverse affine chart. -/
theorem same_original_affine_rank_one_read_is_its_actual_twelve_hom_read
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (hcolor : Module.finrank ℝ ASDAdjoint.AdjointModel = 3)
      (a : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4)
      (T : ASDAdjoint.CovariantTensor E 1) (x : Model 4),
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    coord x ∈ c.target →
    ∀ r : Fin 3 × Fin 4,
      (affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel a T (coord x))).ofLp r =
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
          ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt
            ℝ (qMap x) (T (qMap x)
              ![mfderiv (𝓡 4) (𝓡 4) qMap x
                (EuclideanSpace.single r.2 (1 : ℝ))]))
          (Fin.cast hcolor.symm r.1) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hcolor a L T x c coord qMap hx r
  let q := qMap x
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  let v := EuclideanSpace.basisFun (Fin 4) ℝ r.2
  have hq : q ∈ t.baseSet := by
    simpa only [q,qMap,t,c,TangentBundle.trivializationAt_baseSet,extChartAt_source]
      using c.map_target hx
  have hRead : t.continuousLinearMapAt ℝ q (mfderiv (𝓡 4) (𝓡 4) qMap x v) = L v :=
    actual_affine_chart_tangent_has_its_same_anchored_read a L x hx v
  have hDir : t.symmL ℝ q (L v) = mfderiv (𝓡 4) (𝓡 4) qMap x v := by
    exact (congrArg (t.symmL ℝ q) hRead).symm.trans
      (t.symmL_continuousLinearMapAt (R := ℝ) hq _)
  change (bodyHomRead
    ((anchoredHomRead ASDAdjoint.AdjointModel a T (coord x)).comp
      L.toContinuousLinearMap)).ofLp r = _
  rw [same_body_hom_read_has_the_original_literal_coordinates]
  change (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt
        ℝ q (T q (fun _ => t.symmL ℝ q (L v)))) (Fin.cast hcolor.symm r.1) = _
  apply congrArg (fun w : ASDAdjoint.Fiber E q =>
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt
        ℝ q w) (Fin.cast hcolor.symm r.1))
  apply congrArg (T q)
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  change t.symmL ℝ q (L v) =
    mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single r.2 (1 : ℝ))
  simpa only [v,EuclideanSpace.basisFun_apply] using hDir

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
