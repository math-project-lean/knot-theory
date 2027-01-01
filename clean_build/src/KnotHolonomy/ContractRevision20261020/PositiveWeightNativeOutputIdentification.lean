import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOperatorCoefficientBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeConjugation

/-!
The original scalar and self-dual representative conditions identify the
actual conjugated output tensors at the same point. Endomorphism equality is
converted to equality in the original adjoint fiber by its literal injection.
The same exterior form F controls the self-dual representative throughout.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- The original coefficient function is local in the tensor value. -/
theorem nativeOutputTensorCoefficient_congr_at {degree : ℕ}
    (a b : ASDAdjoint.CovariantTensor E degree) (q : ASDGeometry.Complement G)
    (hq : a q = b q) :
    KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q =
      KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q =
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) b q
  unfold CovariantWeakSobolev.weightedTensor
  rw [hq]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Exact recovery of the scalar tensor from the original native trace
condition, after conjugation by the same nonvanishing admitted phi. -/
theorem nativeConjugated_trace_output_unique
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (r0 : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
    (hr0 : ∀ s : E.Fiber q,
      ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s =
        ASDLinearization.negativeCodifferentialAction E J g Aref Dref a
          (fun r => phi r • b r) q s) :
    (phi q)⁻¹ • r0 q =
      nativeTensorTraceOutput E g (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv, ContinuousMultilinearMap.smul_apply]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  change ASDAdjoint.AdjointFiber.toEnd _
      ((phi q)⁻¹ • r0 q (fun i => Fin.elim0 i)) s = _
  rw [nativeAdjointToEnd_smul_apply, hr0]
  exact (nativeConjugatedFirstTensor_trace_represents E J g Aref Dref atlas a b hb h q s).symm

/-- Exact recovery of the same exterior form in the graph witness. -/
theorem nativeConjugated_exterior_output_unique
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (hF : ∀ (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s =
        ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q X Y s -
        ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q Y X s) :
    (phi q)⁻¹ • F q =
      nativeTensorExteriorOutput E (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.smul_apply]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  change ASDAdjoint.AdjointFiber.toEnd _ ((phi q)⁻¹ • F q ![v 0, v 1]) s = _
  rw [nativeAdjointToEnd_smul_apply, hF]
  exact (nativeConjugatedFirstTensor_exterior_represents E J g Aref Dref atlas
    a b hb h q (v 0) (v 1) s).symm

/-- The same F used to represent the exterior derivative also identifies the
original self-dual output, with no independently chosen second witness. -/
theorem nativeConjugated_selfDual_output_unique
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (r2 : ASDAdjoint.CovariantTensor E 2) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G)
    (hF : ∀ (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s =
        ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q X Y s -
        ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q Y X s)
    (hr2 : r2 q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) :
    (phi q)⁻¹ • r2 q =
      nativeTensorSelfDualOutput E g (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hExt := nativeConjugated_exterior_output_unique E J g Aref Dref atlas a b hb h F q hF
  have hs := congrFun (nativeSelfDualPart_scalar G g E (fun _ => (phi q)⁻¹) F) q
  calc
    (phi q)⁻¹ • r2 q =
        ((phi q)⁻¹ • ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap := by
      rw [hr2, ContinuousAlternatingMap.toContinuousMultilinearMap_smul]
    _ = (ASDClosedGraph.selfDualPart E g (fun x => (phi q)⁻¹ • F x) q).toContinuousMultilinearMap :=
      congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hs.symm
    _ = _ := by
      change ((1/2 : ℝ) • ((phi q)⁻¹ • F q +
        ASDGeometry.hodgeAt G g q ((phi q)⁻¹ • F q))).toContinuousMultilinearMap =
        ((1/2 : ℝ) •
          (nativeTensorExteriorOutput E (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q +
            ASDGeometry.hodgeAt G g q (nativeTensorExteriorOutput E
              (nativeConjugatedFirstTensor E J g Aref Dref a b hb phi) q))).toContinuousMultilinearMap
      rw [hExt]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
