import KnotHolonomy.ContractRevision20261020.PositiveWeightExactTailDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeSmoothLeibniz

/-!
Conjugation of the original native covariant action for every admitted phi.
The original rough background and the original smooth-core variation stay
fixed.  In each exact end, the correction is precisely the constant signed
rate acting on the original time component, with no chosen auxiliary weight.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

theorem regularEndRescaling_logarithmicDerivative
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (X : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q X =
      (phi q)⁻¹ * mvfderiv (𝓡 4) phi q X := by
  have hphi := (h.1.1 q).mdifferentiableAt (by simp)
  have hlog := Real.hasDerivAt_log ((h.1.2.1 q).1.ne')
  change mvfderiv (𝓡 4) (Real.log ∘ phi) q X = _
  rw [mvfderiv_comp q hlog.differentiableAt.mdifferentiableAt hphi]
  change mvfderiv 𝓘(ℝ, ℝ) Real.log (phi q) (mvfderiv (𝓡 4) phi q X) = _
  rw [mvfderiv_eq_fderiv, hlog.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 4) phi q X * (phi q)⁻¹ = _
  exact mul_comm _ _

variable (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Exact pointwise conjugation of the actual first jet and commutator.
The background a is not differentiated or replaced. -/
theorem nativeCovariantAction_conjugated
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    (phi q)⁻¹ • ASDLinearization.covariantAction E J g Aref Dref a
      (fun r => phi r • b r) q X Y s =
      ASDLinearization.covariantAction E J g Aref Dref a b q X Y s +
        mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q X •
          ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  rw [nativeCovariantAction_smul_of_smoothTensor E J g Aref Dref a b hb phi q X Y s
    ((h.1.1 q).mdifferentiableAt (by simp)), smul_add, smul_smul,
    inv_mul_cancel₀ ((h.1.2.1 q).1.ne'), one_smul, smul_smul,
    regularEndRescaling_logarithmicDerivative E atlas h q X]

/-- The SAME native covariant expression has the exact constant end shift
for all original t > 1 points and all tangent directions. -/
theorem nativeCovariantAction_conjugated_end
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p)
    (Y : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp))
    (s : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    let q := ASDGeometry.endPoint G side p hp
    (phi q)⁻¹ • ASDLinearization.covariantAction E J g Aref Dref a
      (fun r => phi r • b r) q (ASDGeometry.endVector G side p hp u) Y s =
      ASDLinearization.covariantAction E J g Aref Dref a b q
        (ASDGeometry.endVector G side p hp u) Y s +
      (actualEndLogRate reducible delta side * u.2) •
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s := by
  have hc := nativeCovariantAction_conjugated E atlas J g Aref Dref a b hb h
    (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp u) Y s
  rw [regularEndRescaling_log_endVector G E atlas h side p ht hp u] at hc
  exact hc

/-- Conjugation commutes with the original inverse-metric trace and yields
the explicit zeroth-order native correction. -/
theorem nativeNegativeCodifferentialAction_conjugated
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    (phi q)⁻¹ • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a
      (fun r => phi r • b r) q s =
      ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s +
        (∑ i : Fin 4, ∑ j : Fin 4,
          ((CovariantSobolev.metricGram g q)⁻¹ i j) •
            (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
              (CovariantSobolev.tangentFrame q i) •
                ASDAdjoint.AdjointFiber.toEnd _
                  (b q ![CovariantSobolev.tangentFrame q j]) s)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  rw [nativeNegativeCodifferentialAction_smul_of_smoothTensor E J g Aref Dref a b hb phi q s
    ((h.1.1 q).mdifferentiableAt (by simp)), smul_add, smul_smul,
    inv_mul_cancel₀ ((h.1.2.1 q).1.ne'), one_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [regularEndRescaling_logarithmicDerivative E atlas h]
  congr 1
  ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
