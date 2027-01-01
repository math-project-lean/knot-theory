import KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
import KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorLeibniz
import KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation

/-!
SOURCE ONLY. The SAME logarithmic covector times the SAME actual adjoint
one-form. The product is a rank-two tensor in the original fiber, not a
new operator or a replacement carrier. Its ordinary and full-cover
smoothness are conclusions. The identity
  lambda tensor b = nabla(log(phi) b) - log(phi) nabla b
is used only for local/full-cover regularity. No global bound, Lp membership,
or decay of log(phi) is used: log(phi) has linear tails in general.
The separate multiplier module must use bounded jets of lambda itself.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
open KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
open ScalarNativeJets RegularWeightLogJetBounds ScalarAdjointTensorLeibniz

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

/-- No pointwise choice is made: this is the literal actual mixed product. -/
def actualWeightLogTensorProduct (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ASDAdjoint.CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeScalarAdjointTensorProduct S.bundle (actualWeightLogCovector S hphi) b

theorem actualWeightLogCovector_smooth :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    SmoothTensor ℝ (actualWeightLogCovector S hphi) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeCovariantTensor_smooth ℝ scalarBasis S.metricData.metric scalarConnection
    scalarConnection_contMDiff (scalarTensor (fun q => Real.log (phi q)))
    (scalarTensor_smooth _ (actualRegularWeight_log_contMDiff S hphi))

theorem actualWeightLogTensorProduct_smooth (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel b →
      SmoothTensor ASDAdjoint.AdjointModel (actualWeightLogTensorProduct S hphi b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hb
  exact nativeScalarAdjointTensorProduct_smooth S.bundle S.adjoint
    (actualWeightLogCovector S hphi) b (actualWeightLogCovector_smooth S hphi) hb

theorem actualWeightLogTensorProduct_apply (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (q : ASDGeometry.Complement S.completion)
    (v : Fin 2 → TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogTensorProduct S hphi b q v =
      ((phi q)⁻¹ * mvfderiv (𝓡 4) phi q (v 0)) • b q (fun _ => v 1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualWeightLogTensorProduct,nativeScalarAdjointTensorProduct_apply,
    actualWeightLogCovector_inverse_mul_mvfderiv]
  congr 1
  congr 1
  funext i
  fin_cases i
  rfl

private theorem scalarZeroProduct_eq (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    nativeScalarAdjointTensorProduct S.bundle (scalarTensor (fun q => Real.log (phi q))) b =
      (fun q => Real.log (phi q) • b q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeScalarAdjointTensorProduct_apply,scalarTensor_apply,
    ContinuousMultilinearMap.smul_apply]
  apply congrArg (fun w => Real.log (phi q) • b q w)
  funext i
  fin_cases i
  rfl

/-- The actual one-step Leibniz rule, with the original scalar connection,
adjoint connection and both original Levi-Civita slot corrections. -/
theorem actualWeightLogTensorProduct_eq_covariant_difference
    (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ hb : SmoothTensor ASDAdjoint.AdjointModel b,
    actualWeightLogTensorProduct S hphi b = fun q =>
      nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        (fun r => Real.log (phi r) • b r)
        (smoothTensor_smul ASDAdjoint.AdjointModel b hb _
          (actualRegularWeight_log_contMDiff S hphi)) q -
      Real.log (phi q) • nativeCovariantTensor ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val b hb q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hb
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have h := nativeScalarAdjointTensorProduct_covariantTensor_apply
    S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
    (scalarTensor (fun r => Real.log (phi r))) b
    (scalarTensor_smooth _ (actualRegularWeight_log_contMDiff S hphi)) hb
    q (v 0) (fun i : Fin 1 => v i.succ)
  have hv : Fin.cons (v 0) (fun i : Fin 1 => v i.succ) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have htail : (fun i : Fin 1 => v (Fin.natAdd 0 i).succ) =
      (fun i : Fin 1 => v i.succ) := by
    funext i
    fin_cases i
    rfl
  have hlambda :
      Fin.cons (v 0) (fun i : Fin 0 => v (Fin.castAdd 1 i).succ) =
      (fun i : Fin 1 => v (Fin.castAdd 1 i)) := by
    funext i
    fin_cases i
    rfl
  have hbarg : (fun i : Fin 1 => v i.succ) =
      (fun i : Fin 1 => v (Fin.natAdd 1 i)) := by
    funext i
    fin_cases i
    rfl
  simp only [scalarZeroProduct_eq S (phi := phi) b,htail,hv,hlambda,scalarTensor_apply] at h
  change _ = actualWeightLogCovector S hphi q (fun i => v (Fin.castAdd 1 i)) •
      b q (fun i => v i.succ) + Real.log (phi q) •
      nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b hb q v at h
  rw [hbarg] at h
  rw [actualWeightLogTensorProduct,nativeScalarAdjointTensorProduct_apply,
    ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.smul_apply]
  exact eq_sub_iff_add_eq.mpr h.symm

variable (hS : S.GeometryConditions)

include hS in
/-- Actual full-source regularity is proved using SAME log(phi) and SAME b.
No finite norm or global boundedness of log(phi) is required. -/
theorem actualWeightLogTensorProduct_orbifold
    (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ hb : SmoothTensor ASDAdjoint.AdjointModel b,
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 b →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
        (actualWeightLogTensorProduct S hphi b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hb hbOrb
  let c := fun q => Real.log (phi q)
  have hc := actualRegularWeight_log_contMDiff S hphi
  have hcOrb := positiveOrbifoldScalar_log S.bundle S.atlas phi hphi.2
  have hcb := smoothTensor_smul ASDAdjoint.AdjointModel b hb c hc
  have hcbOrb := nativeOrbifoldSmoothTensor_scalar S.bundle S.atlas 1 c b hcOrb hbOrb
  have hdbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b hb) := by
    intro s
    exact originalOrbifoldTensor_covariant_inChart S hS s 1 b hb (hbOrb s)
  have hdcbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val (fun q => c q • b q) hcb) := by
    intro s
    exact originalOrbifoldTensor_covariant_inChart S hS s 1 _ hcb (hcbOrb s)
  have hsub := nativeOrbifoldSmoothTensor_sub S.bundle S.atlas 2 _ _ hdcbOrb
    (nativeOrbifoldSmoothTensor_scalar S.bundle S.atlas 2 c _ hcOrb hdbOrb)
  rw [actualWeightLogTensorProduct_eq_covariant_difference S hphi b hb]
  exact hsub

#print axioms actualWeightLogCovector_smooth
#print axioms actualWeightLogTensorProduct_smooth
#print axioms actualWeightLogTensorProduct_apply
#print axioms actualWeightLogTensorProduct_eq_covariant_difference
#print axioms actualWeightLogTensorProduct_orbifold
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorRegularity
