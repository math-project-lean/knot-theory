import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows

/-! The actual admitted Regular weight enters the SAME physical end
operator by its exact constant tail rate. The original physical variation
is phi times the core BEFORE differentiation. Its conjugated tensor is
the already verified reference derivative + actual background bracket +
the same logarithmic correction. Both ends, the full scalar input and
every admitted profile remain literal. SOURCE_ONLY until a matching
kernel-on receipt exists; no Fredholm or index conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualVariationRegularEndEquation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndAdjointFrame NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis PositiveWeightSupply
open NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorReadout ActualPhysicalTransposeJetMatrix
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationNativeGraph ActualVariationPhysicalRows

private theorem finFourCases_const_eq {V : Type*} (v w : V) :
    (Fin.cases v (fun _ : Fin 3 => w) : Fin 4 → V) = ![v,w,w,w] := by
  funext i
  fin_cases i <;> rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hphi in
/-- The actual logarithmic derivative is -delta in the original outward
time slot and zero in the original spatial slots, for this SAME profile. -/
theorem actualRegularLogDerivative_productFrame
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (i : Fin 4) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    mvfderiv (𝓡 4) (fun q => Real.log (S.weight q))
      (nativeProductEndPoint S.completion side p)
      (actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp i) =
        Fin.cases (-delta side) (fun _ => 0) i := by
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  change mvfderiv (𝓡 4) (fun q => Real.log (S.weight q))
    (ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp)
    (ASDGeometry.endVector S.completion side (p.1.val,p.2) hp
      (actualProductEndSourceFrame S.completion nu z0 side (p.1.val,p.2) hp i)) = _
  rw [regularEndRescaling_log_endVector S.completion S.bundle S.atlas hphi
    side (p.1.val,p.2) ht hp]
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [actualProductEndSourceFrame,actualEndLogRate]

include hphi in
theorem actualRegularLogTensor_jet_array
    (b : CovariantTensor S.bundle 1)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (i j : Fin 4) :
    actualEndTensorJetArray S (nativeLogTensor S.bundle S.weight b) z0 side p i j =
      Fin.cases (-delta side • actualEndTensorComponent S b z0 side (fun _ => j) p)
        (fun _ => 0) i := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hr : actualEndTensorComponent S b z0 side (fun _ => j) p = H (b q ![e j]) := by
    change H (b q (fun _ => e j)) = H (b q ![e j])
    apply congrArg H
    apply congrArg (b q)
    funext l
    fin_cases l <;> rfl
  rw [actualEndTensorJetArray_apply,nativeLogTensor_apply,map_smul,
    actualRegularLogDerivative_productFrame S hphi z0 side p ht i]
  change (Fin.cases (-delta side) (fun _ : Fin 3 => 0) i : ℝ) • H (b q ![e j]) = _
  rw [← hr]
  refine Fin.cases ?_ (fun r => ?_) i <;> simp only [Fin.cases_zero,Fin.cases_succ,zero_smul]

include hS hphi in
/-- The exact logarithmic correction of the full original signed field.
No spatial or scalar component is removed. -/
theorem actualRegularLogTensor_physical_rows (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S (nativeLogTensor S.bundle S.weight b.val.val) z0 side p =
      (-delta side) • actualCoreVariationReadout S k b z0 side p := by
  rw [actualEndTensorPhysicalRows_jet_matrix S hS _ z0 side p ht]
  apply PiLp.ext
  intro j
  simp only [PiLp.smul_apply,actualCoreVariationReadout_coordinate]
  fin_cases j <;>
    simp [actualProductPositiveJetRows,actualRegularLogTensor_jet_array S hphi b.val.val z0 side p ht,
      actualVariationSign,finFourCases_const_eq,smul_smul,mul_comm] <;>
    cases side <;> simp

include hS hphi in
/-- Literal equality for the SAME actual conjugated output. The background
is unchanged, and the only profile contribution on the actual end is
the prescribed rate. The weak-time and minimal-graph facts are supplied
by ActualVariationWeakTime for this very core, without extra premises. -/
theorem actualRegularCore_physical_end_equation (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) z0 side p =
      actualCoreVariationTimeReadout S hS k b z0 side p +
        (if side then (1 : ℝ) else -1) • actualVariationHessianReadout S hS k b z0 side p +
        actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side p +
        (-delta side) • actualCoreVariationReadout S (k+1) b z0 side p := by
  have hT : nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight =
      (originalCoreCovariantDerivative S hS 1 k b).val.val +
        nativeMixedCommutatorTensor S.bundle a b.val.val + nativeLogTensor S.bundle S.weight b.val.val := by
    rfl
  rw [hT,actualEndTensorPhysicalRows_add S hS _ _ z0 side p ht,
    actualEndTensorPhysicalRows_add S hS _ _ z0 side p ht,
    actualCoreVariationPhysicalRows_eq_time_hessian S hS k b z0 side p ht,
    actualRegularLogTensor_physical_rows S hS hphi (k+1) b z0 side p ht]

include hS hphi in
/-- The boundary shift is exactly sigma*delta, so the previously proved
two-sign full-graph gap applies to the SAME end equation. -/
theorem actualRegularCore_physical_shifted_end_equation (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) z0 side p -
      actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side p =
      actualCoreVariationTimeReadout S hS k b z0 side p +
        (if side then (1 : ℝ) else -1) •
          (actualVariationHessianReadout S hS k b z0 side p -
            ((if side then (1 : ℝ) else -1) * delta side) •
              actualCoreVariationReadout S (k+1) b z0 side p) := by
  rw [actualRegularCore_physical_end_equation S hS hphi k b a z0 side p ht]
  cases side <;> simp [smul_sub,neg_smul,sub_eq_add_neg] <;> abel

#print axioms actualRegularLogDerivative_productFrame
#print axioms actualRegularLogTensor_jet_array
#print axioms actualRegularLogTensor_physical_rows
#print axioms actualRegularCore_physical_end_equation
#print axioms actualRegularCore_physical_shifted_end_equation
end KnotHolonomy.ContractRevision20261030.ActualVariationRegularEndEquation
end
