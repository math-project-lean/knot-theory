import KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The SAME lower target is mapped isometrically to the genuine scalar plus
self-dual order-zero target closure. This is only the Fin(1) packaging of
its literal two L2 coefficients. The original Raw S and its order are not
changed. No unrestricted rank-two target, maximal domain, or unproved
pointwise self-duality is substituted for the genuine target closure.

This supplies exact original H0 components and their canonical physical
representatives. The actual chart transpose-flux caller must still use
the genuine self-dual constraint and all density/lower-order terms.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetZeroOrder
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure

private def singletonJetIsometry {E : Fin 1 → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] :
    E 0 →ₗᵢ[ℝ] PiLp 2 E where
  toFun a := PiLp.single 2 0 a
  map_add' a b := PiLp.single_add 2 0
  map_smul' c a := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := by omega
    subst j
    simp only [PiLp.single_eq_same, PiLp.smul_apply, RingHom.id_apply]
  norm_map' a := PiLp.norm_single 2 E 0 a

private theorem singletonJetIsometry_apply_zero {E : Fin 1 → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] (a : E 0) :
    (singletonJetIsometry a) 0 = a :=
  PiLp.single_eq_same 2 0 a

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev actualZeroCoefficientL2 (p : ℕ) :=
  Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
    (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    p 0) 2 S.measure

/-- Insert the exact L2 class as the only jet; this is an isometry. -/
def actualZeroJetLift (p : ℕ) :
    actualZeroCoefficientL2 S p →ₗᵢ[ℝ]
      KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure p 0 :=
  singletonJetIsometry (E := fun j : Fin 1 =>
    Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
      (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      p j.val) 2 S.measure)

@[simp] theorem actualZeroJetLift_zero (p : ℕ) (a : actualZeroCoefficientL2 S p) :
    actualZeroJetLift S p a 0 = a :=
  singletonJetIsometry_apply_zero (E := fun j : Fin 1 =>
    Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
      (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      p j.val) 2 S.measure) a

/-- The same original core tensor, with only its existing zero jet. -/
def actualZeroCoreRestriction (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨⟨b.val.val, b.val.property.1, ?_⟩, b.property⟩
  intro j
  have hj : j = (0 : Fin 1) := by omega
  subst j
  exact b.val.property.2 0

theorem actualZeroCoreRestriction_jet (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (actualZeroCoreRestriction S p k b) =
      actualZeroJetLift S p
        (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k b 0) := by
  apply PiLp.ext
  intro j
  have hj : j = (0 : Fin 1) := by omega
  subst j
  rw [actualZeroJetLift_zero]
  rfl

abbrev actualGenuineZeroTarget :=
  revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1

/-- Same coefficient pair, packaged as the two one-coordinate jet arrays. -/
def actualTargetZeroJetLift : actualTargetZeroJetAmbient S →ₗᵢ[ℝ]
    KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace S.measure 1 :=
  (actualZeroJetLift S 0).withLpProdMap 2 (actualZeroJetLift S 2)

theorem actualTargetZeroJetLift_high_mem (y : actualGraphTarget S) :
    actualTargetZeroJetLift S (actualTargetZeroJetReadout S y) ∈
      actualGenuineZeroTarget S := by
  have hc : IsClosed {y : actualGraphTarget S |
      actualTargetZeroJetLift S (actualTargetZeroJetReadout S y) ∈
        actualGenuineZeroTarget S} :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1).preimage
        ((actualTargetZeroJetLift S).continuous.comp (actualTargetZeroJetReadout S).continuous)
  apply closure_minimal ?_ hc ((actualGenuineTargetCore_dense S) y)
  rintro _ ⟨c, rfl⟩
  obtain ⟨b0,b2,F,hcval,hF⟩ := c.property
  apply subset_closure
  refine ⟨actualZeroCoreRestriction S 0 (S.order-1) b0,
    actualZeroCoreRestriction S 2 (S.order-1) b2, F, ?_, ?_⟩
  · change actualTargetZeroJetLift S (WithLp.toLp 2 (c.val.ofLp.1 0,c.val.ofLp.2 0)) = _
    rw [hcval]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (actualZeroCoreRestriction_jet S 0 (S.order-1) b0).symm
      (actualZeroCoreRestriction_jet S 2 (S.order-1) b2).symm
  · intro q
    exact hF q

theorem actualTargetZeroJetLift_lower_mem (y : actualAuxiliaryTarget S) :
    actualTargetZeroJetLift S y.val ∈ actualGenuineZeroTarget S := by
  have hc : IsClosed {v : actualTargetZeroJetAmbient S |
      actualTargetZeroJetLift S v ∈ actualGenuineZeroTarget S} :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1).preimage (actualTargetZeroJetLift S).continuous
  apply closure_minimal ?_ hc y.property
  rintro _ ⟨z, rfl⟩
  exact actualTargetZeroJetLift_high_mem S z

/-- An isometric inclusion into the genuine order-zero target. No claim
that every order-zero target is approximable by the original high core. -/
def actualLowerToGenuineZeroTarget :
    actualAuxiliaryTarget S →ₗᵢ[ℝ] actualGenuineZeroTarget S where
  toFun y := ⟨actualTargetZeroJetLift S y.val, actualTargetZeroJetLift_lower_mem S y⟩
  map_add' y z := by apply Subtype.ext; exact (actualTargetZeroJetLift S).map_add y.val z.val
  map_smul' c y := by apply Subtype.ext; exact (actualTargetZeroJetLift S).map_smul c y.val
  norm_map' y := (actualTargetZeroJetLift S).norm_map y.val

@[simp] theorem actualLowerToGenuineZeroTarget_components (y : actualAuxiliaryTarget S) :
    (actualLowerToGenuineZeroTarget S y).val.ofLp.1 0 = y.val.ofLp.1 ∧
      (actualLowerToGenuineZeroTarget S y).val.ofLp.2 0 = y.val.ofLp.2 := by
  constructor <;> exact actualZeroJetLift_zero S _ _

/-- Original scalar H0 component; its zero Lp class is unchanged. -/
def actualLowerTargetScalarH0 (y : actualAuxiliaryTarget S) :
    OriginalTensorSobolevModule S 0 0 := by
  let z := actualLowerToGenuineZeroTarget S y
  refine ⟨z.val.ofLp.1, ?_⟩
  have hc : IsClosed {w : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace
      S.measure 1 | w.ofLp.1 ∈
        revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 0} :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 0).preimage (by fun_prop)
  apply closure_minimal ?_ hc z.property
  rintro w ⟨b0,b2,F,rfl,hF⟩
  exact (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 0 b0).property

/-- Original rank-two H0 component; the genuine-target witness is retained
by actualLowerToGenuineZeroTarget, not replaced with unrestricted tensors. -/
def actualLowerTargetTwoH0 (y : actualAuxiliaryTarget S) :
    OriginalTensorSobolevModule S 2 0 := by
  let z := actualLowerToGenuineZeroTarget S y
  refine ⟨z.val.ofLp.2, ?_⟩
  have hc : IsClosed {w : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace
      S.measure 1 | w.ofLp.2 ∈
        revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 2 0} :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 0).preimage (by fun_prop)
  apply closure_minimal ?_ hc z.property
  rintro w ⟨b0,b2,F,rfl,hF⟩
  exact (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 0 b2).property

theorem actualLowerTargetH0_zeroJets (y : actualAuxiliaryTarget S) :
    (actualLowerTargetScalarH0 S y).val 0 = y.val.ofLp.1 ∧
      (actualLowerTargetTwoH0 S y).val 0 = y.val.ofLp.2 :=
  actualLowerToGenuineZeroTarget_components S y

variable (hS : S.GeometryConditions)

/-- SAME canonical physical representatives of the two literal L2
classes. Their pointwise coefficient equalities are supplied, not assumed. -/
theorem actualLowerTarget_canonical_zero_coefficients (y : actualAuxiliaryTarget S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint hS.volume 0 0
        (actualLowerTargetScalarH0 S y)).val 0) = y.val.ofLp.1 ∧
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 0
        (actualLowerTargetTwoH0 S y)).val 0) = y.val.ofLp.2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  constructor
  · exact (originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 0 0
      (actualLowerTargetScalarH0 S y) 0).trans
        (congrArg (fun a : actualZeroCoefficientL2 S 0 =>
          (a : ASDGeometry.Complement S.completion → _))
          (actualLowerTargetH0_zeroJets S y).1)
  · exact (originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 0
      (actualLowerTargetTwoH0 S y) 0).trans
        (congrArg (fun a : actualZeroCoefficientL2 S 2 =>
          (a : ASDGeometry.Complement S.completion → _))
          (actualLowerTargetH0_zeroJets S y).2)

#print axioms actualZeroJetLift
#print axioms actualZeroCoreRestriction_jet
#print axioms actualTargetZeroJetLift_high_mem
#print axioms actualTargetZeroJetLift_lower_mem
#print axioms actualLowerToGenuineZeroTarget
#print axioms actualLowerTargetH0_zeroJets
#print axioms actualLowerTarget_canonical_zero_coefficients
end KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetZeroOrder
end
