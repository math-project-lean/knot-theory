import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarSource
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialRealCompactGraphApproximation
import KnotHolonomy.Dots.Development.SingularAnalysis.OperatorFieldMultiplier

/-! Literal scalar and Clifford coefficient multiplication under the actual
arclength L2 transport.  These identities apply to arbitrary original L2 data;
the cutoff coefficients themselves are constructed from genuine compact
Spatial Schwartz functions, with their bounds and support proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

private theorem realScalarField_measurable {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : X → ℝ) (hs : AEStronglyMeasurable s mu) :
    AEStronglyMeasurable (fun x => s x • ContinuousLinearMap.id ℝ RealForm) mu :=
  (by fun_prop : Continuous (fun r : ℝ => r • ContinuousLinearMap.id ℝ RealForm)).comp_aestronglyMeasurable hs

private theorem realScalarField_bound {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : X → ℝ) (C : ℝ) (hb : ∀ᵐ x ∂mu, ‖s x‖ ≤ C) :
    ∀ᵐ x ∂mu, ‖s x • ContinuousLinearMap.id ℝ RealForm‖ ≤ C := by
  filter_upwards [hb] with x hx
  exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (s x))
    (fun y => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact le_rfl)).trans hx

/-- Actual real scalar multiplication on L2, bundled through the existing
pointwise bounded-operator construction. -/
def realScalarL2 {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : X → ℝ) (hs : AEStronglyMeasurable s mu)
    (C : ℝ) (hb : ∀ᵐ x ∂mu, ‖s x‖ ≤ C) :
    Lp RealForm 2 mu →L[ℝ] Lp RealForm 2 mu :=
  OperatorFieldMultiplier.clm mu (fun x => s x • ContinuousLinearMap.id ℝ RealForm)
    (realScalarField_measurable mu s hs) C (realScalarField_bound mu s C hb)

theorem realScalarL2_ae {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : X → ℝ) (hs : AEStronglyMeasurable s mu)
    (C : ℝ) (hb : ∀ᵐ x ∂mu, ‖s x‖ ≤ C) (U : Lp RealForm 2 mu) :
    realScalarL2 mu s hs C hb U =ᵐ[mu] fun x => s x • U x :=
  OperatorFieldMultiplier.clm_ae mu (fun x => s x • ContinuousLinearMap.id ℝ RealForm)
    (realScalarField_measurable mu s hs) C (realScalarField_bound mu s C hb) U

def spatialRealScalarProduct (phi : 𝓢(Spatial,ℝ)) : RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  realScalarL2 volume phi phi.continuous.aestronglyMeasurable ‖phi.toBoundedContinuousFunction‖
    (Eventually.of_forall phi.toBoundedContinuousFunction.norm_coe_le_norm)

theorem spatialRealScalarProduct_ae (phi : 𝓢(Spatial,ℝ)) (U : RealSpatialL2) :
    spatialRealScalarProduct phi U =ᵐ[volume] fun x => phi x • U x :=
  realScalarL2_ae volume phi phi.continuous.aestronglyMeasurable ‖phi.toBoundedContinuousFunction‖
    (Eventually.of_forall phi.toBoundedContinuousFunction.norm_coe_le_norm) U

def arclengthSourceScalarMultiplier (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  realScalarL2 (regularTubeSourceMeasure K R) (arclengthSourceScalar K c phi)
    (arclengthSourceScalar_contMDiff K c phi phi.smooth' hc ht).continuous.aestronglyMeasurable
    ‖phi.toBoundedContinuousFunction‖ (Eventually.of_forall (arclengthSourceScalar_norm_le K c phi))

theorem arclengthSourceScalarMultiplier_ae (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    arclengthSourceScalarMultiplier K c R phi hc ht U =ᵐ[regularTubeSourceMeasure K R]
      fun x => arclengthSourceScalar K c phi x • U x :=
  realScalarL2_ae (regularTubeSourceMeasure K R) (arclengthSourceScalar K c phi)
    (arclengthSourceScalar_contMDiff K c phi phi.smooth' hc ht).continuous.aestronglyMeasurable
    ‖phi.toBoundedContinuousFunction‖ (Eventually.of_forall (arclengthSourceScalar_norm_le K c phi)) U

theorem spatialRealRecoveryL2_complexify (U : RealSpatialL2) :
    spatialRealRecoveryL2 (complexifyRealL2 U) = U := by
  apply Lp.ext
  filter_upwards [spatialRealRecoveryL2_ae (complexifyRealL2 U), complexifyRealL2_ae U] with x hr hu
  rw [hr,hu,realRecovery_realEmbedding]

/-- Recovery commutes with multiplication by actual real cutoffs even for
arbitrary complex L2 data, so the double-cutoff output can be localized too. -/
theorem spatialRealRecoveryL2_real_product (phi : 𝓢(Spatial,ℝ)) (U : SpatialL2) :
    spatialRealRecoveryL2 (schwartzL2Product (realSchwartz phi) U) =
      spatialRealScalarProduct phi (spatialRealRecoveryL2 U) := by
  apply Lp.ext
  filter_upwards [spatialRealRecoveryL2_ae (schwartzL2Product (realSchwartz phi) U),
    realSchwartzL2Product_ae phi U, spatialRealScalarProduct_ae phi (spatialRealRecoveryL2 U),
    spatialRealRecoveryL2_ae U] with x hl hm hr hu
  rw [hl,hm,hr,hu]
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using! map_smul realRecovery (phi x) (U x)

private theorem arclengthPullback_ae_congr (K : Representative) (c : Circle) (R : ℝ)
    {F G : Source → RealForm} (h : F =ᵐ[regularTubeSourceMeasure K R] G) :
    (tubeArclengthSpatialRegion K c R).indicator (F ∘ (tubeArclengthSpatialChart K c).symm) =ᵐ[volume]
      (tubeArclengthSpatialRegion K c R).indicator (G ∘ (tubeArclengthSpatialChart K c).symm) := by
  apply (ae_eq_restrict_iff_indicator_ae_eq (tubeArclengthSpatialRegion_isOpen K c R).measurableSet).mp
  exact (tubeArclengthSpatialChart_measurePreserving K c R).quasiMeasurePreserving.ae_eq_comp h.restrict

/-- Exact multiplication transport for arbitrary whole-source L2 data. -/
theorem regularArclengthL2_scalar (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthL2 K c R (arclengthSourceScalarMultiplier K c R phi hc ht U) =
      spatialRealScalarProduct phi (regularArclengthL2 K c R U) := by
  have hm := arclengthPullback_ae_congr K c R (arclengthSourceScalarMultiplier_ae K c R phi hc ht U)
  apply Lp.ext
  filter_upwards [regularArclengthL2_ae K c R (arclengthSourceScalarMultiplier K c R phi hc ht U),
    spatialRealScalarProduct_ae phi (regularArclengthL2 K c R U), regularArclengthL2_ae K c R U,hm]
    with x hl hr hu hm
  rw [hl,hr,hu]
  by_cases hx : x ∈ tubeArclengthSpatialRegion K c R
  · simp only [regularArclengthFunction,indicator_of_mem hx,comp_apply] at hm ⊢
    rw [hm,arclengthSourceScalar_symm K c phi x (by
      rw [tubeArclengthSpatialChart_target]
      exact hx.1)]
  · simp only [regularArclengthFunction,indicator_of_notMem hx,smul_zero]

/-- Constant physical fiber operators commute with the actual source chart
pullback, including its zero extension. -/
theorem regularArclengthL2_const_operator (K : Representative) (c : Circle) (R : ℝ)
    (B : RealForm →L[ℝ] RealForm) (U : WholeRegularSourceL2 K R) :
    regularArclengthL2 K c R (B.compLpL 2 (regularTubeSourceMeasure K R) U) =
      B.compLpL 2 (volume : Measure Spatial) (regularArclengthL2 K c R U) := by
  have hm := arclengthPullback_ae_congr K c R (B.coeFn_compLpL U)
  apply Lp.ext
  filter_upwards [regularArclengthL2_ae K c R (B.compLpL 2 (regularTubeSourceMeasure K R) U),
    B.coeFn_compLpL (regularArclengthL2 K c R U), regularArclengthL2_ae K c R U,hm]
    with x hl hr hu hm
  rw [hl,hr,hu]
  by_cases hx : x ∈ tubeArclengthSpatialRegion K c R
  · simpa only [regularArclengthFunction,indicator_of_mem hx,comp_apply] using hm
  · simp only [regularArclengthFunction,indicator_of_notMem hx,map_zero]

/-- No residual arc indicator remains after multiplying by the constructed
scalar, because its actual support lies inside that source arc. -/
theorem arclengthSourceScalarMultiplier_restriction (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthRestrictionL2 K c R (arclengthSourceScalarMultiplier K c R phi hc ht U) =
      arclengthSourceScalarMultiplier K c R phi hc ht U := by
  apply Lp.ext
  filter_upwards [regularArclengthRestrictionL2_ae K c R (arclengthSourceScalarMultiplier K c R phi hc ht U),
    arclengthSourceScalarMultiplier_ae K c R phi hc ht U] with x hr hu
  rw [hr]
  by_cases hx : x ∈ (tubeArclengthSpatialChart K c).source
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,hu,arclengthSourceScalar_zero K c phi x hx,zero_smul]

/-- The genuine inverse arclength map returns literal scalar multiplication
of arbitrary original whole-source L2 data. -/
theorem regularArclengthExtensionL2_scalar (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R (spatialRealScalarProduct phi (regularArclengthL2 K c R U)) =
      arclengthSourceScalarMultiplier K c R phi hc ht U := by
  rw [← regularArclengthL2_scalar K c R phi hc ht U,
    regularArclengthExtensionL2_pullback,arclengthSourceScalarMultiplier_restriction]

theorem arclengthScalarDerivative_compact (phi : 𝓢(Spatial,ℝ))
    (hc : HasCompactSupport (phi : Spatial → ℝ)) (i : Fin 3) :
    HasCompactSupport ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi : 𝓢(Spatial,ℝ)) : Spatial → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact hc ((subset_tsupport _).trans
    (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.basisFun (Fin 3) ℝ i) phi))

/-- Actual real Spatial commutator, with each coefficient the true derivative
of the scalar cutoff and each matrix the original physical Clifford map. -/
def spatialRealCutoffCommutator (phi : 𝓢(Spatial,ℝ)) : RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  ∑ i : Fin 3, ((clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).compLpL 2 (volume : Measure Spatial)).comp
    (spatialRealScalarProduct (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi))

def arclengthSourceCutoffCommutator (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  ∑ i : Fin 3,
    ((clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).compLpL 2 (regularTubeSourceMeasure K R)).comp
      (arclengthSourceScalarMultiplier K c R (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi)
        (arclengthScalarDerivative_compact phi hc i)
        ((SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.basisFun (Fin 3) ℝ i) phi).trans ht))

theorem spatialRealRecoveryL2_spatialCoefficient (i : Fin 3) (U : SpatialL2) :
    spatialRealRecoveryL2 ((spatialCoefficient i).compLp U) =
      (clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).compLpL 2 (volume : Measure Spatial)
        (spatialRealRecoveryL2 U) := by
  apply Lp.ext
  filter_upwards [spatialRealRecoveryL2_ae ((spatialCoefficient i).compLp U),
    (spatialCoefficient i).coeFn_compLp U,
    (clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).coeFn_compLpL (spatialRealRecoveryL2 U),
    spatialRealRecoveryL2_ae U] with x hl hm hr hu
  rw [hl,hm,hr,hu]
  exact realRecovery_complexClifford (EuclideanSpace.basisFun (Fin 3) ℝ i) (U x)

/-- Recovery transports the actual derivative commutator for arbitrary complex
data. This controls the operator output as well as the localized value. -/
theorem spatialRealRecoveryL2_cutoffCommutator (phi : 𝓢(Spatial,ℝ)) (U : SpatialL2) :
    spatialRealRecoveryL2 (cutoffCommutator (realSchwartz phi) U) =
      spatialRealCutoffCommutator phi (spatialRealRecoveryL2 U) := by
  simp only [cutoffCommutator,spatialRealCutoffCommutator,map_sum,sum_apply,
    ContinuousLinearMap.comp_apply,realSchwartz_derivative,
    spatialRealRecoveryL2_spatialCoefficient,spatialRealRecoveryL2_real_product]

/-- Literal pointwise source coefficients of the transported commutator. -/
theorem arclengthSourceCutoffCommutator_ae (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    arclengthSourceCutoffCommutator K c R phi hc ht U =ᵐ[regularTubeSourceMeasure K R]
      fun x => ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (arclengthSourceScalar K c (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi : 𝓢(Spatial,ℝ)) x • U x) := by
  let T (i : Fin 3) := arclengthSourceScalarMultiplier K c R
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi) (arclengthScalarDerivative_compact phi hc i)
    ((SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.basisFun (Fin 3) ℝ i) phi).trans ht) U
  have hT (i : Fin 3) :
      (clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).compLpL 2 (regularTubeSourceMeasure K R) (T i) =ᵐ[
        regularTubeSourceMeasure K R]
      fun x => clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (arclengthSourceScalar K c (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi : 𝓢(Spatial,ℝ)) x • U x) := by
    filter_upwards [(clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).coeFn_compLpL (T i),
      arclengthSourceScalarMultiplier_ae K c R (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} phi)
        (arclengthScalarDerivative_compact phi hc i)
        ((SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.basisFun (Fin 3) ℝ i) phi).trans ht) U]
      with x hl hr
    rw [hl,hr]
  simp only [arclengthSourceCutoffCommutator,sum_apply,ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 =>
      (clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)).compLpL 2 (regularTubeSourceMeasure K R) (T i)),
    ae_all_iff.mpr hT] with x hs ht
  rw [hs]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => ht i)

/-- The commutator coefficients are the genuine source frame derivatives of
the very same cutoff scalar, enabling finite partition derivative cancellation. -/
theorem arclengthSourceCutoffCommutator_source_derivative_ae (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    arclengthSourceCutoffCommutator K c R phi hc ht U =ᵐ[regularTubeSourceMeasure K R]
      fun x => ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (mvfderiv sourceModel (arclengthSourceScalar K c phi) x (tubeCartesianSourceFrame K x i) • U x) := by
  simp_rw [arclengthSourceScalar_derivative K c phi hc ht]
  exact arclengthSourceCutoffCommutator_ae K c R phi hc ht U

/-- The entire physical derivative commutator, not only scalar values,
intertwines the actual whole-source and Spatial L2 transports. -/
theorem regularArclengthL2_cutoffCommutator (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthL2 K c R (arclengthSourceCutoffCommutator K c R phi hc ht U) =
      spatialRealCutoffCommutator phi (regularArclengthL2 K c R U) := by
  simp only [arclengthSourceCutoffCommutator,spatialRealCutoffCommutator,
    sum_apply,ContinuousLinearMap.comp_apply]
  change regularArclengthPullbackCLM K c R (∑ i : Fin 3, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [regularArclengthPullbackCLM_apply,regularArclengthL2_const_operator,regularArclengthL2_scalar]

theorem arclengthSourceCutoffCommutator_restriction (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthRestrictionL2 K c R (arclengthSourceCutoffCommutator K c R phi hc ht U) =
      arclengthSourceCutoffCommutator K c R phi hc ht U := by
  apply Lp.ext
  filter_upwards [regularArclengthRestrictionL2_ae K c R (arclengthSourceCutoffCommutator K c R phi hc ht U),
    arclengthSourceCutoffCommutator_ae K c R phi hc ht U] with x hr hu
  rw [hr]
  by_cases hx : x ∈ (tubeArclengthSpatialChart K c).source
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,hu]
    simp only [arclengthSourceScalar_zero K c _ x hx,zero_smul,map_zero,Finset.sum_const_zero]

theorem regularArclengthExtensionL2_cutoffCommutator (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target) (U : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R
      (spatialRealCutoffCommutator phi (regularArclengthL2 K c R U)) =
      arclengthSourceCutoffCommutator K c R phi hc ht U := by
  rw [← regularArclengthL2_cutoffCommutator K c R phi hc ht U,
    regularArclengthExtensionL2_pullback,arclengthSourceCutoffCommutator_restriction]

end KnotHolonomy.Dots.Development.FixedConeBridge
