import KnotHolonomy.ContractRevision20261030.ActualNormalTargetCoefficientReconstruction
import KnotHolonomy.ContractRevision20261030.ActualReferenceNormalAdjointLocalH1

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Return local H1 to the SAME canonical scalar and rank-two H0 target
readouts. Only smooth coefficient multiplication and the genuine
target's almost-everywhere reconstruction are used after the actual
transpose local gain. These are exactly the readouts accepted by the
existing order-zero physical patch norm comparisons and compact-map
receivers. No original source/target order is changed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029 ActualNormalRowTestModels
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder
open ActualReferenceCorePhysicalPairing ActualNormalAdjointScalarData
open ActualNormalTargetCoefficientReconstruction ActualReferenceNormalAdjointLocalH1

/-- The only AE transfer needed here, on the same compact cutoff support.
This is the same proof as the existing translated coefficient receiver. -/
private theorem localH1_congr_compact
    (U : Set (Model 4)) (f g : Model 4 → ℝ)
    (hf : nativeLocalFourierSobolev U f 1)
    (heq : ∀ P : Set (Model 4), IsCompact P → P ⊆ U → f =ᵐ[volume.restrict P] g) :
    nativeLocalFourierSobolev U g 1 := by
  refine ⟨fun P hP hPU => (memLp_congr_ae (heq P hP hPU)).mp (hf.1 P hP hPU),?_⟩
  intro psi hpsi hc hsub hLp
  have hLf := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hc hsub
  have hfg : (fun z => psi z*f z) =ᵐ[volume] fun z => psi z*g z := by
    have h := (ae_restrict_iff' hc.measurableSet).mp (heq _ hc hsub)
    filter_upwards [h] with z hz
    by_cases hzs : z ∈ tsupport psi
    · rw [hz hzs]
    · rw [image_eq_zero_of_notMem_tsupport hzs,zero_mul,zero_mul]
  rw [←nativeRealL2Distribution_ae_congr _ _ hLf hLp hfg]
  exact hf.2 psi hpsi hc hsub hLf

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- Geometry chooses Q before D0 and y. The actual original-core
annihilator supplies both canonical target H1 families on that same Q. -/
theorem exists_actualReferenceAnnihilatorNormalTargetLocalH1
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        (∀ (index : Fin 0 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
          nativeLocalFourierSobolev Q
            (canonicalCoverScalarCoefficient S hS s 0 0
              (actualLowerTargetScalarH0 S y) 0 index out) 1) ∧
        (∀ (index : Fin 2 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
          nativeLocalFourierSobolev Q
            (canonicalCoverScalarCoefficient S hS s 2 0
              (actualLowerTargetTwoH0 S y) 0 index out) 1) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := exists_actualReferenceAnnihilatorNormalLocalH1
    S hS hphi q0 s z0 U hU hUc hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 y hy
  have hvalue := hgain D0 hD0 y hy
  constructor
  · intro index out
    have hcoef : ContDiffOn ℝ ∞ (fun z => -(actualNormalFullDensity S s z)⁻¹) Q :=
      (((actualNormalFullDensity_contDiff S hS s).inv
        (fun z => (actualNormalFullDensity_pos S hS s z).ne')).neg).contDiffOn
    have hh := nativeLocalFourierSobolev_mul_contDiffOn hQ (hvalue out 0) hcoef
    have he : (fun z => -(actualNormalFullDensity S s z)⁻¹ *
        actualReferenceNormalAdjointValue S hS s z0 y out 0 z) =
        canonicalCoverScalarCoefficient S hS s 0 0
          (actualLowerTargetScalarH0 S y) 0 index out := by
      funext z
      exact (actualNormalTargetScalar_coefficient_reconstruct S hS s z0 y index out z).symm
    rw [he] at hh
    exact hh
  · intro index out
    let f : Model 4 → ℝ := fun z => ∑ r : Fin 4,
      actualNormalTargetRecoveryCoefficient S s z0 index r z *
        actualReferenceNormalAdjointValue S hS s z0 y out r z
    have hf : nativeLocalFourierSobolev Q f 1 := by
      apply nativeLocalFourierSobolev_finsetSum Finset.univ Q 1
      intro r
      exact nativeLocalFourierSobolev_mul_contDiffOn hQ (hvalue out r)
        ((actualNormalTargetRecoveryCoefficient_contDiffOn S hS s z0 index r).mono
          (hQU.trans hUc))
    apply localH1_congr_compact Q f _ hf
    intro P hP hPQ
    exact (actualNormalTargetTwo_coefficient_reconstruct_ae S hS q0 s z0 (hUc hz0)
      P hP (hPQ.trans (hQU.trans hUc)) y index out).symm

#print axioms exists_actualReferenceAnnihilatorNormalTargetLocalH1
end KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalH1
end
