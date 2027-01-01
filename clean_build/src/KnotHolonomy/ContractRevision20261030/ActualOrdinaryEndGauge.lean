import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFirstJet
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceCoefficients

/-!
SOURCE_ONLY. The actual ordinary/end fiber transition and its SAME
reference connection after a genuine outward end translation.

The original ordinary chart is fixed at the baseline. Its fiber frame
is transported by the already proved original end-frame isometries.
No chosen Raw atlas is asserted translation invariant. The reference
matrix is exactly the original ordinaryReferenceOperator/connection-
Coefficient matrix, and it contains no shift c. Its gauge derivative is
proved from actual smooth sections and the original reference law.

This is the needed reference part of the ordinary translated system.
Tensor-slot LC transport, scalar/SD source identification, actual
same-pair admission and restricted quantitative bounds remain separate.
Smooth sections below are intermediate test objects. The later actual
consumer will use the SAME smooth representative already supplied for
genuine target-core solutions; smoothness is not a new final Input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGauge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeCurvatureUniqueness
open NativeEndReferenceCalculus NativeEndPhysicalInverse NativeEndParameterGeometry
open NativeEndHilbertAlongMap NativeAdjointChartIsometry NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalReference ActualTranslatedNormalReferenceCalculus ActualTranslatedNormalFirstJet
open ActualOrdinaryConnectionOperator ActualOrdinaryReferenceCoefficients

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinarySectionCoordinate (q : ASDGeometry.Complement S.completion)
    (T : Section S.bundle) (z : Model 4) : AdjointModel :=
  (trivializationAt AdjointModel (Fiber S.bundle) q
    ⟨(extChartAt (𝓡 4) q).symm z,T ((extChartAt (𝓡 4) q).symm z)⟩).2

private theorem ordinarySectionCoordinate_contDiffAt
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    ContDiffAt ℝ ∞ (actualOrdinarySectionCoordinate S q T) z := by
  let e := trivializationAt AdjointModel (Fiber S.bundle) q
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun x => (e ⟨x,T x⟩).2) ((extChartAt (𝓡 4) q).symm z) :=
    (e.contMDiffAt_section_iff hz.2).mp (hT ((extChartAt (𝓡 4) q).symm z))
  exact (hs.comp z hf).contDiffAt

/-- A totalization only defines off-domain values. Every statement below
is restricted to the original common chart and the actual original end. -/
def actualOrdinaryEndGauge (side : Bool) (q : ASDGeometry.Complement S.completion)
    (z : Model 4) : SU2HilbertTrace.HilbertSU2 →L[ℝ] AdjointModel := by
  classical
  exact if hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q then
    if he : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side then
      ((actualPhysicalEndHilbertFrame S side ((extChartAt (𝓡 4) q).symm z) he).symm.trans
        (chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2)).toContinuousLinearEquiv.toContinuousLinearMap
    else 0
  else 0

theorem actualOrdinaryEndGauge_apply
    (side : Bool) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (w : SU2HilbertTrace.HilbertSU2) :
    actualOrdinaryEndGauge S side q z w =
      chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
        ((actualPhysicalEndHilbertFrame S side ((extChartAt (𝓡 4) q).symm z) hend).symm w) := by
  simp only [actualOrdinaryEndGauge,dif_pos hz,dif_pos hend]
  rfl

theorem actualOrdinaryEndGauge_original_section
    (side : Bool) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (T : Section S.bundle) :
    actualOrdinaryEndGauge S side q z
      (nativeEndHilbertCoefficient S.bundle side ((extChartAt (𝓡 4) q).symm z)
        (T ((extChartAt (𝓡 4) q).symm z))) = actualOrdinarySectionCoordinate S q T z := by
  rw [actualOrdinaryEndGauge_apply S side q z hz hend,
    ← actualPhysicalEndHilbertFrame_apply S side _ hend,
    LinearIsometryEquiv.symm_apply_apply,chartIsometry_apply,
    Trivialization.coe_continuousLinearEquivAt_eq]
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt AdjointModel (Fiber S.bundle) q) hz.2 _

theorem actualOrdinaryEndGauge_norm
    (side : Bool) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (w : SU2HilbertTrace.HilbertSU2) :
    ‖actualOrdinaryEndGauge S side q z w‖ = ‖w‖ := by
  rw [actualOrdinaryEndGauge_apply S side q z hz hend,
    (chartIsometry S.bundle S.adjoint q _ hz.2).norm_map,
    (actualPhysicalEndHilbertFrame S side _ hend).symm.norm_map]

/-- Smoothness follows from actual global smooth sections with prescribed
values and the original smooth chart. There is no frame-smoothness input. -/
theorem actualOrdinaryEndGauge_contDiffAt
    (side : Bool) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side) :
    ContDiffAt ℝ ∞ (actualOrdinaryEndGauge S side q) z := by
  classical
  let x := (extChartAt (𝓡 4) q).symm z
  let H := actualPhysicalEndHilbertFrame S side x hend
  let b := Module.finBasis ℝ SU2HilbertTrace.HilbertSU2
  choose T hT hTx using fun i => smoothSection_value_exists (𝓡 4) AdjointModel
    (Fiber S.bundle) x (H.symm (b i))
  let f := (extChartAt (𝓡 4) q).symm
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  let Q : Model 4 → SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    fun y => b.constrL (fun i => nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y)))
  let A : Model 4 → SU2HilbertTrace.HilbertSU2 →L[ℝ] AdjointModel :=
    fun y => b.constrL (fun i => actualOrdinarySectionCoordinate S q (T i) y)
  have hQcol (i) : ContDiffAt ℝ ∞
      (fun y => nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y))) z :=
    (nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side f
      (fun y => T i (f y)) z hend ((hT i (f z)).comp z hf)).contDiffAt
  have hAcol (i) : ContDiffAt ℝ ∞ (actualOrdinarySectionCoordinate S q (T i)) z :=
    ordinarySectionCoordinate_contDiffAt S q z hz (T i) (hT i)
  have hQ : ContDiffAt ℝ ∞ Q z := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro w
    have heq : (fun y => Q y w) = fun y => ∑ i, b.equivFun w i •
        nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y)) := by
      funext y
      exact b.constrL_apply _ w
    rw [heq]
    exact (ContDiffAt.sum fun i _ => (hQcol i).const_smul _).contDiffWithinAt
  have hA : ContDiffAt ℝ ∞ A z := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro w
    have heq : (fun y => A y w) = fun y => ∑ i, b.equivFun w i •
        actualOrdinarySectionCoordinate S q (T i) y := by
      funext y
      exact b.constrL_apply _ w
    rw [heq]
    exact (ContDiffAt.sum fun i _ => (hAcol i).const_smul _).contDiffWithinAt
  have hQz : Q z = 1 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change b.constrL _ (b i) = b i
    rw [b.constrL_basis,hTx i]
    change nativeEndHilbertCoefficient S.bundle side x (H.symm (b i)) = b i
    rw [← actualPhysicalEndHilbertFrame_apply S side x hend]
    exact H.apply_symm_apply _
  have hInv : ContDiffAt ℝ ∞ (fun y => Ring.inverse (Q y)) z := by
    have h0 : ContDiffAt ℝ ∞ (Ring.inverse :
        (SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2) →
        (SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2)) (Q z) := by
      rw [hQz]
      exact contDiffAt_ringInverse ℝ 1
    exact h0.comp z hQ
  have hunit : ∀ᶠ y in 𝓝 z, IsUnit (Q y) := by
    have h0 : IsUnit (Q z) := by rw [hQz]; exact isUnit_one
    exact hQ.continuousAt.eventually (Units.isOpen.mem_nhds h0)
  have hcomp : ∀ᶠ y in 𝓝 z, (actualOrdinaryEndGauge S side q y).comp (Q y) = A y := by
    filter_upwards [(nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz,
      hf.continuousAt ((physicalEndOpen S.completion side).isOpen.mem_nhds hend)] with y hy hye
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change actualOrdinaryEndGauge S side q y (b.constrL _ (b i)) = b.constrL _ (b i)
    rw [b.constrL_basis,b.constrL_basis]
    exact actualOrdinaryEndGauge_original_section S side q y hy hye (T i)
  have hrec : ContDiffAt ℝ ∞ (fun y => (A y).comp (Ring.inverse (Q y))) z :=
    hA.clm_comp hInv
  apply hrec.congr_of_eventuallyEq
  filter_upwards [hunit,hcomp] with y hy he
  rw [← he,ContinuousLinearMap.comp_assoc]
  change actualOrdinaryEndGauge S side q y =
    (actualOrdinaryEndGauge S side q y).comp (Q y * Ring.inverse (Q y))
  rw [Ring.mul_inverse_cancel (Q y) hy]
  rfl

private theorem inverseChart_vectorDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (f : ASDGeometry.Complement S.completion → W)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,W) f ((extChartAt (𝓡 4) q).symm z)) (i : Fin 4) :
    fderiv ℝ (fun w => f ((extChartAt (𝓡 4) q).symm w)) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i) := by
  have hinverse := ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinverse
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))
  simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def,chartFrame] using h

private theorem ordinarySection_reference_formula
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (i : Fin 4) :
    (trivializationAt AdjointModel (Fiber S.bundle) q
      ⟨(extChartAt (𝓡 4) q).symm z,
        S.nativeAdjoint.val T ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i)⟩).2 =
      fderiv ℝ (actualOrdinarySectionCoordinate S q T) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        actualOrdinaryReferenceMatrix S q i z (actualOrdinarySectionCoordinate S q T z) := by
  apply coefficientBasis.repr.injective
  ext out
  rw [map_add,Finsupp.add_apply,actualOrdinaryReferenceMatrix_eq_original S q i z hz,
    ordinaryReferenceOperator_repr S q z hz i]
  rw [← nativeBasisCoordinate_fderiv coefficientBasis (actualOrdinarySectionCoordinate S q T) z
    ((ordinarySectionCoordinate_contDiffAt S q z hz T hT).differentiableAt (by simp)) out]
  exact nativeConnection_sectionCoefficient_formula AdjointModel S.nativeAdjoint.val coefficientBasis
    q z hz T (hT ((extChartAt (𝓡 4) q).symm z)) i out

/-- The SAME original ordinary connection matrix is the gauge transform
of the SAME product-end action. Both baseline coefficients precede c. -/
theorem actualOrdinaryEndGauge_reference_identity (hS : S.GeometryConditions)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)
    (i : Fin 4) (w : SU2HilbertTrace.HilbertSU2) :
    fderiv ℝ (actualOrdinaryEndGauge S side q) z (EuclideanSpace.basisFun (Fin 4) ℝ i) w +
      actualOrdinaryReferenceMatrix S q i z (actualOrdinaryEndGauge S side q z w) =
    actualOrdinaryEndGauge S side q z
      (actualPhysicalEndReferenceAction S side anchor ((extChartAt (𝓡 4) q).symm z)
        (chartFrame q z i) w) := by
  classical
  let x := (extChartAt (𝓡 4) q).symm z
  let H := actualPhysicalEndHilbertFrame S side x hend
  obtain ⟨T,hT,hTx⟩ := smoothSection_value_exists (𝓡 4) AdjointModel (Fiber S.bundle) x (H.symm w)
  let f := (extChartAt (𝓡 4) q).symm
  let h : Model 4 → SU2HilbertTrace.HilbertSU2 := fun y =>
    nativeEndHilbertCoefficient S.bundle side (f y) (T (f y))
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hcoef : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun a => nativeEndHilbertCoefficient S.bundle side a (T a)) x :=
    nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side id T x hend (hT x)
  have hh : ContDiffAt ℝ ∞ h z := by
    simpa only [h,f,Function.comp_def] using (hcoef.comp z hf).contDiffAt
  have hw : h z = w := by
    change nativeEndHilbertCoefficient S.bundle side x (T x) = w
    rw [hTx,← actualPhysicalEndHilbertFrame_apply S side x hend]
    exact H.apply_symm_apply _
  have hgA (A : Fiber S.bundle x) :
      actualOrdinaryEndGauge S side q z (nativeEndHilbertCoefficient S.bundle side x A) =
        (trivializationAt AdjointModel (Fiber S.bundle) q ⟨x,A⟩).2 := by
    rw [actualOrdinaryEndGauge_apply S side q z hz hend,
      ← actualPhysicalEndHilbertFrame_apply S side x hend,
      LinearIsometryEquiv.symm_apply_apply,chartIsometry_apply,
      Trivialization.coe_continuousLinearEquivAt_eq]
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt AdjointModel (Fiber S.bundle) q) hz.2 _
  have he : (fun y => actualOrdinaryEndGauge S side q y (h y)) =ᶠ[𝓝 z]
      actualOrdinarySectionCoordinate S q T := by
    filter_upwards [(nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz,
      hf.continuousAt ((physicalEndOpen S.completion side).isOpen.mem_nhds hend)] with y hy hye
    exact actualOrdinaryEndGauge_original_section S side q y hy hye T
  have hlocal : actualOrdinarySectionCoordinate S q T z = actualOrdinaryEndGauge S side q z w := by
    rw [← he.eq_of_nhds,hw]
  have hgd : fderiv ℝ (actualOrdinarySectionCoordinate S q T) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      actualOrdinaryEndGauge S side q z (fderiv ℝ h z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
        fderiv ℝ (actualOrdinaryEndGauge S side q) z (EuclideanSpace.basisFun (Fin 4) ℝ i) w := by
    rw [← he.fderiv_eq,
      fderiv_clm_apply ((actualOrdinaryEndGauge_contDiffAt S side q z hz hend).differentiableAt (by simp))
        (hh.differentiableAt (by simp)),hw]
    rfl
  have hchain := inverseChart_vectorDerivative S q z hz.1
    (fun a => nativeEndHilbertCoefficient S.bundle side a (T a))
    (hcoef.mdifferentiableAt (by simp)) i
  have href := actualPhysicalEnd_reference_derivative S hS side anchor T hT x hend ht (chartFrame q z i)
  rw [← hchain] at href
  change nativeEndHilbertCoefficient S.bundle side x
      (S.nativeAdjoint.val T x (chartFrame q z i)) =
    fderiv ℝ h z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      actualPhysicalEndReferenceAction S side anchor x (chartFrame q z i) (h z) at href
  rw [hw] at href
  have hcov := ordinarySection_reference_formula S q z hz T hT i
  rw [hgd,hlocal,← hgA,href,map_add] at hcov
  exact add_left_cancel (by simpa only [add_assoc] using hcov.symm)

def actualTranslatedOrdinarySection
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (T : Section S.bundle) (z : Model 4) : AdjointModel :=
  actualOrdinaryEndGauge S side q z
    (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T ((extChartAt (𝓡 4) q).symm z))

theorem actualTranslatedOrdinarySection_contDiffAt
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side) :
    ContDiffAt ℝ ∞ (actualTranslatedOrdinarySection S side anchor c hc q T) z := by
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hg := actualTranslatedPhysicalEndHilbertSection_contMDiffAt S side anchor c hc T hT
    ((extChartAt (𝓡 4) q).symm z) hend
  exact (actualOrdinaryEndGauge_contDiffAt S side q z hz hend).clm_apply (hg.comp z hf).contDiffAt

/-- The literal original ordinary reference matrix is unchanged for all
outward shifts. The right side retains the actual physical dT_c. -/
theorem actualTranslatedOrdinarySection_reference_derivative (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val) (i : Fin 4) :
    fderiv ℝ (actualTranslatedOrdinarySection S side anchor c hc q T) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      actualOrdinaryReferenceMatrix S q i z (actualTranslatedOrdinarySection S side anchor c hc q T z) =
    actualOrdinaryEndGauge S side q z
      (nativeEndHilbertCoefficient S.bundle side
        (nativePhysicalEndTranslation S.completion side anchor c hc ((extChartAt (𝓡 4) q).symm z))
        (S.nativeAdjoint.val T
          (nativePhysicalEndTranslation S.completion side anchor c hc ((extChartAt (𝓡 4) q).symm z))
          (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
            ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i)))) := by
  let x := (extChartAt (𝓡 4) q).symm z
  let g := actualTranslatedPhysicalEndHilbertSection S side anchor c hc T
  let f : Model 4 → SU2HilbertTrace.HilbertSU2 := fun y => g ((extChartAt (𝓡 4) q).symm y)
  have hinv := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hg := actualTranslatedPhysicalEndHilbertSection_contMDiffAt S side anchor c hc T hT x hend
  have hf : ContDiffAt ℝ ∞ f z := by
    simpa only [f,g,Function.comp_def] using (hg.comp z hinv).contDiffAt
  have hchain := inverseChart_vectorDerivative S q z hz.1 g (hg.mdifferentiableAt (by simp)) i
  have href := actualTranslatedPhysicalEnd_reference_derivative S hS side anchor c hc T hT
    x hend ht (chartFrame q z i)
  rw [← hchain] at href
  have hG := actualOrdinaryEndGauge_reference_identity S hS side
    (nativeEndPhysicalAnchor S.completion side anchor) q z hz hend ht i (f z)
  change fderiv ℝ (fun y => actualOrdinaryEndGauge S side q y (f y)) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    actualOrdinaryReferenceMatrix S q i z (actualOrdinaryEndGauge S side q z (f z)) = _
  rw [fderiv_clm_apply ((actualOrdinaryEndGauge_contDiffAt S side q z hz hend).differentiableAt (by simp))
    (hf.differentiableAt (by simp))]
  change actualOrdinaryEndGauge S side q z (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
    fderiv ℝ (actualOrdinaryEndGauge S side q) z (EuclideanSpace.basisFun (Fin 4) ℝ i) (f z) +
      actualOrdinaryReferenceMatrix S q i z (actualOrdinaryEndGauge S side q z (f z)) = _
  rw [add_assoc,hG,← map_add,href]

#print axioms actualOrdinaryEndGauge_original_section
#print axioms actualOrdinaryEndGauge_norm
#print axioms actualOrdinaryEndGauge_contDiffAt
#print axioms actualOrdinaryEndGauge_reference_identity
#print axioms actualTranslatedOrdinarySection_contDiffAt
#print axioms actualTranslatedOrdinarySection_reference_derivative
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGauge
end
