import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTimeD
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullSource

/-! The SAME full scalar/selfdual source and the proved genuine time
derivative determine the original transpose rows of the SAME maximal
normal tensor. All pointwise algebra is valid for an arbitrary two-tensor;
no smoothness of the rough field or replacement of its normal derivative
is used. The original scalar sign, orientation and doubled selfdual
coefficient remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTransposeSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeCanonicalNormalTensor
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeEndParameterGeometry NativeFredholm
open NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualPhysicalTransposeJetMatrix ActualSeamOrientationMatching
open ActualPhysicalTargetTransposeContraction
open ActualPhysicalIntrinsicSource ActualPhysicalIntrinsicWeakIdentity ActualNormalFullSourcePairing
open ActualSupportedEndSource ActualSupportedEndSuspension
open ActualNormalPhysicalTensorInverse ActualNormalFourRowsFullSource ActualMaximalNormalFullSource
open ActualNormalTransposeCovariantPairing ActualNormalCovariantMaximalWeak ActualNormalWeakGreenData
open ActualBoundarySuspensionPhysicalTimeD

section Algebra
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem actualProductTransposeRows_eq_positive_sub_time
    (sigma : ℝ) (hsigma : sigma * sigma = 1) (J : Fin 4 → Fin 4 → W) (i : Fin 4) :
    -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient sigma r i d • J d r) =
      (if i = 0 then sigma else 1) • actualProductPositiveJetRows sigma J i -
        (2 : ℝ) • J 0 i := by
  rw [← actualProductTransposeJetRows_matrix sigma hsigma J i,
    actualProductTransposeJetRows_eq]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_sub]
  congr 1
  refine Fin.cases ?_ (fun r => ?_) i
  · simp only [if_pos rfl,Fin.cases_zero,smul_smul]
    congr 1
    calc
      sigma * (2 * sigma) = 2 * (sigma * sigma) := by ring
      _ = 2 := by rw [hsigma,mul_one]
  · simp only [Fin.succ_ne_zero,if_false,Fin.cases_succ,one_smul]
end Algebra

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
/-- Original positive rows of an arbitrary physical point tensor. This
does not require that the tensor is the derivative of a smooth field. -/
theorem actualPhysicalPointTensor_positive_rows
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (Fiber S.bundle q))
    (i : Fin 4) :
    let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j q
    let A := antisymmetricDerivative (S.bundle.Fiber q) T
    let B := (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt S.completion S.metricData.metric q A)
    (if i = 0 then (if side then (1 : ℝ) else -1) else 1) •
      actualProductPositiveJetRows (if side then 1 else -1) (fun d r => T ![e d,e r]) i =
      (if i = 0 then (1 : ℝ) else 0) •
        (∑ j : Fin 4, T ![metricFrame S.metricData.metric q j,metricFrame S.metricData.metric q j]) +
          (2 : ℝ) • B ![e 0,e i] := by
  obtain ⟨p,ht,rfl⟩ := hq
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  change ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (Fiber S.bundle q) at T
  let e := actualProductEndFrame S.completion nu circle0 side (p.1.val,p.2) hp
  let A := antisymmetricDerivative (S.bundle.Fiber q) T
  let B := (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt S.completion S.metricData.metric q A)
  have hsign := actualProductEndOrientationSign_value disk S.completion nu hS.metric.1 circle0 side
    (p.1.val,p.2) hp
  have htrace := actualMetricTrace_productEndFrame S.completion nu circle0 side (p.1.val,p.2) hp
    S.metricData hS.metric ht T
  have hH := actualHodgeAt_productEndFrame S.completion nu circle0 side (p.1.val,p.2) hp
    S.metricData hS.metric ht A
  rw [hsign] at hH
  have hsp (r : Fin 3) : (2 : ℝ) • B ![e 0,e r.succ] =
      actualProductPositiveJetRows (if side then 1 else -1) (fun d j => T ![e d,e j]) r.succ := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • (A ![e 0,e r.succ] +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q A ![e 0,e r.succ])) = _
    rw [smul_smul,show (2 : ℝ) * (1 / 2) = 1 by norm_num,one_smul]
    have hh := congrFun hH (r.castLE (by decide : 3 ≤ 6))
    fin_cases r
    all_goals
      norm_num [actualTwoFormFrameCoefficient,ASDGeometry.complementaryPair,
        ASDGeometry.pairFirst,ASDGeometry.pairSecond] at hh
      dsimp only [q,e] at hh ⊢
      norm_num only [Fin.succ_mk]
      erw [hh]
      cases side <;> simp [A,antisymmetricDerivative_apply,actualProductPositiveJetRows,e,q] <;>
        erw [antisymmetricDerivative_apply] <;> simp
  dsimp only
  simp only [actualParallelEndFrame_atPoint]
  change (if i = 0 then (if side then (1 : ℝ) else -1) else 1) •
      actualProductPositiveJetRows (if side then 1 else -1) (fun d r => T ![e d,e r]) i =
    (if i = 0 then (1 : ℝ) else 0) •
      (∑ j : Fin 4, T ![metricFrame S.metricData.metric q j,metricFrame S.metricData.metric q j]) +
        (2 : ℝ) • B ![e 0,e i]
  refine Fin.cases ?_ (fun r => ?_) i
  · rw [if_pos rfl,if_pos rfl,one_smul,actualTwoForm_diagonal,smul_zero,add_zero]
    erw [htrace]
    cases side <;> simp [actualProductPositiveJetRows,Fin.sum_univ_succ,smul_smul,add_assoc,e] <;> rfl
  · rw [if_neg (Fin.succ_ne_zero r),if_neg (Fin.succ_ne_zero r),one_smul,zero_smul,zero_add]
    exact (hsp r).symm

include hS in
/-- The retained physical one-form encoding reads exactly the original
scalar and doubled selfdual source in the original parallel end frame. -/
theorem actualPhysicalFullSourceEncoding_original_coefficients
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j q
    actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime q (fun _ => e i) =
      (if i = 0 then (1 : ℝ) else 0) •
        actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime q ![] +
      (2 : ℝ) • actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor
        u w chi chiTime q ![e 0,e i] := by
  obtain ⟨p,ht,rfl⟩ := hq
  have h := actualFullSourceEncoding_targetDualCoefficients S hS circle0 side anchor
    u w chi chiTime p ht i
  dsimp only at h ⊢
  rw [actualFullSourceScalarAt_eq_original S circle0 side anchor u w chi chiTime p ht] at h
  have hB := congrArg (fun T => T
      ![actualParallelEndFrame S.completion nu circle0 side anchor 0 (nativeProductEndPoint S.completion side p),
        actualParallelEndFrame S.completion nu circle0 side anchor i (nativeProductEndPoint S.completion side p)])
    (actualFullSourceTwoFormAt_eq_original S hS circle0 side anchor u w chi chiTime p ht)
  change actualFullSourceTwoFormAt S hS circle0 side u w chi chiTime p ht _ = _ at hB
  rw [hB] at h
  simpa only [show (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) (nativeProductEndPoint S.completion side p)) =
    ![] from Subsingleton.elim _ _] using h

include hS in
/-- The transpose of the actual point tensor is the SAME full source
encoding minus twice its genuine first-slot time contraction. -/
theorem actualPhysicalPointTensor_transpose_full_source
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (Fiber S.bundle q))
    (htrace : (∑ j : Fin 4, T ![metricFrame S.metricData.metric q j,metricFrame S.metricData.metric q j]) =
      actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime q ![])
    (htwo : ((1 / 2 : ℝ) • (antisymmetricDerivative (S.bundle.Fiber q) T +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (antisymmetricDerivative (S.bundle.Fiber q) T))).toContinuousMultilinearMap =
      actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime q)
    (i : Fin 4) :
    let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j q;
    -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
      T ![e d,e r]) =
        actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime q (fun _ => e i) -
          (2 : ℝ) • T ![e 0,e i] := by
  let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j q
  have hB := congrArg (fun B => B ![e 0,e i]) htwo
  change ((1 / 2 : ℝ) • (antisymmetricDerivative (S.bundle.Fiber q) T +
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (antisymmetricDerivative (S.bundle.Fiber q) T))) ![e 0,e i] = _ at hB
  have hpos := actualPhysicalPointTensor_positive_rows S hS circle0 side anchor q hq T i
  dsimp only at hpos
  rw [htrace,hB] at hpos
  have hencoding := actualPhysicalFullSourceEncoding_original_coefficients S hS circle0 side anchor
    u w chi chiTime q hq i
  dsimp only at hencoding
  rw [← hencoding] at hpos
  exact (actualProductTransposeRows_eq_positive_sub_time (if side then 1 else -1)
    (by cases side <;> norm_num) (fun d r => T ![e d,e r]) i).trans
      (congrArg (fun v => v - (2 : ℝ) • T ![e 0,e i]) hpos)

/-- Exact normal-coordinate transpose rows of the SAME tensor. The
physical full-source and time identities are the already proved facts
about that tensor, not new assumptions on the original configuration. -/
theorem actualSignedNormal_transpose_source_at
    (s : Completion.Surface disk)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hsource : actualSignedNormalFullSourceAt S hS circle0 side anchor s u w chi chiTime z D)
    (htime : ∀ v : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z),
      actualNormalPointTensor S hS s z D
        ![actualParallelEndFrame S.completion nu circle0 side anchor 0
          (coverPoint nu (S.atlas.charts s).chart z),v] =
      actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime
        (coverPoint nu (S.atlas.charts s).chart z) (fun _ => v))
    (i : Fin 4) :
    let L := actualNormalEndFrameExtension S hS s circle0 side anchor z.val;
    -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
      D ![L d,L r]) =
      nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
        z.val (fun _ => L i) -
      (2 : ℝ) • nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime)
          z.val (fun _ => L i) := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j q
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z.val
  have he (j : Fin 4) : coverTangent nu (S.atlas.charts s).chart z (L j) = e j := by
    simp only [L,actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
      actualNormalVectorPreimage_apply,e,q]
  have hframe (d r : Fin 4) : (S.atlas.charts s).fiberIsometry z
      (actualNormalPointTensor S hS s z D ![e d,e r]) = D ![L d,L r] := by
    have hv : (fun j : Fin 2 => coverTangent nu (S.atlas.charts s).chart z (![L d,L r] j)) =
        ![e d,e r] := by
      funext j
      fin_cases j <;> exact he _
    have hh := actualNormalPointTensor_apply S hS s z D ![L d,L r]
    rw [hv] at hh
    exact hh
  have hnormal (T : CovariantTensor S.bundle 1) (j : Fin 4) :
      nativeNormalTensorPullback S s T z.val (fun _ => L j) =
        (S.atlas.charts s).fiberIsometry z (T q (fun _ => e j)) := by
    simpa only [L,actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector]
      using actualNormalTensorPullback_preimage S hS s T z (fun _ => e j)
  have hp := actualPhysicalPointTensor_transpose_full_source S hS circle0 side anchor
    u w chi chiTime q hztail (actualNormalPointTensor S hS s z D) hsource.1 hsource.2 i
  dsimp only at hp
  rw [htime] at hp
  have hh := congrArg ((S.atlas.charts s).fiberIsometry z) hp
  dsimp only
  calc
    -(∑ r : Fin 4, ∑ d : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d • D ![L d,L r]) =
        -(∑ r : Fin 4, ∑ d : Fin 4,
          actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
            (S.atlas.charts s).fiberIsometry z
              (actualNormalPointTensor S hS s z D ![e d,e r])) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro d _
      exact congrArg (fun v => actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d • v)
        (hframe d r).symm
    _ = (S.atlas.charts s).fiberIsometry z
          (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime q (fun _ => e i)) -
        (2 : ℝ) • (S.atlas.charts s).fiberIsometry z
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime
            q (fun _ => e i)) := by
      simpa only [map_neg,map_sum,map_smul,map_sub] using hh
    _ = _ := by rw [hnormal,hnormal]

/-- The full-source witness and the already proved genuine time
identity hold on one common AE set, before every row index is chosen. -/
theorem actualBoundarySuspension_transpose_source
    (s : Completion.Surface disk)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D)
    (hsource : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
      ∃ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        actualSignedNormalFullSourceAt S hS circle0 side anchor s u w chi chiTime ⟨z,hz⟩ (D z)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ i : Fin 4,
      let L := actualNormalEndFrameExtension S hS s circle0 side anchor z;
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        D z ![L d,L r]) =
        nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
          z (fun _ => L i) -
        (2 : ℝ) • nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime)
            z (fun _ => L i) := by
  filter_upwards [hsource,actualBoundarySuspension_physical_timeD S hS s circle0 side anchor
    U hU hUc hUtail u chi chiTime hchi hchiTime hc hs D hD hdata] with z hzsource hztime
  intro hzU i
  obtain ⟨hz,hsourcez⟩ := hzsource hzU
  exact actualSignedNormal_transpose_source_at S hS circle0 side anchor s u w chi chiTime
    ⟨z,hz⟩ (hUtail ⟨z,hz⟩ hzU) (D z) hsourcez (hztime hzU hz) i

/-- The ORIGINAL maximal graph supplies the transpose source without
any added source, time derivative, H1, or domain-equality premise. The
normal patch is chosen before all maximal pairs and genuine cutoffs. -/
theorem actualMaximalNormalFullCover_transpose_source
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalOneWeakGreenData S hS s V T D ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            ∃ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
              actualSignedNormalFullSourceAt S hS circle0 side anchor s u w chi chiTime ⟨z,hz⟩ (D z)) ∧
          ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V → ∀ i : Fin 4,
            let L := actualNormalEndFrameExtension S hS s circle0 side anchor z;
            -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
              D z ![L d,L r]) =
              nativeNormalTensorPullback S s
                (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) z (fun _ => L i) -
              (2 : ℝ) • nativeNormalTensorPullback S s
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime)
                  z (fun _ => L i) := by
  obtain ⟨V,hV,hzV,hVU,hall⟩ := actualMaximalNormalFullCover_full_source S hS circle0 side anchor
    s z0 U hU hUc hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨D,hD,hdata,_hscalar,_hranktwo,hsource⟩ := hall u w chi chiTime hchi hchiTime hc huw hs
  refine ⟨D,hD,hdata,hsource,?_⟩
  exact actualBoundarySuspension_transpose_source S hS circle0 side anchor s V hV (hVU.trans hUc)
    (fun z hz => hUtail z (hVU hz)) u w chi chiTime hchi hchiTime hc hs D hD hdata hsource

#print axioms actualProductTransposeRows_eq_positive_sub_time
#print axioms actualPhysicalPointTensor_positive_rows
#print axioms actualPhysicalFullSourceEncoding_original_coefficients
#print axioms actualPhysicalPointTensor_transpose_full_source
#print axioms actualSignedNormal_transpose_source_at
#print axioms actualBoundarySuspension_transpose_source
#print axioms actualMaximalNormalFullCover_transpose_source
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTransposeSource
end
