import KnotHolonomy.ContractRevision20261031.ActualNormalScalarTimeGram
import KnotHolonomy.ContractRevision20261031.ActualNormalTimeAxis
import KnotHolonomy.ContractRevision20261031.ActualScalarNormalContinuous
import KnotHolonomy.ContractRevision20261031.ActualScalarNormalPlateauPatch
import KnotHolonomy.ContractRevision20261020.NativeAtlasSurfaceCoordinates

/-!
Compare only the two SAME actual scalar suspensions needed by the final
boundary scalar calculation. A constant physical Gram determinant passes
through the original measures and actual fiber isometries to their local
continuous representatives. Both actual axis values lie in the same
original diagonal line, so that constant is zero. No global frame equality,
reduction-projection limit, or new regularity premise is used.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualScalarAxisGram
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020
open NativeCanonicalNormalTensor NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeFredholm NativeAtlasSurfaceCoordinates NativeAxisCurvatureUniqueness
open NativeAdjointModelIdentification PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak NativeFlatHessianCoreEnergy
open ActualNormalScalarTimeGram ActualNormalTimeAxis ActualScalarNormalContinuous
open ActualNormalTimeContinuous ActualScalarNormalPlateauPatch ActualScalarNormalZeroForcing

def realGramDet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2

theorem actualDiagonal_gramDet_zero (x y : AdjointModel)
    (hx : ∃ a : ℝ, modelMatrix x = a • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (hy : ∃ a : ℝ, modelMatrix y = a • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    realGramDet x y = 0 := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have he (z : AdjointModel) (r : ℝ)
      (h : modelMatrix z = r • KnotHolonomy.Analysis.SU2AngularConnection.H) :
      nativeHilbertEquiv z = diagonal r := by
    apply toActual.injective
    apply Subtype.ext
    change toMatrix (nativeHilbertEquiv z) = toMatrix (diagonal r)
    rw [toMatrix_nativeHilbertEquiv,toMatrix_diagonal]
    exact h
  unfold realGramDet
  rw [← nativeHilbertEquiv_norm x,← nativeHilbertEquiv_norm y,
    ← nativeHilbertEquiv_inner x y,he x a ha,he y b hb,norm_diagonal,norm_diagonal]
  have hid : inner ℝ (diagonal a) (diagonal b) = a*b := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ a b + inner ℝ (0 : ℂ) 0 = a*b
    rw [Real.inner_apply,inner_zero_left,add_zero]
  rw [hid,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualNormalScalarTime_gramDet_on_plateau
    (s : Completion.Surface disk) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u v : H (endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hbase : nativeProductEndPoint S.completion side p = coverPoint nu (S.atlas.charts s).chart z)
    (hchi : chi p.2.val = 1) :
    realGramDet
      (actualNormalTimeContraction S hS s circle0 side anchor
        (actualSignedBoundarySuspension S c circle0 side anchor u chi) z.val)
      (actualNormalTimeContraction S hS s circle0 side anchor
        (actualSignedBoundarySuspension S c circle0 side anchor v chi) z.val) =
      realGramDet (u p.1 0) (v p.1 0) := by
  have hxx := actualNormalScalarTime_inner_atPoint S hS s c hc circle0 side anchor u u chi z p ht hbase
  have hyy := actualNormalScalarTime_inner_atPoint S hS s c hc circle0 side anchor v v chi z p ht hbase
  have hxy := actualNormalScalarTime_inner_atPoint S hS s c hc circle0 side anchor u v chi z p ht hbase
  simp only [hchi,one_pow,one_mul,real_inner_self_eq_norm_sq] at hxx hyy hxy
  unfold realGramDet
  rw [hxx,hyy,hxy]

/-- Only a literal constant Gram determinant of two original closed
kernel elements is needed. The actual axis, plateau, representatives,
measure transport and original noncentral fixed-space argument are all
supplied internally. -/
theorem actualClosedKernel_constant_scalar_gramDet_zero
    (hAb : AbelianBoundary S) (h0 : 0 < omega) (hhalf : omega < 1/2)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (eta xi : H (endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (hxi : xi ∈ (nativeClosedConeHessian (endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (r : ℝ)
    (hr : ∀ᵐ p ∂patchedConeMeasure (endKnot (K := K) side) (nu : ℝ),
      realGramDet (eta p 0) (xi p 0) = r) : r = 0 := by
  classical
  let s := actualOpenSurfaceEnd disk side (circle0,⟨2,show (0 : ℝ) < 2 by norm_num⟩)
  let C := S.atlas.charts s
  let z0 : Model 4 := C.chart.chart.symm (Completion.surfaceMap disk s)
  have hz0 := actualSurfaceCoordinates_mem_uniformizingSource S.completion nu C.chart s
    (S.atlas.covers_surface s)
  have hb0 := actualSurfaceCoordinates_base S.completion nu C.chart s (S.atlas.covers_surface s)
  have haxis : normalProjection z0 = 0 :=
    actualSurfaceCoordinates_axis S.completion C.chart s (S.atlas.covers_surface s)
  have hend : uniformizingMap S.completion nu C.chart z0 ∈ actualEndOpen S.completion side := by
    rw [hb0,actualOpenSurfaceEnd_ambient]
    exact mem_range_self _
  have htime : actualAttachedTime disk (uniformizingMap S.completion nu C.chart z0) = 2 := by
    rw [hb0]
    exact actualAttachedTime_openSurfaceEnd disk side _
  obtain ⟨U,hU,hzU,hUc,hpatch⟩ := exists_actualScalarNormalPlateauPatch S s side z0 hz0
    hend 2 (by norm_num) htime
  let chi : ℝ → ℝ := actualLocalTimeBump 2 (by norm_num)
  obtain ⟨hchi,hcompact,hsupport,hderiv,hderivc⟩ := actualLocalTimeBump_data 2 (by norm_num)
  have hforcing : ∀ z : OffAxisSource (G := S.completion) nu C.chart,
      z.val ∈ U → ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
        nativeProductEndPoint S.completion side p = coverPoint nu C.chart z ∧
        deriv chi p.2.val = 0 := by
    intro z hz
    obtain ⟨p,hp,hbase,_,hd⟩ := hpatch z hz
    exact ⟨p,hp,hbase,hd⟩
  obtain ⟨Q,hQ,hzQ,hQU,hcontinuous⟩ := actual_closedKernel_scalar_normal_continuous
    S hS hAb circle0 side anchor s z0 U hU hUc hzU
  obtain ⟨F,hF,hFAE⟩ := hcontinuous eta heta chi (deriv chi) hderiv hderivc hcompact hsupport hforcing
  obtain ⟨G,hG,hGAE⟩ := hcontinuous xi hxi chi (deriv chi) hderiv hderivc hcompact hsupport hforcing
  have hUtail : ∀ z : OffAxisSource (G := S.completion) nu C.chart, z.val ∈ U →
      coverPoint nu C.chart z ∈ actualPhysicalTailSet S side := by
    intro z hz
    obtain ⟨p,hp,hbase,_,_⟩ := hpatch z hz
    exact ⟨p,hp,hbase⟩
  obtain ⟨X,hX,hXAE⟩ := actualNormalTimeLift_continuous_representative
    S hS s circle0 side anchor U hU hUc hUtail
  have hXQ : ContinuousOn X Q := hX.mono hQU
  have hXQAE : (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0)
      =ᵐ[volume.restrict Q] X := ae_restrict_of_ae_restrict_of_subset hQU hXAE
  let tauF := fun z => F z (fun _ => X z)
  let tauG := fun z => G z (fun _ => X z)
  have htF : ContinuousOn tauF Q := hF.eval (continuousOn_pi.mpr (fun _ => hXQ))
  have htG : ContinuousOn tauG Q := hG.eval (continuousOn_pi.mpr (fun _ => hXQ))
  let P := nativeScalarHilbertProjection (endKnot (K := K) side) (nu : ℝ)
  have hboundary : ∀ᵐ p ∂patchedConeMeasure (endKnot (K := K) side) (nu : ℝ),
      realGramDet (P eta p 0) (P xi p 0) = r := by
    filter_upwards [hr,nativeScalarFiberProjection.coeFn_compLpL eta,
      nativeScalarFiberProjection.coeFn_compLpL xi] with p hp he hx
    change P eta p = nativeScalarFiberProjection (eta p) at he
    change P xi p = nativeScalarFiberProjection (xi p) at hx
    rw [he,hx]
    exact hp
  have htail := actualBoundary_tail_ae S hS circle0 side _ hboundary
  have hcover := nativeNormalCover_ae_source S hS anchor.val s _ htail
  have hae : (fun z => realGramDet (tauF z) (tauG z)) =ᵐ[volume.restrict Q] (fun _ => r) := by
    filter_upwards [hFAE,hGAE,hXQAE,ae_restrict_of_ae hcover,
      ae_restrict_mem hQ.measurableSet] with z hf hg hx hz hzQ
    obtain ⟨hoff,hactual⟩ := hz (hUc (hQU hzQ))
    let zz : OffAxisSource (G := S.completion) nu C.chart := ⟨z,hoff⟩
    obtain ⟨p,hp,hbase,hplateau,_⟩ := hpatch zz (hQU hzQ)
    have hphysical := hactual (show coverPoint nu C.chart zz ∈ actualPhysicalTailSet S side
      from ⟨p,hp,hbase⟩) p hbase
    change realGramDet (F z (fun _ => X z)) (G z (fun _ => X z)) = r
    rw [← hf,← hg,← hx]
    exact (actualNormalScalarTime_gramDet_on_plateau S hS s (if side then 1 else -1)
      (by cases side <;> norm_num) circle0 side anchor (P eta) (P xi) chi zz p hp hbase hplateau).trans
        hphysical
  have hgram : ContinuousOn (fun z => realGramDet (tauF z) (tauG z)) Q :=
    (htF.norm.pow 2 |>.mul (htG.norm.pow 2)).sub ((htF.inner htG).pow 2)
  have hvalue := (Measure.eqOn_open_of_ae_eq hae hQ hgram continuousOn_const) hzQ
  have hFdiag := actualTimeContraction_localContinuous_axis_diagonal S hS s circle0 side anchor
    _ Q hQ (Subset.trans hQU hUc) F hF hFAE.symm X hXQ hXQAE.symm z0 hzQ haxis h0 hhalf
  have hGdiag := actualTimeContraction_localContinuous_axis_diagonal S hS s circle0 side anchor
    _ Q hQ (Subset.trans hQU hUc) G hG hGAE.symm X hXQ hXQAE.symm z0 hzQ haxis h0 hhalf
  exact hvalue.symm.trans (actualDiagonal_gramDet_zero (tauF z0) (tauG z0) hFdiag hGdiag)

#print axioms actualDiagonal_gramDet_zero
#print axioms actualNormalScalarTime_gramDet_on_plateau
#print axioms actualClosedKernel_constant_scalar_gramDet_zero
end KnotHolonomy.ContractRevision20261031.ActualScalarAxisGram
end
