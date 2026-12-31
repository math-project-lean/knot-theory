import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Family.KnotFramingCorrection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Manifold
open scoped Topology unitInterval ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Family.KnotTubeMap (Source E1 tubeMap tubeMap_zero tubeMap_contMDiff sourceModel)
open KnotHolonomy.Family.KnotTubularNeighborhood (tubeRadius tubeMap_injOn_closed closedRadialDomain)
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open KnotHolonomy.Family.KnotBoundaryTorus (TorusSource circleCoordinates)
open KnotHolonomy.Family.KnotFramingCorrection (correctedSlope correctedSlopeMap circlePowerLoop
  correctedTorusLoop correctedTorusLoop_apply correctedTorusClass correctedSlopeMap_class)
open KnotHolonomy.Topology.CircleFundamentalGroup
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope

local instance : ChartedSpace (E1 × E2) Source :=
  inferInstanceAs (ChartedSpace (ModelProd E1 E2) Source)

private theorem Q_invertible (Q : E2 →L[ℝ] E2) (hQ : Bijective Q) : Q.IsInvertible :=
  ⟨(LinearEquiv.ofBijective Q.toLinearMap hQ).toContinuousLinearEquiv, rfl⟩

private def fixedVector (Q : Circle → E2 →L[ℝ] E2) : E2 := Q 1 (circlePoint 1)

private def inverseRead (Q : Circle → E2 →L[ℝ] E2) (z : Circle) : E2 :=
  (Q z).inverse (fixedVector Q)

private theorem inverseRead_correct (Q : Circle → E2 →L[ℝ] E2)
    (hQ : ∀ z, Bijective (Q z)) (z : Circle) :
    Q z (inverseRead Q z) = fixedVector Q :=
  (Q_invertible (Q z) (hQ z)).self_apply_inverse _

private theorem inverseRead_base (Q : Circle → E2 →L[ℝ] E2)
    (hQ : ∀ z, Bijective (Q z)) :
    inverseRead Q 1 = circlePoint 1 :=
  (Q_invertible (Q 1) (hQ 1)).inverse_apply_self _

private theorem fixedVector_ne (Q : Circle → E2 →L[ℝ] E2) (hQ : ∀ z, Bijective (Q z)) :
    fixedVector Q ≠ 0 := by
  intro hz
  have h := (hQ 1).1 (show fixedVector Q = Q 1 0 by simpa only [map_zero] using hz)
  have hn := circlePoint_norm 1
  change circlePoint 1 = 0 at h
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

private theorem inverseRead_ne (Q : Circle → E2 →L[ℝ] E2)
    (hQ : ∀ z, Bijective (Q z)) (z : Circle) : inverseRead Q z ≠ 0 := by
  intro hz
  have hh := inverseRead_correct Q hQ z
  rw [hz, map_zero] at hh
  exact fixedVector_ne Q hQ hh.symm

private theorem inverseRead_smooth (Q : Circle → E2 →L[ℝ] E2)
    (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) :
    ContMDiff (𝓡 1) 𝓘(ℝ,E2) ∞ (inverseRead Q) := by
  intro z
  have hInv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (Q z) :=
    (Q_invertible (Q z) (hQ z)).contDiffAt_map_inverse
  exact (hInv.comp_contMDiffAt (hs z)).clm_apply contMDiffAt_const

private def normalizedRead (Q : Circle → E2 →L[ℝ] E2) (z : Circle) : E2 :=
  ‖inverseRead Q z‖⁻¹ • inverseRead Q z

private theorem normalizedRead_norm (Q : Circle → E2 →L[ℝ] E2)
    (hQ : ∀ z, Bijective (Q z)) (z : Circle) : ‖normalizedRead Q z‖ = 1 := by
  rw [normalizedRead, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (inverseRead_ne Q hQ z))]

private theorem normalizedRead_smooth (Q : Circle → E2 →L[ℝ] E2)
    (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) :
    ContMDiff (𝓡 1) 𝓘(ℝ,E2) ∞ (normalizedRead Q) := by
  intro z
  have hRead := inverseRead_smooth Q hs hQ z
  have hn : ContDiffAt ℝ ∞ (fun u : E2 => (‖u‖ : ℝ)⁻¹) (inverseRead Q z) :=
    (contDiffAt_norm ℝ (inverseRead_ne Q hQ z)).inv
      (norm_ne_zero_iff.mpr (inverseRead_ne Q hQ z))
  exact (hn.comp_contMDiffAt hRead).smul hRead

private def readPhase (Q : Circle → E2 →L[ℝ] E2)
    (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) : C(Circle,Circle) where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr.symm (normalizedRead Q z),
    mem_sphere_zero_iff_norm.mpr
      ((Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans (normalizedRead_norm Q hQ z))⟩
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.continuous.comp
      (normalizedRead_smooth Q hs hQ).continuous).subtype_mk _

private theorem phase_coordinate (Q : Circle → E2 →L[ℝ] E2)
    (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) (z : Circle) :
    circlePoint (readPhase Q hs hQ z) = normalizedRead Q z :=
  Complex.orthonormalBasisOneI.repr.apply_symm_apply _

private theorem phase_base (Q : Circle → E2 →L[ℝ] E2)
    (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) : readPhase Q hs hQ 1 = 1 := by
  apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
  change circlePoint (readPhase Q hs hQ 1) = circlePoint 1
  simp only [phase_coordinate, normalizedRead, inverseRead_base Q hQ, circlePoint_norm,
    inv_one, one_smul]

/-- Lift the whole normalized boundary phase, not just an endpoint guessed from the framing. -/
private theorem phase_lift (p : C(Circle,Circle)) (hb : p 1 = 1) :
    ∃ (θ : C(unitInterval,ℝ)) (k : ℤ), θ 0 = 0 ∧ θ 1 = k • (2 * Real.pi) ∧
      ∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t) := by
  let f : C(unitInterval,Circle) := p.comp positiveLoop.toContinuousMap
  have h0 : f 0 = Circle.exp 0 := by simpa [f] using hb
  let θ : C(unitInterval,ℝ) := Circle.isCoveringMap_exp.liftPath f 0 h0
  have ht (t : unitInterval) : Circle.exp (θ t) = p (positiveLoop t) :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts f 0 h0) t
  have h1 : Circle.exp (θ 1) = 1 := by simpa [hb] using ht 1
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp h1
  exact ⟨θ,k,Circle.isCoveringMap_exp.liftPath_zero f 0 h0,by simpa only [zsmul_eq_mul] using hk,ht⟩

private def graphMap (p : C(Circle,Circle)) : C(Circle,TorusSource) :=
  ⟨fun z => (z,p z), continuous_id.prodMk p.continuous⟩

private theorem graph_base (p : C(Circle,Circle)) (hb : p 1 = 1) :
    graphMap p 1 = (1,1) := by
  exact Prod.ext rfl hb

private def graphLoop (p : C(Circle,Circle)) (hb : p 1 = 1) :
    Path ((1,1) : TorusSource) (1,1) where
  toFun t := (positiveLoop t, p (positiveLoop t))
  continuous_toFun := positiveLoop.continuous.prodMk (p.continuous.comp positiveLoop.continuous)
  source' := by simp [hb]
  target' := by simp [hb]

/-- The closed tube domain is respected since the second coordinate remains a unit circle.
The real phase interpolation fixes both end times of the based longitude. -/
private def torusTrack (p : C(Circle,Circle)) (hb : p 1 = 1)
    (θ : C(unitInterval,ℝ)) (k : ℤ) (hzero : θ 0 = 0) (hper : θ 1 = k • (2 * Real.pi))
    (he : ∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) :
    (graphLoop p hb).Homotopy (correctedTorusLoop (-k)) where
  toFun q := (positiveLoop q.2, Circle.exp
    ((1-(q.1 : ℝ))*θ q.2 + (q.1 : ℝ)*(k • (2*Real.pi*(q.2 : ℝ)))))
  continuous_toFun := (positiveLoop.continuous.comp continuous_snd).prodMk
    (Circle.exp.continuous.comp <|
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (θ.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (((continuous_const.mul continuous_subtype_val).zsmul k).comp continuous_snd)))
  map_zero_left t := by
    change (positiveLoop t, Circle.exp ((1-0)*θ t + 0*(k • (2*Real.pi*(t : ℝ))))) =
      (positiveLoop t, p (positiveLoop t))
    exact Prod.ext rfl (by simpa using he t)
  map_one_left t := by
    change (positiveLoop t, Circle.exp ((1-1)*θ t + 1*(k • (2*Real.pi*(t : ℝ))))) =
      correctedTorusLoop (-k) t
    rw [correctedTorusLoop_apply]
    exact Prod.ext rfl (by change _ = positiveLoop t ^ (-(-k)); simp)
  prop' t s hs := by
    rcases hs with hs | hs
    · subst s
      change (positiveLoop 0, Circle.exp ((1-(t : ℝ))*θ 0 + (t : ℝ)*(k • (2*Real.pi*0)))) =
        (positiveLoop 0, p (positiveLoop 0))
      exact Prod.ext rfl (by simp [hzero,hb])
    · subst s
      change (positiveLoop 1, Circle.exp ((1-(t : ℝ))*θ 1 + (t : ℝ)*(k • (2*Real.pi*1)))) =
        (positiveLoop 1, p (positiveLoop 1))
      have hadd : (1-(t : ℝ))*θ 1 + (t : ℝ)*(k • (2*Real.pi*1)) = θ 1 := by
        rw [hper,mul_one]
        ring
      exact Prod.ext rfl (by rw [hadd,he])

private theorem fixedRadius_avoids_knot (K : Representative) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ tubeRadius K) (z q : Circle) :
    tubeMap K (z,r • circlePoint q) ∉ range K := by
  rintro ⟨y,hy⟩
  have hp : (z,r • circlePoint q) ∈ closedRadialDomain (tubeRadius K) := by
    simpa only [closedRadialDomain, mem_ofPred_eq,norm_smul, Real.norm_of_nonneg hr.le,
      circlePoint_norm,mul_one] using hmax
  have h0 : (y,0) ∈ closedRadialDomain (tubeRadius K) := by
    exact (show ‖(0:E2)‖ ≤ tubeRadius K by simpa using hr.le.trans hmax)
  have h := tubeMap_injOn_closed K hp h0 ((tubeMap_zero K y).trans hy).symm
  have hn := congrArg (fun q : KnotHolonomy.Family.KnotTubeMap.Source => ‖q.2‖) h
  change ‖r • circlePoint q‖ = ‖(0:E2)‖ at hn
  rw [norm_smul,Real.norm_of_nonneg hr.le,circlePoint_norm,mul_one,norm_zero] at hn
  exact hr.ne' hn

private def radiusOnTorus (K : Representative) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ tubeRadius K) : C(TorusSource,Complement K) where
  toFun zq := ⟨tubeMap K (zq.1,r • circlePoint zq.2), fixedRadius_avoids_knot K r hr hmax zq.1 zq.2⟩
  continuous_toFun := by
    have hcirc : Continuous (circlePoint : Circle → E2) :=
      KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous
    have hs : Continuous (fun _ : TorusSource => r) := continuous_const
    have hn : Continuous (fun q : TorusSource => r • circlePoint q.2) :=
      hs.smul (hcirc.comp continuous_snd)
    have hpair : Continuous (fun q : TorusSource => ((q.1,r • circlePoint q.2) : Source)) :=
      continuous_fst.prodMk hn
    have htube : Continuous (tubeMap K : Source → S3) := (tubeMap_contMDiff K).continuous
    exact (htube.comp hpair).subtype_mk _

private theorem push_map_smooth (K : Representative) (r : ℝ)
    (hr : 0 < r) (hmax : r ≤ tubeRadius K)
    (Q : Circle → E2 →L[ℝ] E2) (hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (hQ : ∀ z, Bijective (Q z)) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z =>
      (radiusOnTorus K r hr hmax (z,readPhase Q hs hQ z) : S3)) := by
  have hscalar : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun _ : Circle => r) := contMDiff_const
  have hvec : ContMDiff (𝓡 1) 𝓘(ℝ,E2) ∞ (fun z => r • normalizedRead Q z) :=
    hscalar.smul (normalizedRead_smooth Q hs hQ)
  have hpair : ContMDiff (𝓡 1) sourceModel ∞ (fun z => ((z,r • normalizedRead Q z) : Source)) :=
    contMDiff_id.prodMk hvec
  have hS := (tubeMap_contMDiff K).comp hpair
  change ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => tubeMap K (z,r • circlePoint (readPhase Q hs hQ z)))
  simpa only [Function.comp_def, phase_coordinate] using hS

/-- Construct the nonzero disk-frame section, its based normalized phase and unique lift
winding. At each actual permitted radius the normal push is smooth in the original
complement. Its fixed-radius graph class and the corresponding corrected slope class agree
at the literal polar basepoint; the normal disk coordinate is never replaced by a constant. -/
theorem actual_disk_frame_push_off_has_its_normalized_signed_slope :
  ∀ {K : Representative} (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (Q : Circle → E2 →L[ℝ] E2) (_hs : ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q)
    (_hQ : ∀ z, Bijective (Q z))
    (_hFQ : ∀ (z : Circle) (v : E2), F (circlePoint z) (Q z v) = normalDirectionsCLM K z v),
    ∃ (p : C(Circle,Circle)) (k : ℤ) (θ : C(unitInterval,ℝ)),
      let v := Q 1 (circlePoint 1)
      v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = k • (2 * Real.pi) ∧
      (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
      (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
      ∀ (r : ℝ), 0 < r → r ≤ tubeRadius K →
        ∃ (T : C(TorusSource, Complement K)),
          (∀ (z q : Circle), (T (z,q) : S3) = tubeMap K (z,r • circlePoint q)) ∧
          (∀ z : Circle, ((T (z,p z) : S3) : E4) =
            (Real.sqrt (1+r^2))⁻¹ •
              (d.map (circlePoint z) + F (circlePoint z) ((r / ‖(Q z).inverse v‖) • v))) ∧
          ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (T (z,p z) : S3)) ∧
          ∃ (hg : (T.comp ⟨fun z => (z,p z), continuous_id.prodMk p.continuous⟩) 1 = T (1,1))
            (hc : (T.comp (correctedSlopeMap (-k))) 1 = T (1,1)),
            FundamentalGroup.mapOfEq
                (T.comp ⟨fun z => (z,p z), continuous_id.prodMk p.continuous⟩) hg positiveClass =
              FundamentalGroup.mapOfEq (T.comp (correctedSlopeMap (-k))) hc positiveClass := by
  intro K d F Q hs hQ hFQ
  let p := readPhase Q hs hQ
  have hb : p 1 = 1 := phase_base Q hs hQ
  obtain ⟨θ,k,hzero,hper,he⟩ := phase_lift p hb
  refine ⟨p,k,θ,fixedVector_ne Q hQ,hb,hzero,hper,he,phase_coordinate Q hs hQ,?_⟩
  intro r hr hmax
  let T := radiusOnTorus K r hr hmax
  let v := fixedVector Q
  refine ⟨T,fun z q => rfl,?_,push_map_smooth K r hr hmax Q hs hQ,?_⟩
  · intro z
    have hnorm : ‖r • circlePoint (p z)‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,circlePoint_norm,mul_one]
    have hvec : Q z (r • circlePoint (p z)) = (r / ‖(Q z).inverse v‖) • v := by
      rw [show circlePoint (p z) = normalizedRead Q z from phase_coordinate Q hs hQ z,
        normalizedRead,map_smul,map_smul,inverseRead_correct Q hQ z,smul_smul,div_eq_mul_inv]
      rfl
    change (Real.sqrt (1+‖r • circlePoint (p z)‖^2))⁻¹ •
      (KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z +
        normalDirectionsCLM K z (r • circlePoint (p z))) = _
    rw [hnorm, ← hFQ, hvec,d.boundary_eq]
    rfl
  · have hg : (T.comp (graphMap p)) 1 = T (1,1) := congrArg T (graph_base p hb)
    have hc : (T.comp (correctedSlopeMap (-k))) 1 = T (1,1) :=
      congrArg T (KnotHolonomy.Family.KnotFramingCorrection.correctedSlope_one (-k))
    refine ⟨hg,hc,?_⟩
    rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (.mk positiveLoop) (T.comp (graphMap p))).cast _ _ =
      (Path.Homotopic.Quotient.map (.mk positiveLoop) (T.comp (correctedSlopeMap (-k)))).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply Quotient.sound
    have htrack := (torusTrack p hb θ k hzero hper he).map T
    have hfirst : ((positiveLoop.map (T.comp (graphMap p)).continuous).cast hg.symm hg.symm) =
        (graphLoop p hb).map T.continuous := by
      ext t
      rfl
    have hlast : ((positiveLoop.map (T.comp (correctedSlopeMap (-k))).continuous).cast hc.symm hc.symm) =
        (correctedTorusLoop (-k)).map T.continuous := by
      apply Path.ext
      funext t
      exact congrArg T (correctedTorusLoop_apply (-k) t).symm
    rw [hfirst,hlast]
    exact ⟨htrack⟩

end KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope
