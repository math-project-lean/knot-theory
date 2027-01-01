import P030ExactOutgoingAmbientMetricSlots
import P026GG34ActualMetricPort

/-! CP033, source only: one local, signed, metric-normalized GP01 identity
in the exact original regular outgoing branch. No independent raw posting. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)

/-- The metric normalization of the original outgoing GP01 form at the same
selected CP032 point and in its original ordered frame. The last clause
uses the literal original D8 Gram. The separately posted raw ambient
orientation form is not identified by this statement. -/
theorem outgoingExactGP01NormalizedMetricVolume
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
      let b : ClosedBall4 := f z
      let E : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b
      let K : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) f z
      let J : E4 →L[ℝ] E4 := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      let G : E4 →L[ℝ] E4 →L[ℝ] ℝ := Q.D8.metric.tensor i z
      let e : Module.Basis (Fin 4) ℝ E4 := P026Hodge.selectedBasis x d n S hn Q.D7
      let ρ := SourcePositiveMetricGram.metricDensity e M
      let w : Fin 4 → E4 := fun k => J (e k)
      let D := GG09Selected1061.selectedRealGram x d n S hn Q.g Q.D7 Q.D8 i z
      ((fun t => (f t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q) ∧
      T.toContinuousLinearMap = E ∧
      J = T.toContinuousLinearMap.comp K ∧ J.toLinearMap.det ≠ 0 ∧
      (∀ u v : E4, M (J u) (J v) = G u v) ∧
      0 < ρ ∧ 0 < physicalCalibratedVolume true w ∧
      (ρ • physicalCalibratedVolume true) w = D ∧
      D = Real.sqrt (P026Hodge.metricGram e G).det := by
  classical
  obtain ⟨l, T, hgerm, hT, hJ, hnJ, hslots⟩ :=
    outgoingExactAmbientMetricSlots x d n S hn anchor Q i q hi z hz hr
  let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
  let b : ClosedBall4 := f z
  let J : E4 →L[ℝ] E4 := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
  let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
    B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
  let G : E4 →L[ℝ] E4 →L[ℝ] ℝ := Q.D8.metric.tensor i z
  let e : Module.Basis (Fin 4) ℝ E4 := P026Hodge.selectedBasis x d n S hn Q.D7
  let ρ := SourcePositiveMetricGram.metricDensity e M
  let w : Fin 4 → E4 := fun k => J (e k)
  let D := GG09Selected1061.selectedRealGram x d n S hn Q.g Q.D7 Q.D8 i z
  have he (k : Fin 4) : e k = incoming909PhysicalBasis k := by
    have hBasis : e = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) :=
      EuclideanSpace.basisFun_toBasis (ι := Fin 4) (𝕜 := ℝ)
    calc
      e k = PiLp.basisFun (2 : ENNReal) ℝ (Fin 4) k :=
        congrArg (fun F : Module.Basis (Fin 4) ℝ E4 => F k) hBasis
      _ = PiLp.single (2 : ENNReal) k (1 : ℝ) :=
        PiLp.basisFun_apply (2 : ENNReal) ℝ (Fin 4) k
      _ = incoming909PhysicalBasis k := by
        change PiLp.single (2 : ENNReal) k (1 : ℝ) =
          WithLp.toLp (2 : ENNReal) (Pi.single (M := fun _ : Fin 4 => ℝ) k (1 : ℝ))
        exact (PiLp.toLp_single (p := (2 : ENNReal)) (β := fun _ : Fin 4 => ℝ) k (1 : ℝ)).symm
  have hw : w = fun k => J (incoming909PhysicalBasis k) :=
    funext (fun k => congrArg (fun v : E4 => J v) (he k))
  obtain ⟨_, hA2⟩ := outgoingExactPhysicalRay x d n S hn anchor Q i q hi z hz hr
  have hwpos : 0 < physicalCalibratedVolume true w := by
    rw [hw]
    exact hA2
  have hsign : physicalCalibratedVolume true w = -J.toLinearMap.det := by
    rw [hw]
    change ((-1 : ℝ) • physicalFourVolume) (fun k => J (incoming909PhysicalBasis k)) =
      -J.toLinearMap.det
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul,
      incoming909_frame_jacobian]
  have hneg : J.toLinearMap.det < 0 := by
    rw [hsign] at hwpos
    exact neg_pos.mp hwpos
  have habs : |J.toLinearMap.det| = physicalCalibratedVolume true w :=
    (abs_of_neg hneg).trans hsign.symm
  letI : T2Space E4 := (inferInstance : T2Space (EuclideanSpace ℝ (Fin 4)))
  have hnJ' : J.det ≠ 0 := hnJ
  let R : E4 ≃L[ℝ] E4 := J.toContinuousLinearEquivOfDetNeZero hnJ'
  have hR : R.toContinuousLinearMap = J :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero J hnJ'
  have hJR (v : E4) : J (R.symm v) = v := by
    calc
      J (R.symm v) = R (R.symm v) :=
        congrArg (fun L : E4 →L[ℝ] E4 => L (R.symm v)) hR.symm
      _ = v := R.apply_symm_apply v
  have hM (v w' : E4) : M v w' = G (R.symm v) (R.symm w') := by
    have hslot : M (J (R.symm v)) (J (R.symm w')) = G (R.symm v) (R.symm w') :=
      hslots (R.symm v) (R.symm w')
    rw [hJR v, hJR w'] at hslot
    exact hslot
  have hs (v w' : E4) : M v w' = M w' v := by
    calc
      M v w' = G (R.symm v) (R.symm w') := hM v w'
      _ = G (R.symm w') (R.symm v) := Q.D8.metric.symmetric i z hz _ _
      _ = M w' v := (hM w' v).symm
  have hp (v : E4) (hv : v ≠ 0) : 0 < M v v := by
    have hv' : R.symm v ≠ 0 := by
      intro hv0
      apply hv
      calc
        v = R (R.symm v) := (R.apply_symm_apply v).symm
        _ = 0 := by rw [hv0, map_zero]
    rw [hM v v]
    exact Q.D8.metric.positive i z hz (R.symm v) hv'
  have hρ : 0 < ρ := SourcePositiveMetricGram.metricDensity_pos e M hs hp
  have hPull : SourceMetricDensityPullback.metricLinearPullback J M = G := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change M (J u) (J v) = G u v
    exact hslots u v
  have hMatrix : SourceMetricDensityPullback.metricBasisMatrix e J =
      LinearMap.toMatrix e e J.toLinearMap := by
    ext r c
    change e.repr (J (e c)) r = LinearMap.toMatrix e e J.toLinearMap r c
    exact (LinearMap.toMatrix_apply e e J.toLinearMap r c).symm
  have hDetMatrix : (SourceMetricDensityPullback.metricBasisMatrix e J).det =
      J.toLinearMap.det := by
    rw [hMatrix, LinearMap.det_toMatrix]
  have hDensity : SourcePositiveMetricGram.metricDensity e G = |J.toLinearMap.det| * ρ := by
    simpa only [hPull, hDetMatrix] using
      (SourceMetricDensityPullback.metricDensity_linearPullback e J M)
  have hSelected : D = SourcePositiveMetricGram.metricDensity e G := rfl
  have hSameGram : SourcePositiveMetricGram.metricGram e G = P026Hodge.metricGram e G := by
    ext r c
    change G (e r) (e c) = LinearMap.BilinForm.toMatrix e G.toBilinForm r c
    exact (LinearMap.BilinForm.toMatrix_apply e G.toBilinForm r c).symm
  have hRoot : D = Real.sqrt (P026Hodge.metricGram e G).det := by
    calc
      D = SourcePositiveMetricGram.metricDensity e G := hSelected
      _ = Real.sqrt (SourcePositiveMetricGram.metricGram e G).det := rfl
      _ = Real.sqrt (P026Hodge.metricGram e G).det :=
        congrArg (fun H : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt H.det) hSameGram
  have hOmega : (ρ • physicalCalibratedVolume true) w = D := by
    calc
      (ρ • physicalCalibratedVolume true) w = ρ * physicalCalibratedVolume true w := by
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      _ = physicalCalibratedVolume true w * ρ := mul_comm _ _
      _ = |J.toLinearMap.det| * ρ := congrArg (fun y : ℝ => y * ρ) habs.symm
      _ = SourcePositiveMetricGram.metricDensity e G := hDensity.symm
      _ = D := hSelected.symm
  exact ⟨l, T, hgerm, hT, hJ, hnJ, hslots, hρ, hwpos, hOmega, hRoot⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
