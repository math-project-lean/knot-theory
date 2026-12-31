import KnotHolonomy.ProofExecution20261113.OriginalTheCutoffAngularRemainderIsAnActualSmoothCoverCovector
import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothAxisGermExtendsTheActualCorrectedCoverCovector

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open ASDAdjoint (OffAxisSource coverPoint coverTangent)
open KnotHolonomy.ProofExecution20261113.OriginalTheCutoffAngularRemainderIsAnActualSmoothCoverCovector
open KnotHolonomy.ProofExecution20261113.OriginalTheSmoothAxisGermExtendsTheActualCorrectedCoverCovector

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCoverCovectorExtendsAcrossTheNormalAxis

private abbrev Form := Model 4 →L[ℝ] ℝ

private theorem cancel_angle
    (ν ell : ℕ) (omegaReal : ℝ) (h : (ν : ℝ) * omegaReal = (ell : ℝ))
    (b a θ t : ℝ) :
    b - omegaReal * a + omegaReal * ((1 - t) * ((ν : ℝ) * θ + a)) =
      b - omegaReal * (t * ((ν : ℝ) * θ + a)) + (ell : ℝ) * θ := by
  rw [← h]
  ring

-- A continuous candidate with the required values is unique after
-- subtracting the same globally smooth correction. This uses the
-- original uniqueness for F, without imposing a new axis condition.
private theorem transfer_uniqueness
    (U T : Set (Model 4)) (F R : Model 4 → Form)
    (hR : ContDiff ℝ ∞ R) (omegaReal : ℝ)
    (huniq : ∀ f : Model 4 → Form, ContinuousOn f U →
      (∀ z : T, ∀ v, f z.val v = F z.val v) →
      EqOn f F U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] F)
    (f : Model 4 → Form) (hf : ContinuousOn f U)
    (he : ∀ z : T, ∀ v, f z.val v = (F z.val + omegaReal • R z.val) v) :
    let c := fun w => F w + omegaReal • R w
    EqOn f c U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] c ∧
      ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n c w := by
  intro c
  let g := fun w => f w - omegaReal • R w
  have hg : ContinuousOn g U :=
    hf.sub (hR.const_smul omegaReal).continuous.continuousOn
  have hmatch (z : T) (v : Model 4) : g z.val v = F z.val v := by
    change f z.val v - omegaReal * R z.val v = F z.val v
    rw [he z v]
    change F z.val v + omegaReal * R z.val v - omegaReal * R z.val v = _
    rw [add_sub_cancel_right]
  obtain ⟨hu, hlocal⟩ := huniq g hg hmatch
  have recover (w : Model 4) (hw : g w = F w) : f w = c w :=
    sub_eq_iff_eq_add.mp hw
  refine ⟨fun w hw => recover w (hu hw), ?_⟩
  intro w hw
  have heq : f =ᶠ[𝓝 w] c := by
    filter_upwards [hlocal w hw] with v hv
    exact recover v hv
  exact ⟨heq, fun n => (heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

private theorem smooth_evaluation
    (U : Set (Model 4)) (c : Model 4 → Form) (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => c p.1 p.2)
      (Prod.fst ⁻¹' U) ∧
    (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
      ContDiffOn ℝ ∞ (fun w => c w (V w)) U) ∧
    ∀ p : Model 4 → Model 4, ∀ S : Set (Model 4),
      ContDiffOn ℝ ∞ p S → MapsTo p S U →
      ∀ L : Model 4 → Model 4 →L[ℝ] Model 4, ContDiffOn ℝ ∞ L S →
        ContDiffOn ℝ ∞ (fun w => (c (p w)).comp (L w)) S := by
  refine ⟨?_, fun V hV => hc.clm_apply hV, ?_⟩
  · have hp : ContDiffOn ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4)
        (Prod.fst ⁻¹' U) := contDiff_fst.contDiffOn
    have hq : ContDiffOn ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4)
        (Prod.fst ⁻¹' U) := contDiff_snd.contDiffOn
    exact (hc.comp hp (fun _ hx => hx)).clm_apply hq
  intro p S hp hm L hL
  exact (hc.comp hp hm).clm_comp hL

-- Use one closed ball for every test vector. This is a germ of
-- continuous linear maps and gives derivatives of the entire map.
private theorem axis_model
    (U : Set (Model 4)) (W : Set (Model 2))
    (B F c : Model 4 → Form) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (omegaReal ρ : ℝ) (z : Model 4)
    (hF : ∀ᶠ w in 𝓝 z, ∀ v,
      F w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v))
    (hW : ∀ᶠ w in 𝓝 z, baseCoordinates w ∈ W)
    (hsmall : ∀ᶠ w in 𝓝 z, w ∈ U ∧ normalRadius w < ρ / 2 ∧ c w = F w) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
      w ∈ U ∧ baseCoordinates w ∈ W ∧ normalRadius w < ρ / 2 ∧
        ∀ v, c w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v) := by
  have hm : {w | w ∈ U ∧ baseCoordinates w ∈ W ∧ normalRadius w < ρ / 2 ∧
      ∀ v, c w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)} ∈ 𝓝 z := by
    filter_upwards [hF, hW, hsmall] with w hf hw hs
    refine ⟨hs.1, hw, hs.2.1, ?_⟩
    rw [hs.2.2]
    exact hf
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  exact ⟨r, hr, fun _ hw => hb hw⟩

theorem theActualReferenceCoverCovectorExtendsAcrossTheNormalAxis :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ν : ℕ), 0 < ν → ∀ (C : AdaptedNormalChart G)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let U := uniformizingSource G ν C
    let T := OffAxisSource (G := G) ν C
    let D := uniformizingMap G ν C
    let H := fun w : Model 4 => (b (D w)).comp
      ((uniformizingDerivative G ν C w).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let b' := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' W) →
    (∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (D w) (uniformizingDerivative G ν C w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B w v)) →
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ (ell : ℕ) (omegaReal : ℝ), (ν : ℝ) * omegaReal = (ell : ℝ) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (z : T) (v : Model 4),
      η (coverPoint ν C z) (coverTangent ν C z v) =
        χ (normalRadius z.val) * ((ν : ℝ) * angularCoefficient z.val v +
          A (baseCoordinates z.val) (baseCoordinates v))) →
    let read := fun (z : T) (v : Model 4) =>
      b' (coverPoint ν C z) (coverTangent ν C z v) -
        omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v
    ∃ c : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ c U ∧
      (∀ (z : T) (v : Model 4), c z.val v = read z v) ∧
      (∀ z : T, ∀ v, c z.val v - (ell : ℝ) * angularCoefficient z.val v =
        ((b' (coverPoint ν C z) - omegaReal • η (coverPoint ν C z)).comp
          (coverTangent ν C z)) v) ∧
      (∀ z : T, χ (normalRadius z.val) = 0 → ∀ v,
        c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v) ∧
      (∀ z : T, normalRadius z.val ≤ ρ / 2 → ∀ v,
        c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) -
          omegaReal * A (baseCoordinates z.val) (baseCoordinates v)) ∧
      ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => c p.1 p.2)
        (Prod.fst ⁻¹' U) ∧
      (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
        ContDiffOn ℝ ∞ (fun w => c w (V w)) U) ∧
      (∀ p : Model 4 → Model 4, ∀ S : Set (Model 4),
        ContDiffOn ℝ ∞ p S → MapsTo p S U →
        ∀ L : Model 4 → Model 4 →L[ℝ] Model 4, ContDiffOn ℝ ∞ L S →
          ContDiffOn ℝ ∞ (fun w => (c (p w)).comp (L w)) S) ∧
      (∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
        (∀ z : T, ∀ v, f z.val v = read z v) →
        EqOn f c U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] c ∧
          ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n c w) ∧
      ∃ bHat F : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ bHat U ∧ ContDiffOn ℝ ∞ F U ∧
        (∀ w, normalProjection w = 0 → bHat w = B w) ∧
        (∀ w, normalProjection w ≠ 0 → bHat w = H w) ∧
        (∀ w v, F w v = bHat w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
        (∀ w v, c w v = F w v + omegaReal * ((1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)))) ∧
        (∀ w, normalRadius w ≤ ρ / 2 → c w = F w) ∧
        (∀ w, normalRadius w < ρ / 2 →
          c =ᶠ[𝓝 w] F ∧ ∀ n : ℕ, iteratedFDeriv ℝ n c w = iteratedFDeriv ℝ n F w) ∧
        (∀ w, χ (normalRadius w) = 0 → ∀ v,
          c w v = bHat w v + (ell : ℝ) * angularCoefficient w v) ∧
        ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z →
          (∀ᶠ w in 𝓝 z, ∀ v, c w v = bHat w v + (ell : ℝ) * angularCoefficient w v) ∧
          ∀ v : Model 4, ∀ n : ℕ,
            iteratedFDeriv ℝ n (fun w => c w v) z =
              iteratedFDeriv ℝ n
                (fun w => bHat w v + (ell : ℝ) * angularCoefficient w v) z) ∧
        (∀ z ∈ U, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ U ∧ baseCoordinates w ∈ W ∧ normalRadius w < ρ / 2 ∧
              ∀ v, c w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
        (∀ z ∈ U, normalProjection z = 0 → ∀ v : Model 4, ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => c w v) z =
            iteratedFDeriv ℝ n
              (fun w => B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) z) ∧
        ((∀ w u, B w (normalInclusion u) = 0) →
          ∀ z ∈ U, normalProjection z = 0 → ∀ᶠ w in 𝓝 z,
            ∀ u, c w (normalInclusion u) = 0) ∧
        (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = w 2 → v 3 = w 3 →
          c w v = bHat w v) ∧
        ∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = -w 3 → v 3 = w 2 →
          c w v = bHat w v + (ell : ℝ) * (1 - χ (normalRadius w)) := by
  intro K d G ν hν C b hb U T D H j b' W hW B hB hballs A hA ρ hρ χ hχ hone
    ell omegaReal homegaReal η hη read
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨bHat, haxis, hoff, hs, _hjoint, hbg, _hpunct, _hbuniq, hcorrect⟩ :=
    theSmoothAxisGermExtendsTheActualCorrectedCoverCovector
      G ν hν C b hb W hW B hB hballs
  obtain ⟨F, hF, hsF, _hj, _hV, _hnorm, hfg, hjet, hvan, hread, _hraw, huniq⟩ :=
    hcorrect A hA omegaReal
  obtain ⟨R, hsR, hR, hsmall, hgerm, hcenter, hball, _hn, _ht,
    hrad, hrot, _hout, hfar, _hfj, _hrj, _hrv⟩ :=
    theCutoffAngularRemainderIsAnActualSmoothCoverCovector G ν C A hA ρ hρ χ hχ hone
  let c := fun w => F w + omegaReal • R w
  have hc : ContDiffOn ℝ ∞ c U := hsF.add (hsR.const_smul omegaReal).contDiffOn
  have heval (w v : Model 4) : c w v = F w v + omegaReal * ((1 - χ (normalRadius w)) *
      ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v))) := by
    change F w v + omegaReal * R w v = _
    rw [hR]
  have hactual (z : T) (v : Model 4) : c z.val v = read z v := by
    change c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) -
        omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v
    rw [heval, hread z v, hη z v]
    exact cancel_angle ν ell omegaReal homegaReal _ _ _ _
  have hnear (w : Model 4) (hw : normalRadius w ≤ ρ / 2) : c w = F w := by
    change F w + omegaReal • R w = F w
    rw [hsmall w hw, smul_zero, add_zero]
  have hlocal (w : Model 4) (hw : normalRadius w < ρ / 2) : c =ᶠ[𝓝 w] F := by
    filter_upwards [(hgerm w hw).1] with z hz
    change R z = 0 at hz
    change F z + omegaReal • R z = F z
    rw [hz, smul_zero, add_zero]
  obtain ⟨hprod, hv, hpull⟩ := smooth_evaluation U c hc
  refine ⟨c, hc, hactual, ?_, ?_, ?_, hprod, hv, hpull, ?_, bHat, F,
    hs, hsF, haxis, hoff, hF, heval, hnear, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z v
    rw [hactual]
    unfold read
    exact add_sub_cancel_right _ _
  · intro z hz v
    rw [hactual]
    unfold read
    rw [hη z v, hz, zero_mul, mul_zero, sub_zero]
  · intro z hz v
    rw [hnear z.val hz, hread z v]
  · intro f hf he
    refine transfer_uniqueness U T F R hsR omegaReal ?_ f hf ?_
    · intro g hg hge
      obtain ⟨hu, hgu⟩ := huniq g hg (fun z v => (hge z v).trans (hread z v))
      exact ⟨hu, fun w hw => (hgu w hw).1⟩
    intro z v
    exact (he z v).trans (hactual z v).symm
  · intro w hw
    have he := hlocal w hw
    exact ⟨he, fun n => (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩
  · intro w hw v
    rw [heval, hF, cancel_angle ν ell omegaReal homegaReal, hw, zero_mul, mul_zero, sub_zero]
  · intro hout z hz
    have he : ∀ᶠ w in 𝓝 z, ∀ v,
        c w v = bHat w v + (ell : ℝ) * angularCoefficient w v := by
      filter_upwards [hfar hout z hz] with w hw
      intro v
      change F w v + omegaReal * R w v = _
      rw [hw v, hF, ← homegaReal]
      ring
    refine ⟨he, ?_⟩
    intro v n
    have hev : (fun w => c w v) =ᶠ[𝓝 z]
        (fun w => bHat w v + (ell : ℝ) * angularCoefficient w v) := by
      filter_upwards [he] with w hw
      exact hw v
    exact (hev.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  · intro z hz hn
    obtain ⟨r, hr, hb'⟩ := hball z hz (hcenter z hn).1
    obtain ⟨s, hs', hbs⟩ := (hbg z hz hn).2.2
    apply axis_model U W B F c A omegaReal ρ z (hfg z hz hn).2
    · filter_upwards [Metric.closedBall_mem_nhds z hs'] with w hw
      exact (hbs w hw).2.1
    filter_upwards [Metric.closedBall_mem_nhds z hr] with w hw
    obtain ⟨hu, hlt, _hz⟩ := hb' w hw
    exact ⟨hu, hlt, hnear w hlt.le⟩
  · intro z hz hn v n
    have he : (fun w => c w v) =ᶠ[𝓝 z] (fun w => F w v) := by
      filter_upwards [hlocal z (hcenter z hn).1] with w hw
      exact DFunLike.congr_fun hw v
    exact ((he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds).trans (hjet z hz hn v n)
  · intro hzero z hz hn
    filter_upwards [hlocal z (hcenter z hn).1, hvan hzero z hz hn] with w hw hv'
    rw [hw]
    exact hv'
  · intro w v h0 h1 h2 h3
    have hv0 : baseCoordinates v = 0 := by simp [baseCoordinates, h0, h1]
    change F w v + omegaReal * R w v = _
    rw [hrad w v h0 h1 h2 h3, hF, hv0, map_zero, mul_zero, sub_zero, add_zero]
  intro w v h0 h1 h2 h3
  have hv0 : baseCoordinates v = 0 := by simp [baseCoordinates, h0, h1]
  change F w v + omegaReal * R w v = _
  rw [hrot w v h0 h1 h2 h3, hF, hv0, map_zero, mul_zero, sub_zero, ← homegaReal]
  ring

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ν : ℕ), 0 < ν → ∀ (C : AdaptedNormalChart G)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let U := uniformizingSource G ν C
    let T := OffAxisSource (G := G) ν C
    let D := uniformizingMap G ν C
    let H := fun w : Model 4 => (b (D w)).comp
      ((uniformizingDerivative G ν C w).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let b' := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' W) →
    (∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (D w) (uniformizingDerivative G ν C w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B w v)) →
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ (ell : ℕ) (omegaReal : ℝ), (ν : ℝ) * omegaReal = (ell : ℝ) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (z : T) (v : Model 4),
      η (coverPoint ν C z) (coverTangent ν C z v) =
        χ (normalRadius z.val) * ((ν : ℝ) * angularCoefficient z.val v +
          A (baseCoordinates z.val) (baseCoordinates v))) →
    let read := fun (z : T) (v : Model 4) =>
      b' (coverPoint ν C z) (coverTangent ν C z v) -
        omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v
    ∃ c : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ c U ∧
      (∀ (z : T) (v : Model 4), c z.val v = read z v) ∧
      (∀ z : T, ∀ v, c z.val v - (ell : ℝ) * angularCoefficient z.val v =
        ((b' (coverPoint ν C z) - omegaReal • η (coverPoint ν C z)).comp
          (coverTangent ν C z)) v) ∧
      (∀ z : T, χ (normalRadius z.val) = 0 → ∀ v,
        c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v) ∧
      (∀ z : T, normalRadius z.val ≤ ρ / 2 → ∀ v,
        c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) -
          omegaReal * A (baseCoordinates z.val) (baseCoordinates v)) ∧
      ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => c p.1 p.2)
        (Prod.fst ⁻¹' U) ∧
      (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
        ContDiffOn ℝ ∞ (fun w => c w (V w)) U) ∧
      (∀ p : Model 4 → Model 4, ∀ S : Set (Model 4),
        ContDiffOn ℝ ∞ p S → MapsTo p S U →
        ∀ L : Model 4 → Model 4 →L[ℝ] Model 4, ContDiffOn ℝ ∞ L S →
          ContDiffOn ℝ ∞ (fun w => (c (p w)).comp (L w)) S) ∧
      (∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
        (∀ z : T, ∀ v, f z.val v = read z v) →
        EqOn f c U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] c ∧
          ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n c w) ∧
      ∃ bHat F : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ bHat U ∧ ContDiffOn ℝ ∞ F U ∧
        (∀ w, normalProjection w = 0 → bHat w = B w) ∧
        (∀ w, normalProjection w ≠ 0 → bHat w = H w) ∧
        (∀ w v, F w v = bHat w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
        (∀ w v, c w v = F w v + omegaReal * ((1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)))) ∧
        (∀ w, normalRadius w ≤ ρ / 2 → c w = F w) ∧
        (∀ w, normalRadius w < ρ / 2 →
          c =ᶠ[𝓝 w] F ∧ ∀ n : ℕ, iteratedFDeriv ℝ n c w = iteratedFDeriv ℝ n F w) ∧
        (∀ w, χ (normalRadius w) = 0 → ∀ v,
          c w v = bHat w v + (ell : ℝ) * angularCoefficient w v) ∧
        ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z →
          (∀ᶠ w in 𝓝 z, ∀ v, c w v = bHat w v + (ell : ℝ) * angularCoefficient w v) ∧
          ∀ v : Model 4, ∀ n : ℕ,
            iteratedFDeriv ℝ n (fun w => c w v) z =
              iteratedFDeriv ℝ n
                (fun w => bHat w v + (ell : ℝ) * angularCoefficient w v) z) ∧
        (∀ z ∈ U, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ U ∧ baseCoordinates w ∈ W ∧ normalRadius w < ρ / 2 ∧
              ∀ v, c w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
        (∀ z ∈ U, normalProjection z = 0 → ∀ v : Model 4, ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => c w v) z =
            iteratedFDeriv ℝ n
              (fun w => B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) z) ∧
        ((∀ w u, B w (normalInclusion u) = 0) →
          ∀ z ∈ U, normalProjection z = 0 → ∀ᶠ w in 𝓝 z,
            ∀ u, c w (normalInclusion u) = 0) ∧
        (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = w 2 → v 3 = w 3 →
          c w v = bHat w v) ∧
        ∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = -w 3 → v 3 = w 2 →
          c w v = bHat w v + (ell : ℝ) * (1 - χ (normalRadius w)) := theActualReferenceCoverCovectorExtendsAcrossTheNormalAxis

end KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCoverCovectorExtendsAcrossTheNormalAxis
