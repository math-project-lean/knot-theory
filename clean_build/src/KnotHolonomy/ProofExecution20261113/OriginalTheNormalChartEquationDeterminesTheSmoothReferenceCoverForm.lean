import KnotHolonomy.ProofExecution20261113.OriginalCoveredAngularCutoffHasItsSmoothCompatibleResidual
import KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCoverCovectorExtendsAcrossTheNormalAxis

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
open KnotHolonomy.ProofExecution20261113.OriginalCoveredAngularCutoffHasItsSmoothCompatibleResidual
open KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCoverCovectorExtendsAcrossTheNormalAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNormalChartEquationDeterminesTheSmoothReferenceCoverForm

private abbrev Form := Model 4 →L[ℝ] ℝ

/-- Uniqueness in the corrected equation can equally be tested after
subtracting the angular charge. The comparison works with a moving
vector argument without any regularity of that argument. -/
private theorem compareOnVectors
    (U T : Set (Model 4)) (c : Model 4 → Form)
    (raw charge : T → Model 4 → ℝ)
    (hu : ∀ f : Model 4 → Form, ContinuousOn f U →
      (∀ z : T, ∀ v, f z.val v = raw z v + charge z v) →
      ∀ z ∈ U, f =ᶠ[𝓝 z] c)
    (f : Model 4 → Form) (hf : ContinuousOn f U)
    (he : ∀ z : T, ∀ v, f z.val v - charge z v = raw z v)
    (z : Model 4) (hz : z ∈ U) (V : Model 4 → Model 4) (n : ℕ) :
    iteratedFDeriv ℝ n (fun w => f w (V w)) z =
      iteratedFDeriv ℝ n (fun w => c w (V w)) z := by
  have heq : f =ᶠ[𝓝 z] c :=
    hu f hf (fun y v => sub_eq_iff_eq_add.mp (he y v)) z hz
  have hv : (fun w => f w (V w)) =ᶠ[𝓝 z] (fun w => c w (V w)) := by
    filter_upwards [heq] with w hw
    exact DFunLike.congr_fun hw (V w)
  exact (hv.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds

/-- Both the pointed Taylor data and the recovered ambient form are
controlled by the *same* ball, uniformly in the test direction. -/
private theorem axisGerms
    (B c : Model 4 → Form) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (omegaReal ρ : ℝ) (z : Model 4)
    (hb : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
      normalRadius w < ρ / 2 ∧
        ∀ v, c w v = B w v - omegaReal * A (baseCoordinates w) (baseCoordinates v)) :
    (∀ V : Model 4 → Model 4,
      (fun w => c w (V w)) =ᶠ[𝓝 z]
        (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) ∧
      ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w (V w)) z =
        iteratedFDeriv ℝ n
          (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) z) ∧
    ∀ R : Model 4 → Form,
      (∀ w, normalRadius w ≤ ρ / 2 → ∀ v,
        R w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v)) →
      (fun w => c w - R w) =ᶠ[𝓝 z] B ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w - R w) z =
          iteratedFDeriv ℝ n B z := by
  obtain ⟨r, hr, hball⟩ := hb
  have hm := Metric.closedBall_mem_nhds z hr
  constructor
  · intro V
    have he : (fun w => c w (V w)) =ᶠ[𝓝 z]
        (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) := by
      filter_upwards [hm] with w hw
      exact (hball w hw).2 (V w)
    exact ⟨he, fun n => (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩
  intro R hR
  have he : (fun w => c w - R w) =ᶠ[𝓝 z] B := by
    filter_upwards [hm] with w hw
    obtain ⟨hsmall, hval⟩ := hball w hw
    apply ContinuousLinearMap.ext
    intro v
    change c w v - R w v = B w v
    rw [hval v, hR w hsmall.le v, neg_mul, sub_neg_eq_add, sub_add_cancel]
  exact ⟨he, fun n => (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

/-- Subtracting a globally smooth residual is inverse to correcting
the off-axis readout, also for competing continuous extensions. -/
private theorem recoverAmbient
    (U T : Set (Model 4)) (c R : Model 4 → Form) (baseForm : T → Form)
    (hc : ContDiffOn ℝ ∞ c U) (hR : ContDiff ℝ ∞ R)
    (hs : ∀ z : T, ∀ v, c z.val v = baseForm z v + R z.val v)
    (hu : ∀ f : Model 4 → Form, ContinuousOn f U →
      (∀ z : T, ∀ v, f z.val v = c z.val v) → EqOn f c U) :
    ContDiffOn ℝ ∞ (fun w => c w - R w) U ∧
    (∀ z : T, c z.val - R z.val = baseForm z) ∧
    ∀ g : Model 4 → Form, ContinuousOn g U →
      (∀ z : T, g z.val = baseForm z) → EqOn g (fun w => c w - R w) U := by
  refine ⟨hc.sub hR.contDiffOn, ?_, ?_⟩
  · intro z
    apply ContinuousLinearMap.ext
    intro v
    change c z.val v - R z.val v = baseForm z v
    exact sub_eq_iff_eq_add.mpr (hs z v)
  intro g hg he
  have hmatch (z : T) (v : Model 4) : (g z.val + R z.val) v = c z.val v := by
    change g z.val v + R z.val v = c z.val v
    rw [he z, hs z v]
  have hsum := hu (fun w => g w + R w) (hg.add hR.continuous.continuousOn) hmatch
  intro w hw
  exact eq_sub_iff_add_eq.mpr (hsum hw)

/-- In a horizontal chart the vertical component is flat along every
approach to a point of the axis. No tangent condition on p is needed. -/
private theorem normalJets
    (c : Model 4 → Form) (z : Model 4)
    (hvan : ∀ᶠ w in 𝓝 z, ∀ u, c w (normalInclusion u) = 0)
    (p : Model 4 → Model 4) (y : Model 4) (hp : Tendsto p (𝓝 y) (𝓝 z))
    (V : Model 4 → Model 2) :
    (fun w => c (p w) (normalInclusion (V w))) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) ∧
    ∀ n : ℕ, iteratedFDeriv ℝ n
      (fun w => c (p w) (normalInclusion (V w))) y =
        iteratedFDeriv ℝ n (fun _ : Model 4 => (0 : ℝ)) y := by
  have he : (fun w => c (p w) (normalInclusion (V w))) =ᶠ[𝓝 y]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hp.eventually hvan] with w hw
    exact hw (V w)
  exact ⟨he, fun n => (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

theorem theNormalChartEquationDeterminesTheSmoothReferenceCoverForm :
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
    (∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    let a := fun q : Complement G => b' q - omegaReal • η q
    let read := fun (z : T) (v : Model 4) =>
      a (coverPoint ν C z) (coverTangent ν C z v) +
        (ell : ℝ) * angularCoefficient z.val v
    ∃ c : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ c U ∧
      (∀ (z : T) (v : Model 4), c z.val v = read z v) ∧
      (∀ (z : T) (v : Model 4),
        η (coverPoint ν C z) (coverTangent ν C z v) =
          χ (normalRadius z.val) * ((ν : ℝ) * angularCoefficient z.val v +
            A (baseCoordinates z.val) (baseCoordinates v))) ∧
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
      (∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
        (∀ z : T, ∀ v,
          f z.val v - (ell : ℝ) * angularCoefficient z.val v =
            a (coverPoint ν C z) (coverTangent ν C z v)) →
        ∀ z ∈ U, ∀ V : Model 4 → Model 4, ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => f w (V w)) z =
            iteratedFDeriv ℝ n (fun w => c w (V w)) z) ∧
      (∀ z ∈ U, normalProjection z = 0 →
        ∀ V : Model 4 → Model 4,
          (fun w => c w (V w)) =ᶠ[𝓝 z]
            (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) ∧
          ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w (V w)) z =
            iteratedFDeriv ℝ n
              (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) z) ∧
      ((∀ w u, B w (normalInclusion u) = 0) →
        ∀ z ∈ U, normalProjection z = 0 →
          ∀ p : Model 4 → Model 4, ∀ y : Model 4, Tendsto p (𝓝 y) (𝓝 z) →
            ∀ V : Model 4 → Model 2,
              (fun w => c (p w) (normalInclusion (V w))) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) ∧
              ∀ n : ℕ, iteratedFDeriv ℝ n
                (fun w => c (p w) (normalInclusion (V w))) y =
                  iteratedFDeriv ℝ n (fun _ : Model 4 => (0 : ℝ)) y) ∧
      ((∀ t, ρ ≤ t → χ t = 0) →
        ∃ R : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiff ℝ ∞ R ∧
          (∀ w v, R w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v) +
            omegaReal * (1 - χ (normalRadius w)) *
              ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v))) ∧
          (∀ (z : T) (v : Model 4),
            c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) + R z.val v) ∧
          (∀ w, normalRadius w ≤ ρ / 2 → ∀ v,
            R w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
          (∀ w, ρ ≤ normalRadius w → ∀ v,
            R w v = (ell : ℝ) * angularCoefficient w v) ∧
          ContDiffOn ℝ ∞ (fun w => c w - R w) U ∧
          (∀ (z : T), c z.val - R z.val =
            (b' (coverPoint ν C z)).comp (coverTangent ν C z)) ∧
          (∀ z ∈ U, normalProjection z = 0 →
            (fun w => c w - R w) =ᶠ[𝓝 z] B ∧
              ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w - R w) z =
                iteratedFDeriv ℝ n B z) ∧
          ∀ g : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn g U →
            (∀ z : T, g z.val = (b' (coverPoint ν C z)).comp (coverTangent ν C z)) →
            EqOn g (fun w => c w - R w) U) ∧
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
    ell omegaReal hω η hη a read
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hpull, hresidual⟩ :=
    coveredAngularCutoffHasItsSmoothCompatibleResidual G ν hν C A χ η hη
  obtain ⟨c, hc, hread, hsub, houter, hinner, hjoint, hfield, hcomp, huniq,
    bHat, F, hbHat, hF, haxis, hoff, hFval, hcval, hnear, hgerm, hzero, hfar,
    hball, hjet, hnormal, hradial, hturn⟩ :=
    theActualReferenceCoverCovectorExtendsAcrossTheNormalAxis G ν hν C b hb W hW B hB
      hballs A hA ρ hρ χ hχ hone ell omegaReal hω η hpull
  have he (z : T) (v : Model 4) : c z.val v = read z v :=
    sub_eq_iff_eq_add.mp (hsub z v)
  have hg (z : Model 4) (hz : z ∈ U) (hn : normalProjection z = 0) :=
    axisGerms B c A omegaReal ρ z (by
      obtain ⟨r, hr, hrb⟩ := hball z hz hn
      exact ⟨r, hr, fun w hw => (hrb w hw).2.2⟩)
  refine ⟨c, hc, he, hpull, hsub, houter, hinner, hjoint, hfield, hcomp, huniq,
    ?_, fun z hz hn => (hg z hz hn).1,
    fun hBzero z hz hn => normalJets c z (hnormal hBzero z hz hn),
    ?_, bHat, F, hbHat, hF, haxis, hoff,
    hFval, hcval, hnear, hgerm, hzero, hfar, hball, hjet, hnormal, hradial, hturn⟩
  · refine compareOnVectors U T c
      (fun z v => a (coverPoint ν C z) (coverTangent ν C z v))
      (fun z v => (ell : ℝ) * angularCoefficient z.val v) ?_
    intro f hf hfread z hz
    exact ((huniq f hf hfread).2 z hz).1
  intro hout
  obtain ⟨_hnearη, _hfarη, R, hR, hRoff, hRnear, _hhorizontal, _hlocal,
    hRfar, hRsmooth⟩ := (hresidual ell omegaReal hω).2 ρ hρ hone hout
  have hs (z : T) (v : Model 4) :
      c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) + R z.val v := by
    rw [hread z v, hRoff z v]
    change b' (coverPoint ν C z) (coverTangent ν C z v) -
        omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v = _
    rw [neg_mul, sub_eq_add_neg, add_assoc]
  obtain ⟨hsmooth, hplain, hunique⟩ := recoverAmbient U T c R
    (fun z => (b' (coverPoint ν C z)).comp (coverTangent ν C z))
    hc (hRsmooth hχ hA) hs (by
      intro f hf hfc
      exact (huniq f hf (fun z v => (hfc z v).trans (hread z v))).1)
  exact ⟨R, hRsmooth hχ hA, hR, hs, hRnear, hRfar, hsmooth, hplain,
    fun z hz hn => (hg z hz hn).2 R hRnear, hunique⟩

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
    (∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    let a := fun q : Complement G => b' q - omegaReal • η q
    let read := fun (z : T) (v : Model 4) =>
      a (coverPoint ν C z) (coverTangent ν C z v) +
        (ell : ℝ) * angularCoefficient z.val v
    ∃ c : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ c U ∧
      (∀ (z : T) (v : Model 4), c z.val v = read z v) ∧
      (∀ (z : T) (v : Model 4),
        η (coverPoint ν C z) (coverTangent ν C z v) =
          χ (normalRadius z.val) * ((ν : ℝ) * angularCoefficient z.val v +
            A (baseCoordinates z.val) (baseCoordinates v))) ∧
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
      (∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
        (∀ z : T, ∀ v,
          f z.val v - (ell : ℝ) * angularCoefficient z.val v =
            a (coverPoint ν C z) (coverTangent ν C z v)) →
        ∀ z ∈ U, ∀ V : Model 4 → Model 4, ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => f w (V w)) z =
            iteratedFDeriv ℝ n (fun w => c w (V w)) z) ∧
      (∀ z ∈ U, normalProjection z = 0 →
        ∀ V : Model 4 → Model 4,
          (fun w => c w (V w)) =ᶠ[𝓝 z]
            (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) ∧
          ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w (V w)) z =
            iteratedFDeriv ℝ n
              (fun w => B w (V w) - omegaReal * A (baseCoordinates w) (baseCoordinates (V w))) z) ∧
      ((∀ w u, B w (normalInclusion u) = 0) →
        ∀ z ∈ U, normalProjection z = 0 →
          ∀ p : Model 4 → Model 4, ∀ y : Model 4, Tendsto p (𝓝 y) (𝓝 z) →
            ∀ V : Model 4 → Model 2,
              (fun w => c (p w) (normalInclusion (V w))) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) ∧
              ∀ n : ℕ, iteratedFDeriv ℝ n
                (fun w => c (p w) (normalInclusion (V w))) y =
                  iteratedFDeriv ℝ n (fun _ : Model 4 => (0 : ℝ)) y) ∧
      ((∀ t, ρ ≤ t → χ t = 0) →
        ∃ R : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiff ℝ ∞ R ∧
          (∀ w v, R w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v) +
            omegaReal * (1 - χ (normalRadius w)) *
              ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v))) ∧
          (∀ (z : T) (v : Model 4),
            c z.val v = b' (coverPoint ν C z) (coverTangent ν C z v) + R z.val v) ∧
          (∀ w, normalRadius w ≤ ρ / 2 → ∀ v,
            R w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
          (∀ w, ρ ≤ normalRadius w → ∀ v,
            R w v = (ell : ℝ) * angularCoefficient w v) ∧
          ContDiffOn ℝ ∞ (fun w => c w - R w) U ∧
          (∀ (z : T), c z.val - R z.val =
            (b' (coverPoint ν C z)).comp (coverTangent ν C z)) ∧
          (∀ z ∈ U, normalProjection z = 0 →
            (fun w => c w - R w) =ᶠ[𝓝 z] B ∧
              ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => c w - R w) z =
                iteratedFDeriv ℝ n B z) ∧
          ∀ g : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn g U →
            (∀ z : T, g z.val = (b' (coverPoint ν C z)).comp (coverTangent ν C z)) →
            EqOn g (fun w => c w - R w) U) ∧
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
          c w v = bHat w v + (ell : ℝ) * (1 - χ (normalRadius w)) := theNormalChartEquationDeterminesTheSmoothReferenceCoverForm

end KnotHolonomy.ProofExecution20261113.OriginalTheNormalChartEquationDeterminesTheSmoothReferenceCoverForm
