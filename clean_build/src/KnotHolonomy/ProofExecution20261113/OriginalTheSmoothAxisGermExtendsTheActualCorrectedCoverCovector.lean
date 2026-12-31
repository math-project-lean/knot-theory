import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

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
open KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmoothAxisGermExtendsTheActualCorrectedCoverCovector

-- The same linear map acts on points and on the vector argument of A.
private def firstPair : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem firstPair_normal (v : Model 2) :
    firstPair (normalInclusion v) = 0 := by
  change baseCoordinates (normalInclusion v) = 0
  simp [baseCoordinates, normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem joint_evaluation
    (U : Set (Model 4)) (f : Model 4 → Model 4 →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => f p.1 p.2)
      (Prod.fst ⁻¹' U) := by
  have hp : ContDiffOn ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4)
      (Prod.fst ⁻¹' U) := contDiff_fst.contDiffOn
  have hq : ContDiffOn ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4)
      (Prod.fst ⁻¹' U) := contDiff_snd.contDiffOn
  exact (hf.comp hp (fun _ hx => hx)).clm_apply hq

-- No values of the possibly singular pullback on the axis are used.
-- The full closed ball survives the gluing, so the germ of every jet
-- can be read using the same smooth model B.
private theorem glue_on_chart
    (U T : Set (Model 4)) (hT : IsOpen T)
    (hmem : ∀ w, w ∈ T ↔ w ∈ U ∧ normalProjection w ≠ 0)
    (H : Model 4 → Model 4 →L[ℝ] ℝ)
    (hH : ContDiffOn ℝ ∞ H T)
    (W : Set (Model 2)) (hW : IsOpen W)
    (B : Model 4 → Model 4 →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' W))
    (hballs : ∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → H w = B w)) :
    ∃ f : Model 4 → Model 4 →L[ℝ] ℝ,
      (∀ w, normalProjection w = 0 → f w = B w) ∧
      (∀ w, normalProjection w ≠ 0 → f w = H w) ∧
      ContDiffOn ℝ ∞ f U ∧
      (∀ z ∈ U, normalProjection z = 0 →
        f =ᶠ[𝓝 z] B ∧
        (∀ n : ℕ, iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n B z) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
          w ∈ U ∧ baseCoordinates w ∈ W ∧ f w = B w) ∧
      ∀ z ∈ T, f =ᶠ[𝓝 z] H ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n H z := by
  classical
  let f := fun w : Model 4 => if normalProjection w = 0 then B w else H w
  have ha (w : Model 4) (h : normalProjection w = 0) : f w = B w := ite_eq_left h
  have ho (w : Model 4) (h : normalProjection w ≠ 0) : f w = H w := ite_eq_right h
  have hbase : Continuous baseCoordinates := firstPair.continuous
  have hpre : IsOpen (baseCoordinates ⁻¹' W) := hW.preimage hbase
  have haxis (z : Model 4) (hz : z ∈ U) (hn : normalProjection z = 0) :
      f =ᶠ[𝓝 z] B ∧ ContDiffAt ℝ ∞ f z ∧
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧ f w = B w := by
    obtain ⟨r, hr, hball⟩ := hballs z hz hn
    have hmatch (w : Model 4) (hw : w ∈ Metric.closedBall z r) :
        w ∈ U ∧ baseCoordinates w ∈ W ∧ f w = B w := by
      obtain ⟨hu, hw', he⟩ := hball w hw
      refine ⟨hu, hw', ?_⟩
      by_cases h : normalProjection w = 0
      · exact ha w h
      exact (ho w h).trans (he h)
    have hg : f =ᶠ[𝓝 z] B := by
      filter_upwards [Metric.closedBall_mem_nhds z hr] with w hw
      exact (hmatch w hw).2.2
    have hzW : z ∈ baseCoordinates ⁻¹' W :=
      (hmatch z (Metric.mem_closedBall_self hr.le)).2.1
    have hs := hB.contDiffAt (hpre.mem_nhds hzW)
    exact ⟨hg, hs.congr_of_eventuallyEq hg, r, hr, hmatch⟩
  have hoff (z : Model 4) (hz : z ∈ T) : f =ᶠ[𝓝 z] H := by
    filter_upwards [hT.mem_nhds hz] with w hw
    exact ho w ((hmem w).mp hw).2
  refine ⟨f, ha, ho, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hn : normalProjection z = 0
    · exact (haxis z hz hn).2.1.contDiffWithinAt
    have ht := (hmem z).mpr ⟨hz, hn⟩
    have hs := hH.contDiffAt (hT.mem_nhds ht)
    exact (hs.congr_of_eventuallyEq (hoff z ht)).contDiffWithinAt
  · intro z hz hn
    obtain ⟨hg, _hs, hball⟩ := haxis z hz hn
    exact ⟨hg, fun n => (hg.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds, hball⟩
  intro z hz
  have hg := hoff z hz
  exact ⟨hg, fun n => (hg.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

-- The correction is a genuine continuous linear map in the vector
-- argument. Its restriction to the normal plane vanishes identically.
private theorem horizontal_correction
    (U : Set (Model 4)) (f : Model 4 → Model 4 →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) (omegaCoeff : ℝ) :
    ∃ F : Model 4 → Model 4 →L[ℝ] ℝ,
      (∀ w v, F w v = f w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) ∧
      ContDiffOn ℝ ∞ F U ∧
      ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 =>
        f p.1 p.2 - omegaCoeff * A (baseCoordinates p.1) (baseCoordinates p.2))
        (Prod.fst ⁻¹' U) ∧
      (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
        ContDiffOn ℝ ∞ (fun w =>
          f w (V w) - omegaCoeff * A (baseCoordinates w) (baseCoordinates (V w))) U) ∧
      ∀ w v, F w (normalInclusion v) = f w (normalInclusion v) := by
  let P := fun w : Model 4 => (A (firstPair w)).comp firstPair
  let F := fun w => f w - omegaCoeff • P w
  have hconst : ContDiff ℝ ∞ (fun _ : Model 4 => firstPair) := contDiff_const
  have hP : ContDiff ℝ ∞ P := (hA.comp firstPair.contDiff).clm_comp hconst
  have hF : ContDiffOn ℝ ∞ F U := hf.sub (hP.const_smul omegaCoeff).contDiffOn
  have hread (w v : Model 4) :
      F w v = f w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v) := by
    change f w v - omegaCoeff • A (firstPair w) (firstPair v) =
      f w v - omegaCoeff * A (firstPair w) (firstPair v)
    rw [smul_eq_mul]
  refine ⟨F, hread, hF, ?_, ?_, ?_⟩
  · apply (joint_evaluation U F hF).congr
    intro p _hp
    exact (hread p.1 p.2).symm
  · intro V hV
    apply (hF.clm_apply hV).congr
    intro w _hw
    exact (hread w (V w)).symm
  intro w v
  rw [hread]
  change f w (normalInclusion v) -
    omegaCoeff * A (firstPair w) (firstPair (normalInclusion v)) = f w (normalInclusion v)
  rw [firstPair_normal, map_zero, mul_zero, sub_zero]

/-- A single covector on the entire model extends the given cover read.
The smoothness and uniqueness conclusions concern the original chart
source. Both the form and its horizontal correction retain all axis jets
determined by their germs on this source. -/
theorem theSmoothAxisGermExtendsTheActualCorrectedCoverCovector :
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
    let c := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' W) →
    (∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (D w) (uniformizingDerivative G ν C w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B w v)) →
    ∃ bHat : Model 4 → Model 4 →L[ℝ] ℝ,
      (∀ w, normalProjection w = 0 → bHat w = B w) ∧
      (∀ w, normalProjection w ≠ 0 → bHat w = H w) ∧
      ContDiffOn ℝ ∞ bHat U ∧
      ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => bHat p.1 p.2)
        (Prod.fst ⁻¹' U) ∧
      (∀ z ∈ U, normalProjection z = 0 →
        bHat =ᶠ[𝓝 z] B ∧
        (∀ n : ℕ, iteratedFDeriv ℝ n bHat z = iteratedFDeriv ℝ n B z) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
          w ∈ U ∧ baseCoordinates w ∈ W ∧ bHat w = B w) ∧
      (∀ z : T, bHat =ᶠ[𝓝 z.val] H ∧
        bHat z.val = (c (coverPoint ν C z)).comp (coverTangent ν C z) ∧
        (∀ v, bHat z.val v = c (coverPoint ν C z) (coverTangent ν C z v)) ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n bHat z.val = iteratedFDeriv ℝ n H z.val) ∧
      (∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
        (∀ z : T, ∀ v, f z.val v = c (coverPoint ν C z) (coverTangent ν C z v)) →
        EqOn f bHat U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] bHat ∧
          ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n bHat w) ∧
      ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A → ∀ omegaCoeff : ℝ,
      ∃ F : Model 4 → Model 4 →L[ℝ] ℝ,
        (∀ w v, F w v = bHat w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) ∧
        ContDiffOn ℝ ∞ F U ∧
        ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 =>
          bHat p.1 p.2 - omegaCoeff * A (baseCoordinates p.1) (baseCoordinates p.2))
          (Prod.fst ⁻¹' U) ∧
        (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
          ContDiffOn ℝ ∞ (fun w =>
            bHat w (V w) - omegaCoeff * A (baseCoordinates w) (baseCoordinates (V w))) U) ∧
        (∀ w v, F w (normalInclusion v) = bHat w (normalInclusion v)) ∧
        (∀ z ∈ U, normalProjection z = 0 →
          (∀ v, F z v = B z v - omegaCoeff * A (baseCoordinates z) (baseCoordinates v)) ∧
          ∀ᶠ w in 𝓝 z, ∀ v,
            F w v = B w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) ∧
        (∀ z ∈ U, normalProjection z = 0 → ∀ v : Model 4, ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => F w v) z =
            iteratedFDeriv ℝ n
              (fun w => B w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) z) ∧
        ((∀ w v, B w (normalInclusion v) = 0) →
          ∀ z ∈ U, normalProjection z = 0 →
            ∀ᶠ w in 𝓝 z, ∀ v, F w (normalInclusion v) = 0) ∧
        (∀ z : T, ∀ v, F z.val v =
          c (coverPoint ν C z) (coverTangent ν C z v) -
            omegaCoeff * A (baseCoordinates z.val) (baseCoordinates v)) ∧
        (∀ w ∈ U, normalProjection w ≠ 0 → ∀ v, F w v =
          b (D w) (uniformizingDerivative G ν C w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) -
              omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) ∧
        ∀ f : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn f U →
          (∀ z : T, ∀ v, f z.val v =
            c (coverPoint ν C z) (coverTangent ν C z v) -
              omegaCoeff * A (baseCoordinates z.val) (baseCoordinates v)) →
          EqOn f F U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] F ∧
            ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n F w := by
  intro K d G ν hν C b hb U T D H j c W hW B hB hballs
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨_hU, hT, _hd, hmem, _hD, _hc, hH, _hjoint, _hfield, hread,
      _hcancel, hcover, hunique⟩ :=
    theAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover G ν hν C b hb
  have hmatch : ∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → H w = B w) := by
    intro z hz hn
    obtain ⟨r, hr, hs⟩ := hballs z hz hn
    refine ⟨r, hr, ?_⟩
    intro w hw
    obtain ⟨hu, hw', he⟩ := hs w hw
    refine ⟨hu, hw', ?_⟩
    intro hn'
    apply ContinuousLinearMap.ext
    intro v
    exact (hread w v).trans (he hn' v)
  obtain ⟨bHat, ha, ho, hs, hgerm, hpunct⟩ :=
    glue_on_chart U T hT hmem H hH W hW B hB hmatch
  have hactual (z : T) :
      bHat z.val = (c (coverPoint ν C z)).comp (coverTangent ν C z) := by
    have hn := ((hmem z.val).mp z.property).2
    exact (ho z.val hn).trans (hcover z).2.2.1
  have heval (z : T) (v : Model 4) :
      bHat z.val v = c (coverPoint ν C z) (coverTangent ν C z v) :=
    DFunLike.congr_fun (hactual z) v
  refine ⟨bHat, ha, ho, hs, joint_evaluation U bHat hs, hgerm, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨hg, hjets⟩ := hpunct z.val z.property
    exact ⟨hg, hactual z, heval z, hjets⟩
  · intro f hf he
    apply hunique f bHat hf hs.continuousOn
    intro z v
    exact (he z v).trans (heval z v).symm
  intro A hA omegaCoeff
  obtain ⟨F, hF, hsF, hj, hV, hnormal⟩ :=
    horizontal_correction U bHat hs A hA omegaCoeff
  have hcorrect (z : T) (v : Model 4) :
      F z.val v = c (coverPoint ν C z) (coverTangent ν C z v) -
        omegaCoeff * A (baseCoordinates z.val) (baseCoordinates v) := by
    rw [hF, heval]
  refine ⟨F, hF, hsF, hj, hV, hnormal, ?_, ?_, ?_, hcorrect, ?_, ?_⟩
  · intro z hz hn
    constructor
    · intro v
      rw [hF, ha z hn]
    filter_upwards [(hgerm z hz hn).1] with w hw
    intro v
    rw [hF, hw]
  · intro z hz hn v n
    have he : (fun w => F w v) =ᶠ[𝓝 z]
        (fun w => B w v - omegaCoeff * A (baseCoordinates w) (baseCoordinates v)) := by
      filter_upwards [(hgerm z hz hn).1] with w hw
      rw [hF, hw]
    exact (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  · intro hzero z hz hn
    filter_upwards [(hgerm z hz hn).1] with w hw
    intro v
    rw [hnormal, hw, hzero]
  · intro w _hw hn v
    rw [hF, ho w hn, hread]
  intro f hf he
  apply hunique f F hf hsF.continuousOn
  intro z v
  exact (he z v).trans (hcorrect z v).symm

end KnotHolonomy.ProofExecution20261113.OriginalTheSmoothAxisGermExtendsTheActualCorrectedCoverCovector
