import KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightSeparatesThePlateauFromThePuncturedRadius
import KnotHolonomy.ProofExecution20261113.OriginalAxisAndPhysicalHeightCutoffsReadTheSameCompactKappa
import Mathlib.Geometry.Manifold.Algebra.Monoid

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 62000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

open Module KnotHolonomy.FullContracts20261013.ASDSectors
open scoped MeasureTheory Matrix.Norms.Elementwise Bundle
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition
open KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
open KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalSinglePlaneCurvatureSuppliesTheCutoffKappa
open OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds

open OriginalPhysicalHeightSeparatesThePlateauFromThePuncturedRadius
open OriginalAxisAndPhysicalHeightCutoffsReadTheSameCompactKappa

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedRadialShellReadsTheActualCompactKappa

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- For the actual open complement, a constant germ makes the entire
continuous linear map vanish. -/
private theorem constant_jet (G : Completion.Geometry disk)
    (f : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (c : ℝ) (h : f =ᶠ[𝓝 q] fun _ => c) :
    mvfderiv (𝓡 4) f q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  unfold mvfderiv
  rw [h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))]
  simp only [mfderiv_const, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero]

/-- Chain rule for the decreasing cutoff. The minus sign comes from
subtracting the profile from one. All tangent vectors here are tangent
to the complement, with no identification by a chosen chart. -/
private theorem radial_jet (G : Completion.Geometry disk)
    (R ψ : ASDGeometry.Complement G → ℝ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (q : ASDGeometry.Complement G)
    (hr : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ R q)
    (he : ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) :
    mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
    ∀ v : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v := by
  let g : ℝ → ℝ := fun t => 1 - χ t
  have hder : HasDerivAt g (-deriv χ (R q)) (R q) :=
    (hχ.differentiable (by simp) (R q)).hasDerivAt.const_sub 1
  have heq : ψ =ᶠ[𝓝 q] g ∘ R := he
  have hjet : mvfderiv (𝓡 4) ψ q = mvfderiv (𝓡 4) (g ∘ R) q := by
    unfold mvfderiv
    rw [heq.eq_of_nhds, heq.mfderiv_eq]
    rfl
  have hval (v : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v := by
    rw [hjet, mvfderiv_comp_apply q hder.differentiableAt.mdifferentiableAt
      (hr.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
    change mvfderiv (𝓡 4) R q v * deriv g (R q) = _
    rw [hder.deriv, mul_comm]
  refine ⟨?_, hval⟩
  apply ContinuousLinearMap.ext
  intro v
  exact hval v

/-- Eliminate both constant regions with strict inequalities. This
requires no special hypothesis on derivatives at either endpoint. -/
private theorem transition_bounds (G : Completion.Geometry disk)
    (R ψ : ASDGeometry.Complement G → ℝ) (χ : ℝ → ℝ)
    (r : ℝ) (hl : ∀ t, 0 ≤ t → t ≤ r / 2 → χ t = 1)
    (hh : ∀ t, r ≤ t → χ t = 0)
    (q : ASDGeometry.Complement G) (hpos : 0 < R q)
    (hr : ContinuousAt R q) (hd : mvfderiv (𝓡 4) ψ q ≠ 0)
    (he : ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) :
    R q ∈ Icc (r / 2) r := by
  constructor
  · by_contra! ht
    have hsmall : ∀ᶠ p in 𝓝 q, R p ∈ Ioo 0 (r / 2) :=
      hr.eventually (Ioo_mem_nhds hpos ht)
    apply hd
    apply constant_jet G ψ q 0
    filter_upwards [hsmall, he] with p hp h
    change ψ p = 1 - χ (R p) at h
    rw [h, hl _ hp.1.le hp.2.le, sub_self]
  · by_contra! ht
    have hlarge : ∀ᶠ p in 𝓝 q, r < R p := hr.eventually (Ioi_mem_nhds ht)
    apply hd
    apply constant_jet G ψ q 1
    filter_upwards [hlarge, he] with p hp h
    change ψ p = 1 - χ (R p) at h
    rw [h, hh _ hp.le, sub_zero]

/-- If the differential is nonzero in the compact sublevel, first
exclude the exterior of the ambient support. On the support, radii
above r also give an identically constant germ, even before the plateau
identity is established. Only now is the uniform lower bound used. -/
private theorem active_germ (G : Completion.Geometry disk)
    (σ : Completion.Ambient disk → ℝ) (U : Set (Completion.Ambient disk))
    (R : ASDGeometry.Complement G → ℝ) (r δ : ℝ) (hrd : r < δ)
    (χ : ℝ → ℝ) (hh : ∀ t, r ≤ t → χ t = 0) :
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    let H := actualCompletedHeight disk
    let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
    (∀ q : P, ι q ∉ tsupport σ → ψ =ᶠ[𝓝 q] fun _ => 1) →
    (∀ q : P, ι q ∈ tsupport σ → ContinuousAt R q) →
    (∀ q : P, ι q ∈ {y | H y ≤ 7 / 4} ∩ tsupport σ → R q < δ → ι q ∈ U) →
    (∀ q : P, ι q ∈ U → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) →
    ∀ q : P, H (ι q) ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
      ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p) := by
  intro P ι H ψ hoff hc hgap hon q hq hd
  have hs : ι q ∈ tsupport σ := by
    by_contra hn
    exact hd (constant_jet G ψ q 1 (hoff q hn))
  have hle : R q ≤ r := by
    by_contra! hlt
    have hlarge : ∀ᶠ p in 𝓝 q, r < R p :=
      (hc q hs).eventually (Ioi_mem_nhds hlt)
    apply hd
    apply constant_jet G ψ q 1
    filter_upwards [hlarge] with p hp
    change 1 - σ (ι p) * χ (R p) = 1
    rw [hh _ hp.le, mul_zero, sub_zero]
  have hu := hgap q ⟨hq, hs⟩ (lt_of_le_of_lt hle hrd)
  refine ⟨hs, hu, ?_⟩
  filter_upwards [hon q hu] with p hp
  change σ (ι p) = 1 at hp
  change 1 - σ (ι p) * χ (R p) = 1 - χ (R p)
  rw [hp, one_mul]

theorem punctured_radial_shell_reads_the_actual_compact_kappa :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : P => H (ι q)
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        let τ := fun q : P => 1 - φ (t q)
        let L := {q : P | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
        ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
          (FA FB : ASDClosedGraph.TwoForm S.bundle),
          ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
          ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
          letI : MeasurableSpace P := borel P
          let κ := nativeSignedCurvatureDifference S A B
          let j := nativeRelativeDerivativeDensity S A B
          let T := originalGlobalNativeRelativeThreeForm S.bundle A B
          let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
            ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
          let line := fun p : P =>
            let J := originalRelativeActualCenterTangentEquiv S.bundle p
            let x := originalRelativeNativeChartCenter p
            let A₀ := originalNativeMatrixColumn S.bundle A p
            let B₀ := originalNativeMatrixColumn S.bundle B p
            ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
              (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
          (∀ p : P, FB p = 0) →
          (∀ p, ι p ∈ V → plane p) →
          (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p →
            FA q = 0 ∧ line q) →
          let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
          (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
          (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
          (∀ p : P, 1 < t p → κ p = 0 ∧ T p = 0 ∧ j ψ p = 0) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) ∧
          (k ≠ 0 → ∃ q ∈ L, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
          ∃ D : Set P, D ⊆ L ∧ (∀ q ∈ D, mvfderiv (𝓡 4) ψ q ≠ 0) ∧
            (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
            k = -(∫ q in D, j ψ q ∂S.measure) ∧
            IntegrableOn (fun q => |j ψ q|) D S.measure ∧
            |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
            (∀ g : P → ℝ, IntegrableOn g D S.measure →
              (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
              |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
            (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) := by
  intro K disk ν omega S hG φ φ' hφ hd hc hbox hlo hhi G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P H sigmaSet ι V Ω hV hAxis hΩ hVΩ R hR hp hlim
  obtain ⟨σ, U, δ, hσ, hb, hs, ho, hsu, hcl, hone, hδ, _, _, _, _, _,
    hon, hgap, _, hprofile, hinner, hshell⟩ :=
    physical_height_separates_the_plateau_from_the_punctured_radius
      G V Ω hV hAxis hΩ hVΩ R hR hp hlim
  refine ⟨σ, U, δ, hσ, hb, hs, ho, hsu, hcl, hone, hδ, ?_⟩
  intro r hr hrd χ hχ hl hh t ψ τ L
  obtain ⟨hψ, hoff⟩ := hprofile χ hχ
  have hi : Continuous ι := continuous_subtype_val
  have hrsm (q : P) (hq : ι q ∈ tsupport σ) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ R q := by
    have hmem : q ∈ ι ⁻¹' Ω := hVΩ (hs hq)
    exact hR.contMDiffAt ((hΩ.preimage hi).mem_nhds hmem)
  have hbounds (h : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (q : P) : ψ q ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₁, h₂⟩ := hb (ι q)
    obtain ⟨h₃, h₄⟩ := h (R q)
    have hmul : σ (ι q) * χ (R q) ≤ 1 := (mul_le_of_le_one_left h₃ h₂).trans h₄
    exact ⟨sub_nonneg.mpr hmul, sub_le_self _ (mul_nonneg h₁ h₃)⟩
  obtain ⟨W, hw, hsw, hwu, hwR⟩ := hinner (r / 2) (half_pos hr)
  have hz (q : P) (hq : ι q ∈ W) : ψ q = 0 := by
    obtain ⟨hpos, hsmall, hunit⟩ := hwR q hq
    change 1 - σ (ι q) * χ (R q) = 0
    rw [hunit, hl _ hpos.le hsmall.le, one_mul, sub_self]
  have hz' (q : P) (hq : ι q ∈ W) : ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0 := by
    refine ⟨hz q hq, constant_jet G ψ q 0 ?_⟩
    filter_upwards [(hw.preimage hi).mem_nhds (show q ∈ ι ⁻¹' W from hq)] with p h
    exact hz p h
  have hchange (q : P) (hq : ψ q ≠ 1) : ι q ∈ V ∧ 0 < R q ∧ R q < r := by
    have hy : ι q ∈ tsupport σ := by
      by_contra hn
      exact hq (hoff q hn).eq_of_nhds
    refine ⟨hs hy, hp q (hVΩ (hs hy)), ?_⟩
    by_contra! hle
    apply hq
    change 1 - σ (ι q) * χ (R q) = 1
    rw [hh _ hle, mul_zero, sub_zero]
  have hactive := active_germ G σ U R r δ hrd χ hh hoff
    (fun q hy => (hrsm q hy).continuousAt) hgap hon
  have hread (q : P) (ht : t q ≤ 7 / 4) (hne : mvfderiv (𝓡 4) ψ q ≠ 0) :
      ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V ∧
      (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
      R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
      mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
      ∀ v : TangentSpace (𝓡 4) q,
        mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v := by
    obtain ⟨hy, hu, he⟩ := hactive q ht hne
    have hpos := hp q (hVΩ (hs hy))
    have hrq := hrsm q hy
    have hbnd := transition_bounds G R ψ χ r hl hh q hpos hrq.continuousAt hne he
    exact ⟨hy, hu, hs hy, hon q hu, hbnd, he, radial_jet G R ψ χ hχ q hrq he⟩
  obtain ⟨hL, _, hLU, hLV, hprops⟩ := hshell r hr hrd 1 (by norm_num)
  have hfull (q : P) (hq : q ∈ L) : ψ q = 1 - χ (R q) ∧
      mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q := by
    obtain ⟨_, hu, hsm, _⟩ := hprops q hq
    have he : ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p) := by
      filter_upwards [hu] with p heq
      change σ (ι p) = 1 at heq
      change 1 - σ (ι p) * χ (R p) = 1 - χ (R p)
      rw [heq, one_mul]
    exact ⟨he.eq_of_nhds, (radial_jet G R ψ χ hχ q hsm he).1⟩
  have hmem (q : P) (ht : t q ≤ 1) (hne : mvfderiv (𝓡 4) ψ q ≠ 0) : q ∈ L := by
    obtain ⟨hy, _, _, _, hrad, _⟩ := hread q (le_trans ht (by norm_num)) hne
    exact ⟨ht, hy, hrad⟩
  obtain ⟨hτ, hprod, hnear, hfar, hcompact, hjet, hκ⟩ :=
    axis_and_physical_height_cutoffs_read_the_same_compact_kappa
      S hG φ φ' hφ hd hc hbox hlo hhi ψ hψ ⟨W, hw, hsw, hz⟩
  refine ⟨hψ, hbounds, ⟨W, hw, hsw, hwu, hz'⟩, hchange, hread, hL, hLU, hLV,
    hfull, hτ, hprod, hnear, hfar, hcompact, hjet, ?_⟩
  intro A B FA FB hFA hFB κ j T plane line hflat hplane hline k
  let _ : MeasurableSpace P := borel P
  have hπ (q : P) (hq : ψ q ≠ 1) : plane q := hplane q (hchange q hq).1
  obtain ⟨hkzero, htzero, hout, hkc, hjc, hiκ, hmul, hij, hk, hjzero, _, hrest⟩ :=
    hκ A B FA FB hFA hFB hflat hπ hline
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, hwitness, hrestrict⟩ := hrest
  let B₀ := {q : P | t q ≤ 1 ∧ ι q ∉ Z}
  have hdiff (q : P) (hq : q ∈ B₀) (hn : q ∉ L) : mvfderiv (𝓡 4) ψ q = 0 := by
    by_contra he
    exact hn (hmem q hq.1 he)
  let D := {q : P | q ∈ B₀ ∧ q ∈ L ∧ mvfderiv (𝓡 4) ψ q ≠ 0}
  obtain ⟨hdz, hdi, hdk, hda, hbound, hmajor, hpositive, hlz, hli, hlk⟩ :=
    hrestrict L hdiff
  have hsup : tsupport (j ψ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro q hq
    by_contra hn
    exact hq (hlz q hn)
  refine ⟨hkzero, htzero, hout, hkc, hjc, hiκ, hmul, hij, hk, hjzero,
    hsup, hlz, hli, hlk, ?_, D, fun _ hq => hq.2.1, fun _ hq => hq.2.2,
    hdz, hdi, hdk, hda, hbound, hmajor, hpositive⟩
  intro hn
  obtain ⟨q, hq, hne, ht, hj⟩ := hwitness hn
  exact ⟨q, hmem q hq.1 hne, hne, ht, hj⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (φ φ' : ℝ → ℝ),
    ContDiff ℝ ∞ φ → (∀ t, HasDerivAt φ (φ' t) t) → Continuous φ' →
    (∀ t, φ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, φ t = 0 ∧ φ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, φ t = 1 ∧ φ' t = 0) →
    let G := S.completion
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x, r ≤ x → χ x = 0) →
        let t := fun q : P => H (ι q)
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        let τ := fun q : P => 1 - φ (t q)
        let L := {q : P | t q ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        ((∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → ∀ q, ψ q ∈ Icc (0 : ℝ) 1) ∧
        (∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, ψ q ≠ 1 → ι q ∈ V ∧ 0 < R q ∧ R q < r) ∧
        (∀ q : P, t q ≤ 7 / 4 → mvfderiv (𝓡 4) ψ q ≠ 0 →
          ι q ∈ tsupport σ ∧ ι q ∈ U ∧ ι q ∈ V ∧
          (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          R q ∈ Icc (r / 2) r ∧ (ψ =ᶠ[𝓝 q] fun p => 1 - χ (R p)) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q ∧
          ∀ v : TangentSpace (𝓡 4) q,
            mvfderiv (𝓡 4) ψ q v = -deriv χ (R q) * mvfderiv (𝓡 4) R q v) ∧
        IsCompact L ∧ ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        (∀ q ∈ L, ψ q = 1 - χ (R q) ∧
          mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ * τ) ∧
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        HasCompactSupport (ψ * τ) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) ∧
        ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
          (FA FB : ASDClosedGraph.TwoForm S.bundle),
          ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
          ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
          letI : MeasurableSpace P := borel P
          let κ := nativeSignedCurvatureDifference S A B
          let j := nativeRelativeDerivativeDensity S A B
          let T := originalGlobalNativeRelativeThreeForm S.bundle A B
          let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
            ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
          let line := fun p : P =>
            let J := originalRelativeActualCenterTangentEquiv S.bundle p
            let x := originalRelativeNativeChartCenter p
            let A₀ := originalNativeMatrixColumn S.bundle A p
            let B₀ := originalNativeMatrixColumn S.bundle B p
            ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
              (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
          (∀ p : P, FB p = 0) →
          (∀ p, ι p ∈ V → plane p) →
          (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p →
            FA q = 0 ∧ line q) →
          let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
          (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
          (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
          (∀ p : P, 1 < t p → κ p = 0 ∧ T p = 0 ∧ j ψ p = 0) ∧
          HasCompactSupport κ ∧ HasCompactSupport (j ψ) ∧
          ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
          j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
          k = -(∫ p, j ψ p ∂S.measure) ∧
          (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
          tsupport (j ψ) ⊆ L ∧
          (∀ q ∉ L, j ψ q = 0) ∧ IntegrableOn (j ψ) L S.measure ∧
          k = -(∫ q in L, j ψ q ∂S.measure) ∧
          (k ≠ 0 → ∃ q ∈ L, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
          ∃ D : Set P, D ⊆ L ∧ (∀ q ∈ D, mvfderiv (𝓡 4) ψ q ≠ 0) ∧
            (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
            k = -(∫ q in D, j ψ q ∂S.measure) ∧
            IntegrableOn (fun q => |j ψ q|) D S.measure ∧
            |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
            (∀ g : P → ℝ, IntegrableOn g D S.measure →
              (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
              |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
            (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) := punctured_radial_shell_reads_the_actual_compact_kappa.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedRadialShellReadsTheActualCompactKappa
