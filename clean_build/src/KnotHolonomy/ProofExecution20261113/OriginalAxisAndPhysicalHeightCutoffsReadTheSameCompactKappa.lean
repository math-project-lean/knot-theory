import KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds
import KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureSuppliesTheCutoffKappa

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisAndPhysicalHeightCutoffsReadTheSameCompactKappa

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- Compact localization needs only vanishing on the omitted pieces. It
applies to the signed bulk difference and to the transgression with the
same compact set. -/
private theorem localized_support (G : Completion.Geometry disk)
    (V : Set (Completion.Ambient disk))
    (f : ASDGeometry.Complement G → ℝ)
    (hc : IsCompact {q : ASDGeometry.Complement G |
      actualCompletedHeight disk q.val ≤ 1 ∧ q.val ∉ V})
    (ha : ∀ q : ASDGeometry.Complement G, q.val ∈ V → f q = 0)
    (he : ∀ q : ASDGeometry.Complement G,
      1 < actualCompletedHeight disk q.val → f q = 0) :
    let P := ASDGeometry.Complement G
    let R := {q : P | actualCompletedHeight disk q.val ≤ 1 ∧ q.val ∉ V}
    (∀ q ∉ R, f q = 0) ∧ tsupport f ⊆ R ∧ HasCompactSupport f := by
  intro P R
  have hz (q : P) (hq : q ∉ R) : f q = 0 := by
    by_cases hv : q.val ∈ V
    · exact ha q hv
    · exact he q (lt_of_not_ge fun ht => hq ⟨ht, hv⟩)
  have hs : tsupport f ⊆ R := by
    refine closure_minimal ?_ hc.isClosed
    intro q hq
    by_contra h
    exact hq (hz q h)
  exact ⟨hz, hs, hc.of_isClosed_subset (isClosed_tsupport f) hs⟩

/-- The restricted integral also works for a nonmeasurable transition
set because the integrand vanishes pointwise on its complement. -/
private theorem restrict_signed_integral {P : Type} [MeasurableSpace P]
    (μ : Measure P) (f : P → ℝ) (k : ℝ)
    (hf : Integrable f μ)
    (hk : k = -(∫ p, f p ∂μ))
    (W : Set P) (hz : ∀ p ∉ W, f p = 0) :
    IntegrableOn f W μ ∧ k = -(∫ p in W, f p ∂μ) := by
  refine ⟨hf.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact hk

/-- Controlling just the absolute transgression on the transition suffices
to bound the total charge. A majorant need only dominate there. -/
private theorem transition_estimate {P : Type} [MeasurableSpace P]
    (μ : Measure P) (f : P → ℝ) (k : ℝ)
    (D : Set P) (hf : IntegrableOn f D μ)
    (hk : k = -(∫ q in D, f q ∂μ)) :
    IntegrableOn (fun q => |f q|) D μ ∧
    |k| ≤ (∫ q in D, |f q| ∂μ) ∧
    (∀ g : P → ℝ, IntegrableOn g D μ →
      (∀ᵐ q ∂μ.restrict D, |f q| ≤ g q) →
      |k| ≤ (∫ q in D, g q ∂μ)) ∧
    (k ≠ 0 → 0 < (∫ q in D, |f q| ∂μ)) := by
  have hi : Integrable (fun q => |f q|) (μ.restrict D) := by
    have hf' : Integrable f (μ.restrict D) := hf
    exact hf'.abs
  have hle : |k| ≤ (∫ q in D, |f q| ∂μ) := by
    rw [hk, abs_neg]
    exact abs_integral_le_integral_abs
  refine ⟨hi, hle, ?_, ?_⟩
  · intro g hg hdom
    have hg' : Integrable g (μ.restrict D) := hg
    exact hle.trans (integral_mono_ae hi hg' hdom)
  · intro hn
    exact lt_of_lt_of_le (abs_pos.mpr hn) hle

/-- Intersect any transition region with the excised core and discard
points with zero differential. This formulation requires knowledge of
the differential only on the core left after excision. -/
private theorem transition_restriction (G : Completion.Geometry disk)
    (ψ f : ASDGeometry.Complement G → ℝ)
    (R : Set (ASDGeometry.Complement G))
    (hz : ∀ q ∉ R, f q = 0)
    (hd : ∀ q, mvfderiv (𝓡 4) ψ q = 0 → f q = 0) :
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (μ : Measure P) (k : ℝ),
      Integrable f μ → k = -(∫ p, f p ∂μ) →
      ∀ W : Set P, (∀ q ∈ R, q ∉ W → mvfderiv (𝓡 4) ψ q = 0) →
        let D := {q : P | q ∈ R ∧ q ∈ W ∧ mvfderiv (𝓡 4) ψ q ≠ 0}
        (∀ q ∉ D, f q = 0) ∧ IntegrableOn f D μ ∧
        k = -(∫ q in D, f q ∂μ) ∧
        IntegrableOn (fun q => |f q|) D μ ∧
        |k| ≤ (∫ q in D, |f q| ∂μ) ∧
        (∀ g : P → ℝ, IntegrableOn g D μ →
          (∀ᵐ q ∂μ.restrict D, |f q| ≤ g q) →
          |k| ≤ (∫ q in D, g q ∂μ)) ∧
        (k ≠ 0 → 0 < (∫ q in D, |f q| ∂μ)) ∧
        (∀ q ∉ W, f q = 0) ∧ IntegrableOn f W μ ∧
        k = -(∫ q in W, f q ∂μ) := by
  intro P
  let _ : MeasurableSpace P := borel P
  intro μ k hf hk W hw D
  have hW (q : P) (hq : q ∉ W) : f q = 0 := by
    by_cases hr : q ∈ R
    · exact hd q (hw q hr hq)
    · exact hz q hr
  have hD (q : P) (hq : q ∉ D) : f q = 0 := by
    by_cases hr : q ∈ R
    · by_cases h : q ∈ W
      · apply hd
        by_contra hn
        exact hq ⟨hr, h, hn⟩
      · exact hW q h
    · exact hz q hr
  obtain ⟨hi, he⟩ := restrict_signed_integral μ f k hf hk D hD
  obtain ⟨hiabs, hbound, hmajor, hpos⟩ :=
    transition_estimate μ f k D hi he
  exact ⟨hD, hi, he, hiabs, hbound, hmajor, hpos, hW,
    restrict_signed_integral μ f k hf hk W hW⟩

/-- A nonzero total charge forces an actual transition point, with no
assumption that either connection is irreducible. -/
private theorem nonzero_witness {P : Type} [MeasurableSpace P]
    (μ : Measure P) (f : P → ℝ) (k : ℝ)
    (hk : k = -(∫ p, f p ∂μ)) (hn : k ≠ 0)
    (R : Set P) (hz : ∀ q ∉ R, f q = 0) :
    ∃ q ∈ R, f q ≠ 0 := by
  by_contra! h
  have hf : f = 0 := by
    funext q
    by_cases hq : q ∈ R
    · exact h q hq
    · exact hz q hq
  apply hn
  rw [hk, hf]
  simp

theorem axis_and_physical_height_cutoffs_read_the_same_compact_kappa :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    let τ := fun q : P => 1 - χ (t q)
    ∀ ψ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
    (∃ V : Set M, IsOpen V ∧ range (Completion.surfaceMap disk) ⊆ V ∧
      ∀ q : P, q.val ∈ V → ψ q = 0) →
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
      (∀ p, ψ p ≠ 1 → plane p) →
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
      (∀ W : Set P, (∀ p ∉ W, mvfderiv (𝓡 4) ψ p = 0) →
        (∀ p ∉ W, j ψ p = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
        k = -(∫ p in W, j ψ p ∂S.measure)) ∧
      ∃ V : Set M, IsOpen V ∧ range (Completion.surfaceMap disk) ⊆ V ∧
        (∀ q : P, q.val ∈ V → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        let R := {q : P | t q ≤ 1 ∧ q.val ∉ V}
        IsCompact R ∧ R ⊆ nativeCore G ∧
        tsupport (ψ * τ) ⊆ {q : P | t q ≤ 7 / 4 ∧ q.val ∉ V} ∧
        tsupport κ ⊆ R ∧ tsupport (j ψ) ⊆ R ∧
        (∀ q ∉ R, κ q = 0 ∧ j ψ q = 0) ∧
        IntegrableOn (j ψ) R S.measure ∧
        k = -(∫ p in R, j ψ p ∂S.measure) ∧
        (k ≠ 0 → ∃ q ∈ R, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        ∀ W : Set P, (∀ q ∈ R, q ∉ W → mvfderiv (𝓡 4) ψ q = 0) →
          let D := {q : P | q ∈ R ∧ q ∈ W ∧ mvfderiv (𝓡 4) ψ q ≠ 0}
          (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
          k = -(∫ q in D, j ψ q ∂S.measure) ∧
          IntegrableOn (fun q => |j ψ q|) D S.measure ∧
          |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
          (∀ g : P → ℝ, IntegrableOn g D S.measure →
            (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
            |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
          (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) ∧
          (∀ q ∉ W, j ψ q = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
          k = -(∫ q in W, j ψ q ∂S.measure) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi G M P t τ ψ hψ haxis
  obtain ⟨V, ho, ha, hzero⟩ := haxis
  obtain ⟨hτ, hchange, _, _, _, _, _, _, _, _, _, _, _, hcore, hend, hexcise⟩ :=
    physical_height_cutoff_is_constant_off_the_two_actual_ends
      S hG χ χ' hχ hd hc hbox hlo hhi
  obtain ⟨_, hR, _, _, hprod⟩ := hexcise V ho ha
  obtain ⟨hnear, hfar, hsprod, hcompact, hgerm, _, hjet⟩ := hprod ψ hzero
  refine ⟨hτ, hψ.mul hτ, hnear, hfar, hcompact, hjet, ?_⟩
  intro A B FA FB hFA hFB κ j T plane line hflat hplane hline k
  let _ : MeasurableSpace P := borel P
  let R := {q : P | t q ≤ 1 ∧ q.val ∉ V}
  have hx (q : P) (hq : τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0) :
      FA q = 0 ∧ line q := by
    obtain ⟨e, p, hp, he⟩ := hchange q hq
    exact hline q e p hp he
  obtain ⟨hκ, hT, hκc, hi, hmul, hj, hk, hjzero, hW⟩ :=
    the_single_plane_curvature_supplies_the_cutoff_kappa
      S hG A B FA FB hFA hFB hflat ψ τ hψ hτ hcompact hplane hx
  have hout (q : P) (hq : 1 < t q) :
      κ q = 0 ∧ T q = 0 ∧ j ψ q = 0 := by
    obtain ⟨e, p, hp, he, _⟩ := (hend q).mp hq
    have hpair := hline q e p hp he
    have ht := hT q hpair
    exact ⟨hκ q (Or.inr hpair.1), ht, hjzero q (Or.inr ht)⟩
  have haxisκ (q : P) (hq : q.val ∈ V) : κ q = 0 := by
    have hn : ψ q ≠ 1 := by
      rw [hzero q hq]
      exact zero_ne_one
    exact hκ q (Or.inl (hplane q hn))
  have haxisj (q : P) (hq : q.val ∈ V) : j ψ q = 0 :=
    hjzero q (Or.inl (hgerm q hq).2)
  obtain ⟨hzκ, hsκ, _⟩ :=
    localized_support G V κ hR haxisκ (fun q hq => (hout q hq).1)
  obtain ⟨hzj, hsj, hjc⟩ :=
    localized_support G V (j ψ) hR haxisj (fun q hq => (hout q hq).2.2)
  have hsub : R ⊆ nativeCore G := by
    intro q hq
    exact (hcore q).mpr hq.1
  have haxis' (q : P) (hq : q.val ∈ V) :
      ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0 :=
    ⟨hzero q hq, (hgerm q hq).2⟩
  have hboth (q : P) (hq : q ∉ R) : κ q = 0 ∧ j ψ q = 0 :=
    ⟨hzκ q hq, hzj q hq⟩
  obtain ⟨hiR, hkR⟩ := restrict_signed_integral S.measure (j ψ) k hj hk R hzj
  refine ⟨hκ, hT, hout, hκc, hjc, hi, hmul, hj, hk, hjzero, hW,
    V, ho, ha, haxis', hR, hsub, hsprod, hsκ, hsj, hboth, hiR, hkR, ?_, ?_⟩
  · intro hn
    obtain ⟨q, hq, hnq⟩ := nonzero_witness S.measure (j ψ) k hk hn R hzj
    have hdiff : mvfderiv (𝓡 4) ψ q ≠ 0 := fun h => hnq (hjzero q (Or.inl h))
    have ht : T q ≠ 0 := fun h => hnq (hjzero q (Or.inr h))
    exact ⟨q, hq, hdiff, ht, hnq⟩
  · exact transition_restriction G ψ (j ψ) R hzj
      (fun q hq => hjzero q (Or.inl hq)) S.measure k hj hk

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    let τ := fun q : P => 1 - χ (t q)
    ∀ ψ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
    (∃ V : Set M, IsOpen V ∧ range (Completion.surfaceMap disk) ⊆ V ∧
      ∀ q : P, q.val ∈ V → ψ q = 0) →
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
      (∀ p, ψ p ≠ 1 → plane p) →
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
      (∀ W : Set P, (∀ p ∉ W, mvfderiv (𝓡 4) ψ p = 0) →
        (∀ p ∉ W, j ψ p = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
        k = -(∫ p in W, j ψ p ∂S.measure)) ∧
      ∃ V : Set M, IsOpen V ∧ range (Completion.surfaceMap disk) ⊆ V ∧
        (∀ q : P, q.val ∈ V → ψ q = 0 ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        let R := {q : P | t q ≤ 1 ∧ q.val ∉ V}
        IsCompact R ∧ R ⊆ nativeCore G ∧
        tsupport (ψ * τ) ⊆ {q : P | t q ≤ 7 / 4 ∧ q.val ∉ V} ∧
        tsupport κ ⊆ R ∧ tsupport (j ψ) ⊆ R ∧
        (∀ q ∉ R, κ q = 0 ∧ j ψ q = 0) ∧
        IntegrableOn (j ψ) R S.measure ∧
        k = -(∫ p in R, j ψ p ∂S.measure) ∧
        (k ≠ 0 → ∃ q ∈ R, mvfderiv (𝓡 4) ψ q ≠ 0 ∧ T q ≠ 0 ∧ j ψ q ≠ 0) ∧
        ∀ W : Set P, (∀ q ∈ R, q ∉ W → mvfderiv (𝓡 4) ψ q = 0) →
          let D := {q : P | q ∈ R ∧ q ∈ W ∧ mvfderiv (𝓡 4) ψ q ≠ 0}
          (∀ q ∉ D, j ψ q = 0) ∧ IntegrableOn (j ψ) D S.measure ∧
          k = -(∫ q in D, j ψ q ∂S.measure) ∧
          IntegrableOn (fun q => |j ψ q|) D S.measure ∧
          |k| ≤ (∫ q in D, |j ψ q| ∂S.measure) ∧
          (∀ g : P → ℝ, IntegrableOn g D S.measure →
            (∀ᵐ q ∂S.measure.restrict D, |j ψ q| ≤ g q) →
            |k| ≤ (∫ q in D, g q ∂S.measure)) ∧
          (k ≠ 0 → 0 < (∫ q in D, |j ψ q| ∂S.measure)) ∧
          (∀ q ∉ W, j ψ q = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
          k = -(∫ q in W, j ψ q ∂S.measure) := axis_and_physical_height_cutoffs_read_the_same_compact_kappa.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAxisAndPhysicalHeightCutoffsReadTheSameCompactKappa
