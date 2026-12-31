import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002SameSignedBodyCompactCorrection.lean -/
section
noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDMeasuredPRO002SignedBodyParametrices
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open private lattice from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameSignedBodyCompactCorrection

/-- The actual rough frozen/reference difference is included inside the
same signed local operator. Its two original Riesz inverses retain compact
defects, with the exact order of both native return/read compositions.
The compact difference is never treated as a bounded L2 multiplier. -/
theorem same_signed_body_riesz_pair_keeps_both_defects_after_the_actual_compact_correction
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x + lattice n) = A j x)
    (B : Model 4 → BodyValue →L[ℝ] BodyValue) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x + lattice n) = B x)
    (hSmall : ∀ j x, ‖A j x - signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖ ≤ (1/16 : ℝ))
    (Kref : X →L[ℝ] Y) (hCompact : IsCompactOperator Kref)
    (Reta : actualRieszFirstBodyGraph →L[ℝ] X)
    (Teta : Y →L[ℝ] PeriodicBodyL2) :
    let Pref := actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB.continuous
    let correction := Teta.comp (Kref.comp Reta)
    let Pi := Pref + correction
    ∃ (Ai Bi : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
      (∀ u, Pi u = Pref u + Teta (Kref (Reta u))) ∧
      IsCompactOperator correction ∧
      ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - Ai.comp Pi =
        (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - Ai.comp Pref) - Ai.comp correction ∧
      ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pi.comp Bi =
        (ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pref.comp Bi) - correction.comp Bi ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pi.comp Bi) := by
  intro Pref correction Pi
  obtain ⟨_GS,_GT,RL,RR,_hGS,_hGT,_hRL,_hRR,_hLeftValue,_hRightValue,hLeft,hRight⟩ :=
    same_retained_signed_body_operator_has_two_riesz_parametrices
      epsilon hSign A hA hAp B hB hBp hSmall
  have hCorrection : IsCompactOperator correction :=
    (hCompact.comp_clm Reta).clm_comp Teta
  have hL : ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp Pi =
      (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp Pref) - RL.comp correction := by
    change ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp (Pref + correction) = _
    rw [ContinuousLinearMap.comp_add]
    abel
  have hR : ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pi.comp RR =
      (ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pref.comp RR) - correction.comp RR := by
    change ContinuousLinearMap.id ℝ PeriodicBodyL2 - (Pref + correction).comp RR = _
    rw [ContinuousLinearMap.add_comp]
    abel
  refine ⟨RL,RR,fun _ => rfl,hCorrection,hL,hR,?_,?_⟩
  · rw [hL]
    exact hLeft.sub (hCorrection.clm_comp RL)
  · rw [hR]
    exact hRight.sub (hCorrection.comp_clm RR)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameSignedBodyCompactCorrection

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002SameSignedBodyCompactCorrection.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ReferenceDifferenceCutoff.lean -/
section
/-! The same two original realizations have identical principal cutoff rows.
Their actual zeroth order difference therefore commutes with the same native
scalar cutoff. No identification of separately chosen commutator witnesses is
used, and compactness alone is not a premise for this identity. -/

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private actual_core_cutoff_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private nativeTargetEquiv dense_core_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace Pro002V004.ReferenceDifferenceCutoff

universe u

/-- Both original graphs use exactly the same Raw, weight, source core, native
source carrier and native target carrier. The only difference is their actual
connection tensor. The two physical product rules have an identical right hand
side, so their difference has no cutoff commutator. -/
theorem same_original_reference_difference_commutes_with_the_actual_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let μ := S.measure;
    let φ := S.weight;
    let SX₀ := ASDLinearization.SourceSpace μ 1;
    let TY₀ := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (a₀ a₁ : ASDAdjoint.CovariantTensor E 1)
      (SX : Submodule ℝ SX₀) (TY : Submodule ℝ TY₀)
      (P₀ P₁ : SX →L[ℝ] TY),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY P₀ →
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₁ SX TY P₁ →
      (∀ b : Core, ∃ y : TY₀, (jet b, y) ∈ CG a₀) →
      (∀ b : Core, ∃ y : TY₀, (jet b, y) ∈ CG a₁) →
      ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
        let R := fun (y : TY) (q : P) => WithLp.toLp 2
          (y.val.ofLp.1.ofLp (0 : Fin 1) q, y.val.ofLp.2.ofLp (0 : Fin 1) q);
        ∀ (MX : SX →L[ℝ] SX) (MY : TY →L[ℝ] TY),
          (∀ (b : Core) (x : SX), x.val = jet b →
            ∃ bχ : Core, bχ.val.val = (fun q => χ q • b.val.val q) ∧
              (MX x).val = jet bχ) →
          (∀ y : TY, R (MY y) =ᵐ[μ] fun q => χ q • R y q) →
          (P₀ - P₁).comp MX = MY.comp (P₀ - P₁) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D μ φ SX₀ TY₀ Core jet CG hGeom hφ hpos
    a₀ a₁ SX TY P₀ P₁ hP₀ hP₁ hCore₀ hCore₁ χ hχ R MX MY hMX hMY
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0
  let ZY := WithLp 2 (Z 0 × Z 2)
  have hReadSub (a b : TY) :
      R (a - b) =ᵐ[μ] fun q => R a q - R b q := by
    filter_upwards [Lp.coeFn_sub (a.val.ofLp.1.ofLp (0 : Fin 1))
        (b.val.ofLp.1.ofLp (0 : Fin 1)),
      Lp.coeFn_sub (a.val.ofLp.2.ofLp (0 : Fin 1))
        (b.val.ofLp.2.ofLp (0 : Fin 1))] with q h₀ h₂
    change WithLp.toLp 2
      (((a.val.ofLp.1.ofLp - b.val.ofLp.1.ofLp) (0 : Fin 1)) q,
        ((a.val.ofLp.2.ofLp - b.val.ofLp.2.ofLp) (0 : Fin 1)) q) =
      WithLp.toLp 2
        (a.val.ofLp.1.ofLp (0 : Fin 1) q - b.val.ofLp.1.ofLp (0 : Fin 1) q,
          a.val.ofLp.2.ofLp (0 : Fin 1) q - b.val.ofLp.2.ofLp (0 : Fin 1) q)
    rw [Pi.sub_apply, Pi.sub_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext h₀ h₂)
  have hReadInj (a b : TY) (h : R a =ᵐ[μ] R b) : a = b := by
    apply Subtype.ext
    apply (nativeTargetEquiv μ).injective
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact Lp.ext (h.mono fun q hq => congrArg (fun z : ZY => z.ofLp.1) hq)
    · exact Lp.ext (h.mono fun q hq => congrArg (fun z : ZY => z.ofLp.2) hq)
  have hClosure : (SX : Set SX₀) = closure (range jet) := hP₀.1
  let liftCore (b : Core) : SX := ⟨jet b, by
    change jet b ∈ (SX : Set SX₀)
    rw [hClosure]
    exact subset_closure (mem_range_self b)⟩
  have hDense : DenseRange liftCore := dense_core_map jet SX hClosure
  have hCoreGraph (a : ASDAdjoint.CovariantTensor E 1) (Pa : SX →L[ℝ] TY)
      (hPa : ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX TY Pa)
      (hCore : ∀ b : Core, ∃ y : TY₀, (jet b, y) ∈ CG a)
      (b : Core) (x : SX) (hx : x.val = jet b) :
      (jet b, (Pa x).val) ∈ CG a := by
    obtain ⟨y, hy⟩ := hCore b
    have hc : (jet b, y) ∈
        ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a :=
      subset_closure hy
    rw [← hPa.2.2.2.2] at hc
    rcases hc with ⟨x', hx'⟩
    have he : x' = x := Subtype.ext ((congrArg Prod.fst hx').trans hx.symm)
    have hy' : (Pa x).val = y := by simpa only [he] using congrArg Prod.snd hx'
    rwa [hy']
  let D₀ : SX →L[ℝ] TY := P₀.comp MX - MY.comp P₀
  let D₁ : SX →L[ℝ] TY := P₁.comp MX - MY.comp P₁
  have hOnCore (b : Core) : D₀ (liftCore b) = D₁ (liftCore b) := by
    let x := liftCore b
    obtain ⟨bχ, hbχ, hxχ⟩ := hMX b x rfl
    have hPhys₀ := actual_core_cutoff_readout S hGeom hφ hpos χ hχ a₀ b bχ
      (P₀ (MX x)).val (P₀ x).val hbχ
      (hCoreGraph a₀ P₀ hP₀ hCore₀ bχ (MX x) hxχ)
      (hCoreGraph a₀ P₀ hP₀ hCore₀ b x rfl)
    have hPhys₁ := actual_core_cutoff_readout S hGeom hφ hpos χ hχ a₁ b bχ
      (P₁ (MX x)).val (P₁ x).val hbχ
      (hCoreGraph a₁ P₁ hP₁ hCore₁ bχ (MX x) hxχ)
      (hCoreGraph a₁ P₁ hP₁ hCore₁ b x rfl)
    apply hReadInj
    change R (P₀ (MX x) - MY (P₀ x)) =ᵐ[μ]
      R (P₁ (MX x) - MY (P₁ x))
    filter_upwards [hReadSub (P₀ (MX x)) (MY (P₀ x)),
      hReadSub (P₁ (MX x)) (MY (P₁ x)), hMY (P₀ x), hMY (P₁ x),
      hPhys₀, hPhys₁] with q hs₀ hs₁ hm₀ hm₁ hp₀ hp₁
    rw [hs₀, hs₁, hm₀, hm₁]
    exact hp₀.trans hp₁.symm
  have hD : D₀ = D₁ := by
    have hClosed : IsClosed {x | D₀ x = D₁ x} :=
      isClosed_eq D₀.continuous D₁.continuous
    apply ContinuousLinearMap.ext
    intro x
    exact closure_minimal (range_subset_iff.mpr hOnCore) hClosed (hDense x)
  apply ContinuousLinearMap.ext
  intro x
  have hh := DFunLike.congr_fun hD x
  change P₀ (MX x) - MY (P₀ x) = P₁ (MX x) - MY (P₁ x) at hh
  change P₀ (MX x) - P₁ (MX x) = MY (P₀ x - P₁ x)
  rw [map_sub]
  calc
    P₀ (MX x) - P₁ (MX x) =
        (P₀ (MX x) - MY (P₀ x)) - (P₁ (MX x) - MY (P₁ x)) +
          (MY (P₀ x) - MY (P₁ x)) := by abel
    _ = MY (P₀ x) - MY (P₁ x) := by rw [hh]; abel

/-- The actual native difference equation transports through the supplied
IX and IY. These are the original carriers, and the same global difference
and same source/target cutoffs are kept in both directions. -/
theorem same_original_difference_cutoff_equation_uses_the_given_IX_and_IY
    {X XN Y YN : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XN] [NormedSpace ℝ XN]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup YN] [NormedSpace ℝ YN]
    (IX : X ≃L[ℝ] XN) (IY : Y ≃L[ℝ] YN)
    (P0 Pref : X →L[ℝ] Y) (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y)
    (h :
      ((IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) -
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap))).comp
        (IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)) =
      (IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)).comp
        ((IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) -
          (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)))) :
    (P0-Pref).comp M = MY.comp (P0-Pref) := by
  apply ContinuousLinearMap.ext
  intro x
  apply IY.injective
  have hx := DFunLike.congr_fun h (IX x)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,map_sub] using hx

end Pro002V004.ReferenceDifferenceCutoff

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ReferenceDifferenceCutoff.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualReferenceDifferenceCutoff.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceDifferenceCutoff
universe u v

/-- The original frozen/reference difference has its actual scalar cutoff
locality in the already published IX/IY coordinates. Both original core
product rules are called on the very same cutoff core; no multiplier bound
for the rough coefficient or separate commutator witness is assumed. -/
theorem same_original_reference_difference_has_the_actual_cutoff_identity_in_the_given_coordinates
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1 S.weight
    let read := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q,0 < S.weight q) →
    ∀ (a0 : ASDAdjoint.CovariantTensor S.bundle 1)
      (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (P0 Pref : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight a0 SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
      (∀ b : Core,∃ y : YT,(jet b,y) ∈ CG a0) →
      (∀ b : Core,∃ y : YT,(jet b,y) ∈ CG 0) →
    ∀ (chi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
    ∀ (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y),
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      (∀ y : Y,(fun q => read (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • read (IY y) q) →
      (P0-Pref).comp M = MY.comp (P0-Pref) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu Y XT YT Core jet CG read hGeom hWeight hPositive a0 SX TY X _ _ IX IY
    P0 Pref hP0 hPref hCore0 hCoreRef chi hChi M MY hM hMY
  let P0N := IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)
  let PRefN := IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  let MN := IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)
  let MYN := IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)
  have hMN (b : Core) (x : SX) (hx : x.val = jet b) :
      ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
        (MN x).val = jet bchi := by
    have hX : (IX (IX.symm x) : XT) = jet b := by rw [IX.apply_symm_apply]; exact hx
    obtain ⟨bchi,hProduct,hValue⟩ := hM b (IX.symm x) hX
    exact ⟨bchi,hProduct,hValue⟩
  have hMYN (y : TY) : (fun q => read (MYN y) q) =ᵐ[mu]
      fun q => chi q • read y q := by
    have h := hMY (IY.symm y)
    simpa only [MYN,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      IY.apply_symm_apply] using h
  have hNative := Pro002V004.ReferenceDifferenceCutoff.same_original_reference_difference_commutes_with_the_actual_cutoff
    S hGeom hWeight hPositive a0 (0 : ASDAdjoint.CovariantTensor S.bundle 1)
      SX TY P0N PRefN hP0 hPref hCore0 hCoreRef chi hChi MN MYN hMN hMYN
  exact Pro002V004.ReferenceDifferenceCutoff.same_original_difference_cutoff_equation_uses_the_given_IX_and_IY
    IX IY P0 Pref M MY hNative

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceDifferenceCutoff

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualReferenceDifferenceCutoff.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002LowRealizations
open OriginalASDMeasuredPRO002ActualReferenceDifferenceCutoff
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff
universe u v

/-- The actual regular source supplies both original CoreGraph output rows
needed for cutoff locality of the retained frozen/reference difference.
The existing P0, Pref, IX and IY remain the maps in the conclusion. The two
constructor calls are used only for their actual core-output witnesses. -/
theorem same_regular_source_proves_the_given_frozen_reference_cutoff_locality
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1 S.weight
    let read := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),(∀ e,IsOpen (endRegion e)) →
      (∀ e q,q ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y,read (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ q,0 ≤ freeze q ∧ freeze q ≤ 1) →
      let a0 : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => freeze q • a q
    ∀ (P0 Pref : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight a0 SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (chi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi →
    ∀ (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y),
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      (∀ y : Y,(fun q => read (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • read (IY y) q) →
      (P0-Pref).comp M = MY.comp (P0-Pref) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu Y XT YT Core jet CG read isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hRead a aHigher ha freeze hFreeze hBound
    a0 P0 Pref hP0 hPref chi hChi M MY hM hMY
  obtain ⟨_hEnd,hPositive,hWeight,_hReciprocal,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨_P0,_Pa,_hP0,_hPa,_hDense,hFrozenCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha freeze hFreeze hBound
  let zeroFreeze : P → ℝ := fun _ => 0
  have hZeroSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ zeroFreeze := contMDiff_const
  have hZeroBound : ∀ q,0 ≤ zeroFreeze q ∧ zeroFreeze q ≤ 1 :=
    fun _ => ⟨le_rfl,zero_le_one⟩
  obtain ⟨_PRef,_PaRef,_hPRef,_hPaRef,_hDenseRef,hZeroCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha zeroFreeze hZeroSmooth hZeroBound
  have hCore0 (b : Core) : ∃ y : YT,(jet b,y) ∈ CG a0 := by
    obtain ⟨ya,y0,_hya,hy0⟩ := hFrozenCore b
    exact ⟨y0,hy0⟩
  have hCoreRef (b : Core) : ∃ y : YT,(jet b,y) ∈ CG 0 := by
    obtain ⟨ya,y0,_hya,hy0⟩ := hZeroCore b
    have hZero : (fun q => zeroFreeze q • a q) = (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
      funext q
      change (0 : ℝ) • a q = 0
      exact zero_smul ℝ (a q)
    change (jet b,y0) ∈ CG (fun q => zeroFreeze q • a q) at hy0
    rw [hZero] at hy0
    exact ⟨y0,hy0⟩
  exact same_original_reference_difference_has_the_actual_cutoff_identity_in_the_given_coordinates
    S hGeom hWeight hPositive a0 SX TY X IX IY P0 Pref hP0 hPref hCore0 hCoreRef
      chi hChi M MY hM hMY

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualRegularReferenceDifferenceCutoff.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualLocalCompactCorrection.lean -/
section
noncomputable section
open ContinuousLinearMap
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualLocalCompactCorrection

section
variable {X Y XL YL H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup XL] [NormedSpace ℝ XL]
  [NormedAddCommGroup YL] [NormedSpace ℝ YL]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A compact correction of the actual local operator retains both Riesz
parametrices, with the exact two composition orders. -/
theorem same_local_compact_correction_retains_both_actual_parametrix_defects
    (P K : XL →L[ℝ] YL) (hK : IsCompactOperator K)
    (RL RR : YL →L[ℝ] XL)
    (hL : IsCompactOperator (ContinuousLinearMap.id ℝ XL - RL.comp P))
    (hR : IsCompactOperator (ContinuousLinearMap.id ℝ YL - P.comp RR)) :
    ContinuousLinearMap.id ℝ XL - RL.comp (P + K) =
      (ContinuousLinearMap.id ℝ XL - RL.comp P) - RL.comp K ∧
    ContinuousLinearMap.id ℝ YL - (P + K).comp RR =
      (ContinuousLinearMap.id ℝ YL - P.comp RR) - K.comp RR ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ XL - RL.comp (P + K)) ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ YL - (P + K).comp RR) := by
  have hLeft : ContinuousLinearMap.id ℝ XL - RL.comp (P + K) =
      (ContinuousLinearMap.id ℝ XL - RL.comp P) - RL.comp K := by
    rw [ContinuousLinearMap.comp_add]
    abel
  have hRight : ContinuousLinearMap.id ℝ YL - (P + K).comp RR =
      (ContinuousLinearMap.id ℝ YL - P.comp RR) - K.comp RR := by
    rw [ContinuousLinearMap.add_comp]
    abel
  refine ⟨hLeft,hRight,?_,?_⟩
  · rw [hLeft]
    exact hL.sub (hK.clm_comp RL)
  · rw [hRight]
    exact hR.sub (hK.comp_clm RR)

/-- Exact locality of the same zero-order correction cancels it from both
localization commutators. In particular the original bounded sharp factors
are retained, even when the correction's coefficient is only in L4. -/
theorem same_local_zero_order_correction_retains_both_sharp_commutators
    (PRef K : X →L[ℝ] Y) (PiRef Ki : XL →L[ℝ] YL)
    (sIn : X →L[ℝ] XL) (sOut : XL →L[ℝ] X)
    (tIn : Y →L[ℝ] YL) (tOut : YL →L[ℝ] Y)
    (sharpG : X →L[ℝ] H) (sharpH : XL →L[ℝ] H)
    (Dg : H →L[ℝ] YL) (Dh : H →L[ℝ] Y)
    (hG : PiRef.comp sIn - tIn.comp PRef = Dg.comp sharpG)
    (hH : PRef.comp sOut - tOut.comp PiRef = Dh.comp sharpH)
    (hLocalIn : Ki.comp sIn = tIn.comp K)
    (hLocalOut : K.comp sOut = tOut.comp Ki) :
    (PiRef + Ki).comp sIn - tIn.comp (PRef + K) = Dg.comp sharpG ∧
    (PRef + K).comp sOut - tOut.comp (PiRef + Ki) = Dh.comp sharpH := by
  constructor
  · rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,hLocalIn]
    calc
      _ = PiRef.comp sIn - tIn.comp PRef := by abel
      _ = _ := hG
  · rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,hLocalOut]
    calc
      _ = PRef.comp sOut - tOut.comp PiRef := by abel
      _ = _ := hH

/-- A plateau read and a genuine native return make the local rough
correction compact by composing the original global compact correction. -/
theorem same_plateau_read_and_native_return_supply_the_compact_local_correction
    (K : X →L[ℝ] Y) (hK : IsCompactOperator K)
    (returnPlateau : XL →L[ℝ] X) (readPlateau : Y →L[ℝ] YL) :
    IsCompactOperator (readPlateau.comp (K.comp returnPlateau)) :=
  (hK.comp_clm returnPlateau).clm_comp readPlateau

/-- Subtracting the two already proved principal-symbol commutators makes
the same frozen-minus-reference difference commute with the original cutoff. -/
theorem same_original_commutator_rows_make_the_reference_difference_local
    (P0 PRef : X →L[ℝ] Y) (cutX : X →L[ℝ] X) (cutY : Y →L[ℝ] Y)
    (row : X →L[ℝ] Y)
    (h0 : P0.comp cutX - cutY.comp P0 = row)
    (hRef : PRef.comp cutX - cutY.comp PRef = row) :
    (P0-PRef).comp cutX = cutY.comp (P0-PRef) := by
  apply sub_eq_zero.mp
  calc
    (P0-PRef).comp cutX - cutY.comp (P0-PRef) =
        (P0.comp cutX - cutY.comp P0) - (PRef.comp cutX - cutY.comp PRef) := by
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
      abel
    _ = row-row := by rw [h0,hRef]
    _ = 0 := sub_self _

/-- The two literal plateau reconstruction identities transport a global
zero-order difference into both exact local intertwinings. There is no
claim that the rough coefficient itself is an L2 multiplier. -/
theorem same_literal_plateau_returns_make_the_original_compact_correction_local
    (K : X →L[ℝ] Y) (cutX : X →L[ℝ] X) (cutY : Y →L[ℝ] Y)
    (readX : X →L[ℝ] XL) (returnX : XL →L[ℝ] X)
    (readY : Y →L[ℝ] YL) (returnY : YL →L[ℝ] Y)
    (hLocal : K.comp cutX = cutY.comp K)
    (hSource : returnX.comp (readX.comp cutX) = cutX)
    (hTarget : cutY.comp (returnY.comp readY) = cutY) :
    let Ki := readY.comp (K.comp returnX)
    let sIn := readX.comp cutX
    let sOut := cutX.comp returnX
    let tIn := readY.comp cutY
    let tOut := cutY.comp returnY
    Ki.comp sIn = tIn.comp K ∧ K.comp sOut = tOut.comp Ki := by
  intro Ki sIn sOut tIn tOut
  constructor
  · change (readY.comp (K.comp returnX)).comp (readX.comp cutX) =
      (readY.comp cutY).comp K
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,hSource,
      hLocal,ContinuousLinearMap.comp_assoc]
  · change K.comp (cutX.comp returnX) =
      (cutY.comp returnY).comp (readY.comp (K.comp returnX))
    calc
      _ = (K.comp cutX).comp returnX := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (cutY.comp K).comp returnX := by rw [hLocal]
      _ = cutY.comp (K.comp returnX) := ContinuousLinearMap.comp_assoc _ _ _
      _ = (cutY.comp (returnY.comp readY)).comp (K.comp returnX) := by rw [hTarget]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]

end
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualLocalCompactCorrection

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualLocalCompactCorrection.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket.lean -/
section
noncomputable section
open Set Function ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDMeasuredPRO002SameSignedBodyCompactCorrection
open OriginalASDMeasuredPRO002SameReferenceBodyCommutators
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open private lattice from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket

/-- The actual retained signed operator and the original native forward,
return and cutoff identities give one local gluing packet. The compact
connection/reference difference is inserted inside that very local
operator, while the two sharp factors and both exact Riesz defects remain
visible in their original composition order. -/
theorem same_signed_native_maps_and_compact_difference_supply_the_actual_local_packet
    {X Y H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
    (hA : ∀ j,ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x,A j (x+lattice n) = A j x)
    (B : Model 4 → BodyValue →L[ℝ] BodyValue) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x,B (x+lattice n) = B x)
    (hSmall : ∀ j x,‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖ ≤ (1/16 : ℝ))
    (Pref K : X →L[ℝ] Y) (hK : IsCompactOperator K)
    (BS : X →L[ℝ] actualRieszFirstBodyGraph)
    (R : actualRieszFirstBodyGraph →L[ℝ] X)
    (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y)
    (T : Y →L[ℝ] PeriodicBodyL2) (N : PeriodicBodyL2 →L[ℝ] Y)
    (J : X →L[ℝ] H) (D : H →L[ℝ] Y) (hJ : IsCompactOperator J)
    (hSource : R.comp BS = M)
    (hTarget : (MY.comp N).comp T = MY)
    (hForward : (actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB.continuous).comp BS =
      T.comp (Pref.comp M))
    (hReverse : MY.comp (Pref.comp R) = (MY.comp N).comp
      (actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB.continuous))
    (hCutoff : Pref.comp M = MY.comp Pref+D.comp J)
    (hDifference : K.comp M = MY.comp K) :
    let Pper := actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB.continuous
    let correction := T.comp (K.comp R)
    let Pi := Pper+correction
    let sIn := BS
    let sOut := M.comp R
    let tIn := T.comp MY
    let tOut := MY.comp N
    let Jg := J
    let Jh := J.comp R
    let Dg := T.comp D
    let Dh := D
    ∃ (Ai Bi : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
      sOut.comp sIn = M.comp M ∧ tOut.comp tIn = MY.comp MY ∧
      tIn.comp (Pref+K) = Pi.comp sIn-Dg.comp Jg ∧
      (Pref+K).comp sOut = tOut.comp Pi+Dh.comp Jh ∧
      IsCompactOperator Jg ∧ IsCompactOperator Jh ∧ IsCompactOperator correction ∧
      ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi =
        (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pper)-Ai.comp correction ∧
      ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi =
        (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pper.comp Bi)-correction.comp Bi ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi) := by
  intro Pper correction Pi sIn sOut tIn tOut Jg Jh Dg Dh
  obtain ⟨hSS,hTT,_hG,_hL,_hJ,_hJR⟩ :=
    the_same_actual_reference_maps_keep_both_sharp_commutators_and_square_cutoffs
      Pref Pper BS R M MY T N J D hJ hSource hTarget hForward hReverse hCutoff
  obtain ⟨hGlobal,hLocal,hCompact,hSharpG,hSharpH⟩ :=
    the_same_actual_reference_packet_supplies_both_rough_sharp_rows
      Pref K Pper BS R M MY T N J D hJ hK hSource hTarget hForward hReverse hCutoff hDifference
  obtain ⟨Ai,Bi,_hValue,_hCompact,hLeft,hRight,hLeftCompact,hRightCompact⟩ :=
    same_signed_body_riesz_pair_keeps_both_defects_after_the_actual_compact_correction
      epsilon hSign A hA hAp B hB hBp hSmall K hK R T
  exact ⟨Ai,Bi,hSS,hTT,hGlobal,hLocal,hSharpG,hSharpH,hCompact,
    hLeft,hRight,hLeftCompact,hRightCompact⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket.lean -/
