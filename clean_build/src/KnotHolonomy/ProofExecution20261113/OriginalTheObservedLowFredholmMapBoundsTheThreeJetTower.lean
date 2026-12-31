import KnotHolonomy.ProofExecution20261113.OriginalTheSameLowAndReferenceRowsControlTheThreeJetTower
import KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open OriginalTheSameLowAndReferenceRowsControlTheThreeJetTower
open private fredholm_with_injective_read from
  KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalTheObservedLowFredholmMapBoundsTheThreeJetTower

universe u

private theorem low_observation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let F := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (IY : F ≃L[ℝ] TY) (Q : X 1 1 →L[ℝ] F), Q.IsFredholm →
    ∃ A : ℝ, 0 < A ∧ ∀ z : X 1 1, ‖z‖ ≤ A * (‖(IY (Q z)).val‖ + ‖z.val 0‖) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro μ X F TY IY Q hQ
  let jetRead : X 1 1 →L[ℝ] Lp (NativeCoordinate 1) 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (1 + 1) => MeasureTheory.Lp
        (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
      (0 : Fin (1 + 1))).comp (X 1 1).subtypeL
  have hi : Function.Injective jetRead := by
    intro x y h
    let enc (u : X 1 1) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference.val.val S.nativeAdjoint 1 1 := ⟨u.val,u.property⟩
    have hh : enc x = enc y :=
      AdjointZeroJetFaithfulness.zeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume h
    exact Subtype.ext (congrArg Subtype.val hh)
  obtain ⟨A,hA,ha⟩ := fredholm_with_injective_read Q jetRead hQ hi
  let j := IY.symm.toContinuousLinearMap
  refine ⟨A*(‖j‖+1),by positivity,?_⟩
  intro z
  have hj : ‖Q z‖ ≤ ‖j‖ * ‖(IY (Q z)).val‖ := by
    have he : j (IY (Q z)) = Q z := IY.symm_apply_apply _
    exact (congrArg norm he.symm).le.trans (j.le_opNorm (IY (Q z)))
  refine (ha z).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  change ‖Q z‖ + ‖z.val 0‖ ≤ _
  linarith only [hj,norm_nonneg (IY (Q z)).val,
    mul_nonneg (norm_nonneg j) (norm_nonneg (z.val 0))]

theorem observed_native_tower :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let Y := ASDLinearization.TargetSpace μ 1
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let pack := fun (k : ℕ) (t : X 0 k × X 2 k) => (WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) t.1.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) t.2.val) : Y)
    ∀ (L B : P → NativeCoordinate 1 →L[ℝ] NativePointRows)
      (TY : Submodule ℝ Y)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY)
      (Q : X 1 1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ), Q.IsFredholm →
    ∀ T₀ : X 1 1 →L[ℝ] Y,
    let T := TY.subtypeL.comp (IY.toContinuousLinearMap.comp Q)
    (∀ z : X 1 1,
      read (T z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
    (∀ z : X 1 1,
      read (T₀ z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q)) →
    (∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
      ∀ (y : X 1 k) (z : X 1 1) (f₀ : X 0 k) (f₂ : X 2 k),
        z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
        T₀ z = pack k (f₀,f₂) →
        ∀ w : X 1 (k+1), w.val 0 = y.val 0 →
          ‖w‖ ≤ C * (‖y‖ + ‖f₀‖ + ‖f₂‖)) →
    (∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (R q ((C x).val 0 q))).1 = -(WithLp.ofLp (B q (x.val 0 q))).1 ∧
          (WithLp.ofLp (R q ((C x).val 0 q))).2 = (WithLp.ofLp (B q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, R q ((M x).val 0 q) = L q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).2)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro μ X Y read s R pack L B TY IY Q hQ T₀ T hT hT₀ hUp hRows
  exact native_tower S hGeom L B T T₀ hT hT₀
    (low_observation S hGeom TY IY Q hQ) hUp hRows

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let Y := ASDLinearization.TargetSpace μ 1
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let pack := fun (k : ℕ) (t : X 0 k × X 2 k) => (WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) t.1.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) t.2.val) : Y)
    ∀ (L B : P → NativeCoordinate 1 →L[ℝ] NativePointRows)
      (TY : Submodule ℝ Y)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY)
      (Q : X 1 1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ), Q.IsFredholm →
    ∀ T₀ : X 1 1 →L[ℝ] Y,
    let T := TY.subtypeL.comp (IY.toContinuousLinearMap.comp Q)
    (∀ z : X 1 1,
      read (T z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
    (∀ z : X 1 1,
      read (T₀ z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q)) →
    (∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
      ∀ (y : X 1 k) (z : X 1 1) (f₀ : X 0 k) (f₂ : X 2 k),
        z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
        T₀ z = pack k (f₀,f₂) →
        ∀ w : X 1 (k+1), w.val 0 = y.val 0 →
          ‖w‖ ≤ C * (‖y‖ + ‖f₀‖ + ‖f₂‖)) →
    (∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (R q ((C x).val 0 q))).1 = -(WithLp.ofLp (B q (x.val 0 q))).1 ∧
          (WithLp.ofLp (R q ((C x).val 0 q))).2 = (WithLp.ofLp (B q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, R q ((M x).val 0 q) = L q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).2)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖) := observed_native_tower.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheObservedLowFredholmMapBoundsTheThreeJetTower
