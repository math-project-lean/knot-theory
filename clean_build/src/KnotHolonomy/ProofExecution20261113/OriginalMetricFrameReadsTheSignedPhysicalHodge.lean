import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricFrameReadsTheSignedPhysicalHodge

universe u

open PhysicalTangentMetric.PhysicalTangent

theorem metric_frame_reads_the_signed_physical_hodge :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  ∀ q : P,
    (∀ i j : Fin 4, g.tensor q (e q i) (e q j) = if i = j then 1 else 0) ∧
    (∀ (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
      ASDGeometry.hodgeAt G g q T ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] =
        τ q * T ![e q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
          e q (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))]) ∧
    ∀ β : F, ASDGeometry.hodgeAt G g q (β q) = β q →
      J (readZero β q) = τ q • readZero β q := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g V₂ F e readZero τ perm J q
  let B := CFCMetricReadout.originalMetricONB g q
  let A := B.repr.symm.toContinuousLinearEquiv.trans (toNativeCL g q)
  have hv (i : Fin 4) : e q i = (B i).val := by
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    rfl
  have ha (i : Fin 4) : A (EuclideanSpace.single i 1) = e q i := by
    change (B.repr.symm (EuclideanSpace.single i 1)).val = e q i
    rw [B.repr_symm_single, hv]
  have hon (i j : Fin 4) : g.tensor q (e q i) (e q j) = if i = j then 1 else 0 := by
    rw [hv, hv, ← inner_eq_g]
    exact B.inner_eq_ite i j
  have hh (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6) :
      ASDGeometry.hodgeAt G g q T ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] =
        τ q * T ![e q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
          e q (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))] := by
    have h := OriginalASDRegularSourcePRO002HigherHodgeFrame.same_physical_hodge_in_any_orthonormal_axes
      G g q A T (by intro i j; rw [ha, ha]; exact hon i j) k
    simpa only [ha, smul_eq_mul, τ] using h
  refine ⟨hon, hh, ?_⟩
  intro β hβ
  ext i
  have h := hh (β q) (ASDGeometry.complementaryPair i)
  have hi : ASDGeometry.complementaryPair (ASDGeometry.complementaryPair i) = i := by
    fin_cases i <;> rfl
  rw [hβ, hi] at h
  exact h

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  ∀ q : P,
    (∀ i j : Fin 4, g.tensor q (e q i) (e q j) = if i = j then 1 else 0) ∧
    (∀ (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
      ASDGeometry.hodgeAt G g q T ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)] =
        τ q * T ![e q (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
          e q (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))]) ∧
    ∀ β : F, ASDGeometry.hodgeAt G g q (β q) = β q →
      J (readZero β q) = τ q • readZero β q := metric_frame_reads_the_signed_physical_hodge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalMetricFrameReadsTheSignedPhysicalHodge
