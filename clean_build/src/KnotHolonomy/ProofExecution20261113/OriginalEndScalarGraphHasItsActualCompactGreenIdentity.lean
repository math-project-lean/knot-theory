import KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphSmoothCoreKernelIsActuallyZero
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarTraceHasItsActualCompactGreenTest

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphHasItsActualCompactGreenIdentity

set_option linter.unusedVariables false in
def ExpectedWholeB2360 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let A := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) => (![
      v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    let grad := fun (f : P → ℝ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (e q i)) : L)
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    ∃ Q : X →L[ℝ] WithLp 2 W,
      (∀ x : X, ∀ᵐ q ∂μ,
        (∀ i : Fin 3, (WithLp.ofLp (Q x)).1 q i = curl (A x q) i) ∧
          (WithLp.ofLp (Q x)).2 q = div (A x q)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 ≤ 4 * ‖A x‖ ^ 2) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      (∀ x : X, Q x = 0 ↔ ∀ᵐ q ∂μ, (∀ i : Fin 3, curl (A x q) i = 0) ∧ div (A x q) = 0) ∧
      (∀ (f : P → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        MemLp (grad f) 2 μ →
        let zeroRead := fun (x : X) => (WithLp.ofLp x.val).1
        let δ := fun (x : X) => (WithLp.ofLp (Q x)).2
        MemLp f 2 μ ∧
        ∀ x : X,
          Integrable (fun q => ⟪zeroRead x q, grad f q⟫_ℝ) μ ∧
          Integrable (fun q => f q * δ x q) μ ∧
          (∫ q, ⟪zeroRead x q, grad f q⟫_ℝ ∂μ) = (∫ q, f q * δ x q ∂μ)) ∧
      ∀ (p₀ : S3) (a : Core), Q (inGraph a) = 0 →
        (∀ q : P, a.val q = 0) ∧ inGraph a = 0

open KnotHolonomy.Family.KnotComplement

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem pairedRepresentative
    {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure M} (u : Lp E 2 μ) {v : M → E} (hv : MemLp v 2 μ) :
    Integrable (fun q => ⟪u q, v q⟫_ℝ) μ ∧
      ⟪u, hv.toLp v⟫_ℝ = ∫ q, ⟪u q, v q⟫_ℝ ∂μ := by
  have hae : (fun q => ⟪u q, hv.toLp v q⟫_ℝ) =ᵐ[μ] fun q => ⟪u q, v q⟫_ℝ := by
    filter_upwards [hv.coeFn_toLp] with q hq
    rw [hq]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) u (hv.toLp v)).congr hae,
    (L2.inner_def u (hv.toLp v)).trans (integral_congr_ae hae)⟩

private theorem scalarPairedRepresentative
    {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (u : Lp ℝ 2 μ) {v : M → ℝ} (hv : MemLp v 2 μ) :
    Integrable (fun q => v q * u q) μ ∧
      ⟪hv.toLp v, u⟫_ℝ = ∫ q, v q * u q ∂μ := by
  have hs := pairedRepresentative u hv
  simpa only [Real.inner_apply, mul_comm, real_inner_comm] using hs

private theorem spanClosureFunctional_zero
    {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (graph : A → E)
    (D : (Submodule.span ℝ (range graph)).topologicalClosure →L[ℝ] ℝ)
    (hD : ∀ a : A, D ⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)⟩ = 0) :
    ∀ x, D x = 0 := by
  let Y := Submodule.span ℝ (range graph)
  let X := Y.topologicalClosure
  let inc : Y → X := Set.inclusion (Submodule.le_topologicalClosure Y)
  have hspan (y : E) (hy : y ∈ Y) : D ⟨y, Submodule.le_topologicalClosure Y hy⟩ = 0 := by
    refine Submodule.span_induction (p := fun y hy =>
      D ⟨y, Submodule.le_topologicalClosure Y hy⟩ = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      exact hD a
    · exact map_zero D
    · intro u v hu hv hdu hdv
      change D ((⟨u, Submodule.le_topologicalClosure Y hu⟩ : X) +
        (⟨v, Submodule.le_topologicalClosure Y hv⟩ : X)) = 0
      rw [map_add, hdu, hdv, add_zero]
    · intro c u hu hdu
      change D (c • (⟨u, Submodule.le_topologicalClosure Y hu⟩ : X)) = 0
      rw [map_smul, hdu, smul_zero]
  have hDense : DenseRange inc :=
    (denseRange_inclusion_iff (Submodule.le_topologicalClosure Y)).2 subset_rfl
  have hClosed : IsClosed {x : X | D x = 0} := isClosed_eq D.continuous continuous_const
  have hSubset : range inc ⊆ {x : X | D x = 0} := by
    rintro _ ⟨y, rfl⟩
    exact hspan y y.property
  intro x
  exact closure_minimal hSubset hClosed (hDense x)

run_cmd Lean.logInfo "B2360:PAIRING_AND_CLOSED_KERNEL"

/-- The compact Green identity extends along the literal graph closure. Applying
it at an original smooth-core point supplies the weak tests for the same kernel. -/
theorem the_same_original_end_scalar_graph_has_its_actual_compact_green_identity :
    ExpectedWholeB2360 := by
  classical
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
    A curl div grad inGraph
  obtain ⟨Q, hRows, hBound, hEnergy, hZeroRows, hCoreKernel⟩ :=
    OriginalEndScalarGraphSmoothCoreKernelIsActuallyZero.the_same_original_end_scalar_graph_smooth_core_kernel_is_actually_zero
      K n hn hnu
  let readX : X →L[ℝ] H :=
    ((ContinuousLinearMap.fst ℝ H H₁).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).toContinuousLinearMap).comp X.subtypeL
  let δX : X →L[ℝ] Lp ℝ 2 μ :=
    ((ContinuousLinearMap.snd ℝ H (Lp ℝ 2 μ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H (Lp ℝ 2 μ)).toContinuousLinearMap).comp Q
  have hGreen (f : P → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hs : HasCompactSupport f) (hgrad : MemLp (grad f) 2 μ) :
      MemLp f 2 μ ∧ ∀ x : X,
        Integrable (fun q => ⟪readX x q, grad f q⟫_ℝ) μ ∧
        Integrable (fun q => f q * δX x q) μ ∧
        (∫ q, ⟪readX x q, grad f q⟫_ℝ ∂μ) = ∫ q, f q * δX x q ∂μ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hnR
    have hfLp : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hs
    let left : X →L[ℝ] ℝ := (innerSL ℝ (hgrad.toLp (grad f))).comp readX
    let right : X →L[ℝ] ℝ := (innerSL ℝ (hfLp.toLp f)).comp δX
    have hleft (x : X) :
        Integrable (fun q => ⟪readX x q, grad f q⟫_ℝ) μ ∧
        left x = ∫ q, ⟪readX x q, grad f q⟫_ℝ ∂μ := by
      have hp := pairedRepresentative (readX x) hgrad
      exact ⟨hp.1, (real_inner_comm _ _).trans hp.2⟩
    have hright (x : X) :
        Integrable (fun q => f q * δX x q) μ ∧
        right x = ∫ q, f q * δX x q ∂μ :=
      scalarPairedRepresentative (δX x) hfLp
    have hGen (a : Core) : (left - right) (inGraph a) = 0 := by
      let δ (q : P) := -(∑ i : Fin 3,
        CovariantSobolev.jetAt ℝ g Dref (T a.val) 1 q ![e q i, e q i])
      have h0 : (readX (inGraph a) : P → L) =ᵐ[μ] readZero a.val :=
        a.property.2.2.1.coeFn_toLp
      have hJ : (A (inGraph a) : P → V) =ᵐ[μ] readJet a.val :=
        a.property.2.2.2.coeFn_toLp
      have hδ : (δX (inGraph a) : P → ℝ) =ᵐ[μ] δ := by
        filter_upwards [hRows (inGraph a), hJ] with q hq hj
        change (WithLp.ofLp (Q (inGraph a))).2 q = δ q
        rw [hq.2, hj]
      have hsmooth :=
        OriginalEndScalarTraceHasItsActualCompactGreenTest.the_original_end_scalar_trace_has_its_actual_compact_green_test
          K n hn hnu a.val a.property.1
      have hcore : (∫ q, ⟪readZero a.val q, grad f q⟫_ℝ ∂μ) =
          ∫ q, f q * δ q ∂μ :=
        (hsmooth.2.2 f hf hs).2.2
      have hreadZeroIntegral : (∫ q, ⟪readX (inGraph a) q, grad f q⟫_ℝ ∂μ) =
          ∫ q, ⟪readZero a.val q, grad f q⟫_ℝ ∂μ :=
        integral_congr_ae (h0.mono (fun q hq =>
          congrArg (fun v : L => ⟪v, grad f q⟫_ℝ) hq))
      have hδIntegral : (∫ q, f q * δX (inGraph a) q ∂μ) =
          ∫ q, f q * δ q ∂μ :=
        integral_congr_ae (hδ.mono (fun q hq => congrArg (fun t : ℝ => f q * t) hq))
      change left (inGraph a) - right (inGraph a) = 0
      rw [(hleft _).2, (hright _).2, hreadZeroIntegral, hδIntegral, hcore, sub_self]
    have hClosed := spanClosureFunctional_zero graph (left - right) hGen
    refine ⟨hfLp, fun x => ⟨(hleft x).1, (hright x).1, ?_⟩⟩
    have hx : left x - right x = 0 := hClosed x
    rw [(hleft x).2, (hright x).2] at hx
    exact sub_eq_zero.mp hx
  refine ⟨Q, hRows, hBound, hEnergy, hZeroRows, hGreen, ?_⟩
  intro p₀ a hzero
  apply hCoreKernel p₀ a hzero
  intro f hf hs hgrad
  have h0 : (readX (inGraph a) : P → L) =ᵐ[μ] readZero a.val :=
    a.property.2.2.1.coeFn_toLp
  have hz : δX (inGraph a) = 0 := by
    change (WithLp.ofLp (Q (inGraph a))).2 = 0
    rw [hzero]
    rfl
  have hzAE : (δX (inGraph a) : P → ℝ) =ᵐ[μ] 0 := by
    rw [hz]
    exact Lp.coeFn_zero ℝ 2 μ
  calc
    (∫ q, ⟪readZero a.val q, grad f q⟫_ℝ ∂μ) =
        ∫ q, ⟪readX (inGraph a) q, grad f q⟫_ℝ ∂μ :=
      integral_congr_ae (h0.mono (fun q hq =>
        congrArg (fun v : L => ⟪v, grad f q⟫_ℝ) hq.symm))
    _ = ∫ q, f q * δX (inGraph a) q ∂μ := ((hGreen f hf hs hgrad).2 (inGraph a)).2.2
    _ = 0 := by
      calc
        _ = ∫ _q : P, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hzAE] with q hq
          rw [show δX (inGraph a) q = 0 from hq, mul_zero]
        _ = _ := integral_zero _ _

run_cmd Lean.logInfo "B2360:KERNEL_EOF"


end KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphHasItsActualCompactGreenIdentity
