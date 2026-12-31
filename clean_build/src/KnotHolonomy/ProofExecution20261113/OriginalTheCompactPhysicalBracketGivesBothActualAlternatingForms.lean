import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTurnOnCoefficientSlotsForcesTheExactNegativeHighRow

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms

universe u

private theorem choose_section {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {D : P → Type*} (zero : ∀ q, D q) (good : ∀ q, D q → Prop)
    (h : ∀ᵐ q ∂μ, ∃ F, good q F) :
    ∃ R : ∀ q, D q, ∀ᵐ q ∂μ, good q (R q) := by
  classical
  let R (q : P) := if e : ∃ F, good q F then e.choose else zero q
  refine ⟨R, ?_⟩
  filter_upwards [h] with q hq
  unfold R
  split
  · exact hq.choose_spec
  · contradiction

theorem the_compact_physical_bracket_gives_both_actual_alternating_forms :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      let g := S.metricData.metric
      let μ := S.measure
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (Pz Zz : Fin 4 → Tensor),
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
        ∀ L : Set P, IsCompact L →
        (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2)
          (T : X → X → P → NativePointRows),
        let φ := S.weight
        (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (Pz i q ![v])) →
        (∀ (i : Fin 4) (x : X), PhysOne x (Zz i) →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (Zz i q ![v])) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            T p z q = r (sd F) ∧
            (∀ x w, color q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
        ∃ R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle,
          (∀ (i : Fin 4) (p' z' : X),
            PhysOne p' (Pz i) → PhysOne z' (Zz i) →
            ∀ᵐ q ∂μ, T p' z' q =
              WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
                ASDDomains.coefficientBasis
                ((ASDClosedGraph.selfDualPart S.bundle g (R i)) q).toContinuousMultilinearMap)) ∧
          ∀ᵐ q ∂μ,
            let V := TangentSpace (𝓡 4) q
            let Wq := ASDAdjoint.Fiber S.bundle q
            let I := color q
            let j₀ := I (j q 0)
            let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
              (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
            let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
              SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
            let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
            let p₀ := fun (i : Fin 4) (v : V) => I (Pz i q ![v])
            let z₀ := fun (i : Fin 4) (v : V) => I (Zz i q ![v])
            (∀ i x w, I (R i q ![x,w]) =
              φ q • (C (p₀ i x) (z₀ i w) - C (p₀ i w) (z₀ i x))) ∧
            (∀ i x w, I (Y₁ i q ![x,w]) = -K (I (sd (R i q) ![x,w]))) := by
  intro Knot disk ν omega S hG hFrame hν G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro g μ ad _m X hX _Tensor _enc _PhysOne Pz Zz hPz hZz L hL hzero
    j color readX T φ hp hz hraw
  obtain ⟨p, z, _, hpairs⟩ :=
    the_same_four_compact_smooth_pairs_are_actual_native_high_arguments
      S hG hFrame hν X hX 0 Pz Zz hPz hZz L hL hzero (fun _ _ _ => rfl)
  let D := fun q : P => TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q
  let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
    SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
  let slots := fun (i : Fin 4) (q : P) (F : D q) =>
    ∀ x w, color q (F ![x,w]) =
      φ q • (C (color q (Pz i q ![x])) (color q (Zz i q ![w])) -
        C (color q (Pz i q ![w])) (color q (Zz i q ![x])))
  have hex (i : Fin 4) : ∃ R : ∀ q, D q, ∀ᵐ q ∂μ, slots i q (R q) := by
    apply choose_section (D := D) (fun _ => 0) (slots i)
    filter_upwards [hraw (p i) (z i), hp i (p i) (hpairs i).1,
      hz i (z i) (hpairs i).2.1] with q hq h₁ h₂
    obtain ⟨F, _, hF⟩ := hq
    refine ⟨F, ?_⟩
    intro x w
    rw [hF x w, h₁ x, h₂ w, h₁ w, h₂ x]
  choose R hR using hex
  let turn (q : P) : ASDAdjoint.Fiber S.bundle q →L[ℝ] ASDAdjoint.Fiber S.bundle q :=
    let I := color q
    letI : FiniteDimensional ℝ (ASDAdjoint.Fiber S.bundle q) :=
      FiniteDimensional.of_injective I.toLinearMap I.injective
    let A := SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (I (j q 0)))
    let K := (1 / 2 : ℝ) • A.toLinearMap
    (I.symm.toLinearMap.comp ((-K).comp I.toLinearMap)).toContinuousLinearMap
  let Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle := fun i q =>
    (turn q).compContinuousAlternatingMap (ASDClosedGraph.selfDualPart S.bundle g (R i) q)
  refine ⟨R, Y₁, ?_, ?_⟩
  · intro i p' z' hp' hz'
    filter_upwards [hraw p' z', hp i p' hp', hz i z' hz', hR i] with q hq h₁ h₂ hr
    obtain ⟨F, ht, hF⟩ := hq
    have he : F = R i q := by
      apply ContinuousAlternatingMap.ext
      intro s
      have hs : s = ![s 0, s 1] := by
        funext k
        fin_cases k <;> rfl
      apply (color q).injective
      rw [hs, hF (s 0) (s 1), hr (s 0) (s 1), h₁ (s 0), h₂ (s 1), h₁ (s 1), h₂ (s 0)]
    rw [he] at ht
    exact ht
  · have hall : ∀ᵐ q ∂μ, ∀ i, slots i q (R i q) := ae_all_iff.mpr hR
    filter_upwards [hall] with q hq
    refine ⟨hq, ?_⟩
    intro i x w
    change color q ((color q).symm
      (-((1 / 2 : ℝ) • C (color q (j q 0))
        (color q (ASDClosedGraph.selfDualPart S.bundle g (R i) q ![x,w]))))) = _
    exact (color q).apply_symm_apply _

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      let g := S.metricData.metric
      let μ := S.measure
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (Pz Zz : Fin 4 → Tensor),
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) →
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) →
        ∀ L : Set P, IsCompact L →
        (∀ i, ∀ q ∉ L, Pz i q = 0 ∧ Zz i q = 0) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2)
          (T : X → X → P → NativePointRows),
        let φ := S.weight
        (∀ (i : Fin 4) (x : X), PhysOne x (Pz i) →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (Pz i q ![v])) →
        (∀ (i : Fin 4) (x : X), PhysOne x (Zz i) →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (Zz i q ![v])) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            T p z q = r (sd F) ∧
            (∀ x w, color q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
        ∃ R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle,
          (∀ (i : Fin 4) (p' z' : X),
            PhysOne p' (Pz i) → PhysOne z' (Zz i) →
            ∀ᵐ q ∂μ, T p' z' q =
              WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout ad g q
                ASDDomains.coefficientBasis
                ((ASDClosedGraph.selfDualPart S.bundle g (R i)) q).toContinuousMultilinearMap)) ∧
          ∀ᵐ q ∂μ,
            let V := TangentSpace (𝓡 4) q
            let Wq := ASDAdjoint.Fiber S.bundle q
            let I := color q
            let j₀ := I (j q 0)
            let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
              (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
            let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
              SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
            let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
            let p₀ := fun (i : Fin 4) (v : V) => I (Pz i q ![v])
            let z₀ := fun (i : Fin 4) (v : V) => I (Zz i q ![v])
            (∀ i x w, I (R i q ![x,w]) =
              φ q • (C (p₀ i x) (z₀ i w) - C (p₀ i w) (z₀ i x))) ∧
            (∀ i x w, I (Y₁ i q ![x,w]) = -K (I (sd (R i q) ![x,w]))) := the_compact_physical_bracket_gives_both_actual_alternating_forms.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms
