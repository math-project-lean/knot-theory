import KnotHolonomy.ProofExecution20261113.OriginalFourSmoothCutTensorsFromTheSameOrdinaryFrameAndTheLocalTarget
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
import KnotHolonomy.ProofExecution20261113.OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms
import KnotHolonomy.ProofExecution20261113.OriginalTheHalfTurnProjectionVanishesOnAnyActualAxisReading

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
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalFourSmoothCutTensorsFromTheSameOrdinaryFrameAndTheLocalTarget
open OriginalTheSameFourCompactSmoothPairsAreActualNativeHighArguments
open OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms
open OriginalTheHalfTurnProjectionVanishesOnAnyActualAxisReading

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryCoreSuppliesBothUnrotatedRowsAndTheirPhysicalTurns

universe u

private theorem cutoff_axis
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Ω → Type} {W : Ω → Type u}
    [∀ q, AddCommGroup (W q)] [∀ q, Module ℝ (W q)]
    (I : ∀ q, W q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
    (j : ∀ q, W q) (D : ∀ q, V q → W q) (a : ∀ q, V q → ℝ)
    (r : ∀ q, V q → SU2HilbertTrace.HilbertSU2)
    (hD : ∀ q v, D q v = a q v • j q)
    (hr : ∀ᵐ q ∂μ, ∀ v, r q v = I q (D q v)) :
    ∀ᵐ q ∂μ, ∀ v, ∃ s : ℝ, r q v = s • I q (j q) := by
  filter_upwards [hr] with q h
  change ∀ v, r q v = I q (D q v) at h
  intro v
  exact ⟨a q v, (h v).trans ((congrArg (I q) (hD q v)).trans ((I q).map_smul _ _))⟩

private theorem cutoff_bracket
    {V : Type} {W : Type u} [AddCommGroup W] [Module ℝ W]
    (I : W ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
    (j : W) (φ : ℝ) (P Z F : Fin 4 → V → W)
    (a : Fin 4 → V → ℝ) (b : ℝ)
    (R : Fin 4 → V → V → W)
    (hP : ∀ i v, P i v = a i v • j)
    (hZ : ∀ i v, Z i v = b • F i v) :
    let C := fun (x y : SU2HilbertTrace.HilbertSU2) =>
      SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual x) y
    (∀ i x w, I (R i x w) =
      φ • (C (I (P i x)) (I (Z i w)) - C (I (P i w)) (I (Z i x)))) →
    ∀ i x w, I (R i x w) =
      φ • (C (a i x • I j) (b • I (F i w)) - C (a i w • I j) (b • I (F i x))) := by
  intro C h i x w
  have hp (v : V) : I (P i v) = a i v • I j :=
    (congrArg I (hP i v)).trans (I.map_smul _ _)
  have hz (v : V) : I (Z i v) = b • I (F i v) :=
    (congrArg I (hZ i v)).trans (I.map_smul _ _)
  rw [h i x w, hp x, hp w, hz w, hz x]

theorem one_ordinary_core_supplies_both_unrotated_rows_and_their_physical_turns :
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
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      ∀ U : Set P, IsOpen U → ∀ η ξ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η → tsupport η ⊆ U →
      let φ := S.weight
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q, 0 < φ q) →
      ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
        (F : ASDClosedGraph.TwoForm S.bundle)
        (E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q ∈ U, ∀ i, smooth (fun x => E x i) q) →
      (∀ q ∈ U, ∀ V : VF, smooth V q → ∀ i : Fin 4,
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (V x) i) q) →
      (∀ q ∈ U, good (fun x => j x 0) q) →
      (∀ q ∈ U, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ∀ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2)
          (T : X → X → P → NativePointRows),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) →
        (∀ᵐ q ∂μ, SU2HilbertTrace.toMatrix (jRead q) * SU2HilbertTrace.toMatrix (jRead q) = -1) →
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) →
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
        ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
        ∃ R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle,
          (∀ i, ∀ᵐ q ∂μ, T (p i) (z i) q =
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
            let p₀ := fun (i : Fin 4) (v : V) => (η q * (E q).repr v i) • j₀
            let z₀ := fun (i : Fin 4) (v : V) =>
              (η q * ξ q / (4 * φ q)) • I (F q ![E q i,v])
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
  intro g μ ad m X Tensor enc PhysOne R₁ P₁ U hU η ξ hη hξ hc hsub φ hφ hpos
    j F E VF smooth good hE hcoord hj hlocal color readX T jRead w w' hsep hrot hsq hslot hraw
  obtain ⟨Pz, Zz, hPz, hZz, hzero, hP, hZ⟩ :=
    four_smooth_cut_tensors_from_the_same_ordinary_frame_and_the_local_target
      S U hU η ξ hη hξ hc hsub hφ hpos j F E hE hcoord hj hlocal
  have haxis := (the_half_turn_projection_vanishes_on_any_actual_axis_reading
    X R₁ P μ (fun q => TangentSpace (𝓡 4) q) readX hsep jRead hsq hrot).2.2.1
  have hkill (i : Fin 4) (x : X) (hx : PhysOne x (Pz i)) : P₁ x = 0 :=
    haxis x (cutoff_axis (V := fun q : P => TangentSpace (𝓡 4) q)
      (W := ASDAdjoint.Fiber S.bundle) color (fun q => j q 0)
      (fun q v => Pz i q ![v]) (fun q v => η q * (E q).repr v i)
      (readX x) (hP i) (hslot x (Pz i) hx))
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  obtain ⟨p, z, hp, hreal⟩ :=
    the_same_four_compact_smooth_pairs_are_actual_native_high_arguments
      S hG hFrame hν X hX P₁ Pz Zz hPz hZz (tsupport η) hc hzero hkill
  obtain ⟨R, Y₁, hprod, hforms⟩ :=
    the_compact_physical_bracket_gives_both_actual_alternating_forms
      S hG hFrame hν X hX Pz Zz hPz hZz (tsupport η) hc hzero j color readX T
      (fun i x => hslot x (Pz i)) (fun i x => hslot x (Zz i)) hraw
  refine ⟨p, z, hp, R, Y₁, ?_, ?_⟩
  · intro i
    exact hprod i (p i) (z i) (hreal i).1 (hreal i).2.1
  filter_upwards [hforms] with q hq
  obtain ⟨hR, hY⟩ := hq
  refine ⟨?_, hY⟩
  exact cutoff_bracket (V := TangentSpace (𝓡 4) q) (color q) (j q 0) (φ q)
    (fun i v => Pz i q ![v]) (fun i v => Zz i q ![v]) (fun i v => F q ![E q i,v])
    (fun i v => η q * (E q).repr v i) (η q * ξ q / (4 * φ q))
    (fun i x w => R i q ![x,w]) (fun i => hP i q) (fun i => hZ i q) hR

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
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      ∀ U : Set P, IsOpen U → ∀ η ξ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η → tsupport η ⊆ U →
      let φ := S.weight
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q, 0 < φ q) →
      ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
        (F : ASDClosedGraph.TwoForm S.bundle)
        (E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q ∈ U, ∀ i, smooth (fun x => E x i) q) →
      (∀ q ∈ U, ∀ V : VF, smooth V q → ∀ i : Fin 4,
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (V x) i) q) →
      (∀ q ∈ U, good (fun x => j x 0) q) →
      (∀ q ∈ U, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ∀ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2)
          (T : X → X → P → NativePointRows),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) →
        (∀ᵐ q ∂μ, SU2HilbertTrace.toMatrix (jRead q) * SU2HilbertTrace.toMatrix (jRead q) = -1) →
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) →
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
        ∃ p z : Fin 4 → X, (∀ i, P₁ (p i) = 0) ∧
        ∃ R Y₁ : Fin 4 → ASDClosedGraph.TwoForm S.bundle,
          (∀ i, ∀ᵐ q ∂μ, T (p i) (z i) q =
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
            let p₀ := fun (i : Fin 4) (v : V) => (η q * (E q).repr v i) • j₀
            let z₀ := fun (i : Fin 4) (v : V) =>
              (η q * ξ q / (4 * φ q)) • I (F q ![E q i,v])
            (∀ i x w, I (R i q ![x,w]) =
              φ q • (C (p₀ i x) (z₀ i w) - C (p₀ i w) (z₀ i x))) ∧
            (∀ i x w, I (Y₁ i q ![x,w]) = -K (I (sd (R i q) ![x,w]))) := one_ordinary_core_supplies_both_unrotated_rows_and_their_physical_turns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryCoreSuppliesBothUnrotatedRowsAndTheirPhysicalTurns
