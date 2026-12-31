import KnotHolonomy.ProofExecution20261113.OriginalOneActualTangentTrivializationSuppliesBothSmoothCoordinateDirections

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactlySupportedOrdinaryCutHasOneActualSmoothTangentFrame

universe u

theorem every_compactly_supported_ordinary_cut_has_one_actual_smooth_tangent_frame :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      ∀ (a : P) (O : Set P), IsOpen O → a ∈ O →
      let T := trivializationAt (Model 4) (TangentSpace (𝓡 4) : P → Type) a
      let U := T.baseSet
      ∃ V : Set P, IsOpen V ∧ a ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ O ∩ U ∧
      ∃ E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
        (∀ q ∈ V, ∀ i : Fin 4, smooth (fun x => E x i) q) ∧
        (∀ q ∈ V, ∀ W : VF, smooth W q → ∀ i : Fin 4,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (W x) i) q) ∧
        (∀ η : P → ℝ, tsupport η ⊆ V → HasCompactSupport η) ∧
        ∃ η : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η ∧
          (∀ q, η q ∈ Icc (0 : ℝ) 1) ∧ tsupport η ⊆ V ∧ η =ᶠ[𝓝 a] (fun _ => 1) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P VF smooth a O hO ha T U
  have haU : a ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ a
  have hOU : O ∩ U ∈ 𝓝 a :=
    inter_mem (hO.mem_nhds ha) (T.open_baseSet.mem_nhds haU)
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) a).mem_iff.mp hOU
  let V : Set P := Function.support χ
  have hVc : IsCompact (closure V) := χ.hasCompactSupport
  have hVO : closure V ⊆ O ∩ U := hχ
  have hVU : V ⊆ U := fun _ hx => (hVO (subset_closure hx)).2
  obtain ⟨E, hE, hRead, -, -⟩ :=
    OriginalOneActualTangentTrivializationSuppliesBothSmoothCoordinateDirections.one_actual_tangent_trivialization_supplies_both_smooth_coordinate_directions S a
  refine ⟨V, χ.isOpen_support, χ.c_mem_support, hVc, hVO, E,
    fun q hq => hE q (hVU hq), fun q hq => hRead q (hVU hq), ?_, ?_⟩
  · intro η hη
    exact hVc.of_isClosed_subset isClosed_closure (hη.trans subset_closure)
  · obtain ⟨η, -, hη⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) a).mem_iff.mp χ.support_mem_nhds
    exact ⟨η, η.contMDiff, fun _ => η.mem_Icc, hη, η.eventuallyEq_one⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      ∀ (a : P) (O : Set P), IsOpen O → a ∈ O →
      let T := trivializationAt (Model 4) (TangentSpace (𝓡 4) : P → Type) a
      let U := T.baseSet
      ∃ V : Set P, IsOpen V ∧ a ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ O ∩ U ∧
      ∃ E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
        (∀ q ∈ V, ∀ i : Fin 4, smooth (fun x => E x i) q) ∧
        (∀ q ∈ V, ∀ W : VF, smooth W q → ∀ i : Fin 4,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (W x) i) q) ∧
        (∀ η : P → ℝ, tsupport η ⊆ V → HasCompactSupport η) ∧
        ∃ η : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η ∧
          (∀ q, η q ∈ Icc (0 : ℝ) 1) ∧ tsupport η ⊆ V ∧ η =ᶠ[𝓝 a] (fun _ => 1) := every_compactly_supported_ordinary_cut_has_one_actual_smooth_tangent_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactlySupportedOrdinaryCutHasOneActualSmoothTangentFrame
