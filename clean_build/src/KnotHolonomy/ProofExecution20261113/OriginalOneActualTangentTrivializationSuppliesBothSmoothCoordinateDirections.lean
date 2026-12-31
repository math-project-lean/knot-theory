import KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders
import KnotHolonomy.ProofExecution20261113.OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualTangentTrivializationSuppliesBothSmoothCoordinateDirections

universe u

theorem one_actual_tangent_trivialization_supplies_both_smooth_coordinate_directions :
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
      ∀ a : P,
      let T := trivializationAt (Model 4) (TangentSpace (𝓡 4) : P → Type) a
      let U := T.baseSet
      ∃ E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
        (∀ q ∈ U, ∀ i : Fin 4, smooth (fun x => E x i) q) ∧
        (∀ q ∈ U, ∀ V : VF, smooth V q → ∀ i : Fin 4,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (V x) i) q) ∧
        (∀ q ∈ U, ∀ i : Fin 4,
          E q i = T.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ i)) ∧
        (∀ q ∈ U, ∀ (v : TangentSpace (𝓡 4) q) (i : Fin 4),
          (E q).repr v i = (T.continuousLinearMapAt ℝ q v).ofLp i) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P VF smooth a T U
  classical
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let L : ∀ x : P, TangentSpace (𝓡 4) x ≃L[ℝ] Model 4 := fun x =>
    if hx : x ∈ U then T.continuousLinearEquivAt ℝ x hx
    else VectorBundle.continuousLinearEquivAt ℝ (Model 4) (TangentSpace (𝓡 4)) x
  have hL (x : P) (hx : x ∈ U) : L x = T.continuousLinearEquivAt ℝ x hx :=
    by simp [L, hx]
  let E := fun x : P => b.toBasis.map (L x).symm.toLinearEquiv
  have readVec (x : P) (hx : x ∈ U) (v : TangentSpace (𝓡 4) x) :
      (T ⟨x, v⟩).2 = L x v := by
    exact congrArg (fun e : TangentSpace (𝓡 4) x ≃L[ℝ] Model 4 => e v) (hL x hx).symm
  have readCoeff (x : P) (v : TangentSpace (𝓡 4) x) (i : Fin 4) :
      (E x).repr v i = (L x v).ofLp i := by
    change b.toBasis.repr (L x v) i = _
    exact b.coe_toBasis_repr_apply (L x v) i
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro q hq i
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (fun _ : P => b i) q :=
      contMDiffAt_const
    apply (T.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (s := fun x => E x i) hq).2
    apply hc.congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds hq] with x hx
    change (T ⟨x, E x i⟩).2 = b i
    rw [readVec x hx]
    exact (L x).apply_symm_apply (b i)
  · intro q hq V hV i
    have hv := (T.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞) (s := V) hq).1 hV
    have hp : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun x => (T ⟨x, V x⟩).2.ofLp i) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.contMDiffAt.comp q hv
    apply hp.congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds hq] with x hx
    change (E x).repr (V x) i = (T ⟨x, V x⟩).2.ofLp i
    rw [readCoeff, readVec x hx]
  · intro q hq i
    change (L q).symm (b i) = T.symmL ℝ q (b i)
    rw [hL q hq]
    exact congrFun (T.symm_continuousLinearEquivAt_eq (R := ℝ) hq) (b i)
  · intro q hq v i
    rw [readCoeff, T.continuousLinearMapAt_apply_of_mem ℝ hq v, readVec q hq]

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
      ∀ a : P,
      let T := trivializationAt (Model 4) (TangentSpace (𝓡 4) : P → Type) a
      let U := T.baseSet
      ∃ E : ∀ q : P, Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
        (∀ q ∈ U, ∀ i : Fin 4, smooth (fun x => E x i) q) ∧
        (∀ q ∈ U, ∀ V : VF, smooth V q → ∀ i : Fin 4,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => (E x).repr (V x) i) q) ∧
        (∀ q ∈ U, ∀ i : Fin 4,
          E q i = T.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ i)) ∧
        (∀ q ∈ U, ∀ (v : TangentSpace (𝓡 4) q) (i : Fin 4),
          (E q).repr v i = (T.continuousLinearMapAt ℝ q v).ofLp i) := one_actual_tangent_trivialization_supplies_both_smooth_coordinate_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualTangentTrivializationSuppliesBothSmoothCoordinateDirections
