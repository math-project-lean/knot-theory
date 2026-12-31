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
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalFourSmoothCutTensorsFromTheSameOrdinaryFrameAndTheLocalTarget

universe u

private theorem cut_slots
    {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W]
    (E : Module.Basis (Fin 4) ℝ V) (i : Fin 4) (c d : ℝ)
    (j : W) (F : V [⋀^Fin 2]→L[ℝ] W) :
    ∃ P Z : V [×1]→L[ℝ] W,
      (∀ v, P ![v] = (c * E.repr v i) • j) ∧
      (∀ v, Z ![v] = d • F ![E i,v]) := by
  let _ : FiniteDimensional ℝ V := E.finiteDimensional_of_finite
  let θ : V →L[ℝ] ℝ := (E.coord i).toContinuousLinearMap
  let L : V →L[ℝ] W := (c • θ).smulRight j
  let R : V →L[ℝ] W :=
    F.toContinuousMultilinearMap.toContinuousLinearMap ![E i,0] 1
  let pack := ContinuousMultilinearMap.ofSubsingleton ℝ V W (0 : Fin 1)
  refine ⟨pack L, pack (d • R), ?_, ?_⟩
  · intro v
    rfl
  · intro v
    have ht : Function.update (![E i,0] : Fin 2 → V) 1 v = ![E i,v] := by
      funext k
      fin_cases k <;> simp
    change d • F (Function.update (![E i,0] : Fin 2 → V) 1 v) = _
    rw [ht]

private theorem one_slot_zero
    {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (T : V [×1]→L[ℝ] W) (h : ∀ v, T ![v] = 0) : T = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have he : v = ![v 0] := by
    funext k
    fin_cases k
    rfl
  exact (congrArg T he).trans (h (v 0))

private theorem smooth_on_support
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (B : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry B)
    (T : ASDAdjoint.CovariantTensor B 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (L : Set P), IsClosed L →
      (∀ q ∉ L, T q = 0) →
      (∀ q ∈ L, ∀ V : ∀ x : P, TangentSpace (𝓡 4) x,
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
          (fun x => (⟨x, T x ![V x]⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber B))) q) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P L hL hzero hlocal
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations B J T).mpr
  intro O hO Y hY q hq
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hl : q ∈ L
  · have hs := hlocal q hl (Y 0) ((hY 0 q hq).contMDiffAt (hO.mem_nhds hq))
    apply hs.congr_of_eventuallyEq
    filter_upwards with x
    have he : (fun k => Y k x) = ![Y 0 x] := by
      funext k
      fin_cases k
      rfl
    exact congrArg (fun v => (⟨x, T x v⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber B))) he
  · apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
      (E := ASDAdjoint.Fiber B) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [hL.isOpen_compl.mem_nhds hl] with x hx
    simp [hzero x hx, Bundle.zeroSection]

theorem four_smooth_cut_tensors_from_the_same_ordinary_frame_and_the_local_target :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let ad := ASDAdjoint.AdjointModel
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
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      ∃ Pz Zz : Fin 4 → Tensor,
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) ∧
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) ∧
        (∀ i, ∀ q ∉ tsupport η, Pz i q = 0 ∧ Zz i q = 0) ∧
        (∀ i q v, Pz i q ![v] = (η q * (E q).repr v i) • j q 0) ∧
        (∀ i q v, Zz i q ![v] = (η q * ξ q / (4 * φ q)) • F q ![E q i,v]) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro ad U _hU η ξ hη hξ hcompact hsub φ hφ hpos j F E VF smooth good
    hE hcoord hj hF Tensor
  have hpairs (i : Fin 4) (q : P) :=
    cut_slots (V := TangentSpace (𝓡 4) q) (W := ASDAdjoint.Fiber S.bundle q)
      (E q) i (η q) (η q * ξ q / (4 * φ q)) (j q 0) (F q)
  choose Pz Zz hP hZ using hpairs
  have hzero (i : Fin 4) (q : P) (hq : q ∉ tsupport η) :
      Pz i q = 0 ∧ Zz i q = 0 := by
    have he : η q = 0 := (notMem_tsupport_iff_eventuallyEq.mp hq).self_of_nhds
    constructor
    · apply one_slot_zero
      intro v
      rw [hP i q v, he, zero_mul, zero_smul]
    · apply one_slot_zero
      intro v
      rw [hZ i q v, he, zero_mul, zero_div, zero_smul]
  have hclosed : IsClosed (tsupport η) := (show IsCompact (tsupport η) from hcompact).isClosed
  refine ⟨Pz, Zz, ?_, ?_, hzero, hP, hZ⟩
  · intro i
    apply smooth_on_support S.bundle S.adjoint (Pz i) (tsupport η) hclosed
      (fun q hq => (hzero i q hq).1)
    intro q hq V hV
    have hc := hcoord q (hsub hq) V hV i
    have hs := ((hη q).mul hc).smul_section (hj q (hsub hq))
    apply hs.congr_of_eventuallyEq
    filter_upwards with x
    exact congrArg (fun b : ASDAdjoint.Fiber S.bundle x =>
      (⟨x, b⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (hP i x (V x))
  · intro i
    apply smooth_on_support S.bundle S.adjoint (Zz i) (tsupport η) hclosed
      (fun q hq => (hzero i q hq).2)
    intro q hq V hV
    have hfour : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun _ : P => (4 : ℝ)) q :=
      contMDiffAt_const
    have hn : (4 : ℝ) * φ q ≠ 0 := mul_ne_zero (by norm_num) (hpos q).ne'
    have hr := ((hη q).mul (hξ q)).div₀ (hfour.mul (hφ q)) hn
    have hf := hF q (hsub hq) (fun x => E x i) V (hE q (hsub hq) i) hV
    apply (hr.smul_section hf).congr_of_eventuallyEq
    filter_upwards with x
    exact congrArg (fun b : ASDAdjoint.Fiber S.bundle x =>
      (⟨x, b⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (hZ i x (V x))

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let ad := ASDAdjoint.AdjointModel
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
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      ∃ Pz Zz : Fin 4 → Tensor,
        (∀ i, CovariantSobolev.SmoothTensor ad (Pz i)) ∧
        (∀ i, CovariantSobolev.SmoothTensor ad (Zz i)) ∧
        (∀ i, ∀ q ∉ tsupport η, Pz i q = 0 ∧ Zz i q = 0) ∧
        (∀ i q v, Pz i q ![v] = (η q * (E q).repr v i) • j q 0) ∧
        (∀ i q v, Zz i q ![v] = (η q * ξ q / (4 * φ q)) • F q ![E q i,v]) := four_smooth_cut_tensors_from_the_same_ordinary_frame_and_the_local_target.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourSmoothCutTensorsFromTheSameOrdinaryFrameAndTheLocalTarget
