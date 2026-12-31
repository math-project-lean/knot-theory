import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedTransitionSmoothness
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.Constructions.SumProd

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
universe u

open scoped Classical

-- The same local H4 inner product used by S4LocalTwistedCharts.
local instance : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

-- Draft: proofs below are candidates, not validated; parent qualification is pending.

run_cmd do let e ← IO.getStderr; e.putStrLn "B132:BEGIN:NOT_PASS"; e.flush

def plusPretrivialization :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4), Bundle.Pretrivialization S4LocalTwistedCharts.TensorModel (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) → S4) := by
  classical
  intro E a b
  exact {
    toFun := fun q : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) => (q.proj, if hp : q.proj ∈ S4LocalTwistedCharts.plusBase E a b then S4LocalTwistedCharts.plusEquiv E a b q.proj hp q.snd else 0)
    invFun := fun z : S4 × S4LocalTwistedCharts.TensorModel => (⟨z.1, if hp : z.1 ∈ S4LocalTwistedCharts.plusBase E a b then (S4LocalTwistedCharts.plusEquiv E a b z.1 hp).symm z.2 else 0⟩ : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E))
    source := (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) → S4) ⁻¹' (S4LocalTwistedCharts.plusBase E a b)
    target := (S4LocalTwistedCharts.plusBase E a b) ×ˢ Set.univ
    baseSet := S4LocalTwistedCharts.plusBase E a b
    open_baseSet := S4LocalTwistedCharts.plus_base_open E a b
    open_target := (S4LocalTwistedCharts.plus_base_open E a b).prod isOpen_univ
    source_eq := rfl
    target_eq := rfl
    proj_toFun := by intros; rfl
    map_source' := by intro q h; exact ⟨h, Set.mem_univ _⟩
    map_target' := by intro z h; exact h.1
    left_inv' := by
      intro q h
      cases q with
      | mk p v =>
        simp only [Set.mem_preimage] at h
        simp only [dif_pos h]
        simp
    right_inv' := by
      intro z h
      rcases z with ⟨p, v⟩
      simp only [Set.mem_prod, Set.mem_univ, and_true] at h
      simp only [dif_pos h]
      simp
  }

theorem plus_pretrivialization_values :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4),
  (fun q : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) => plusPretrivialization E a b q) =
    (fun q => (q.proj, if hp : q.proj ∈ S4LocalTwistedCharts.plusBase E a b then S4LocalTwistedCharts.plusEquiv E a b q.proj hp q.snd else 0)) ∧
  (fun z : S4 × S4LocalTwistedCharts.TensorModel => (plusPretrivialization E a b).toPartialEquiv.symm z) =
    (fun z : S4 × S4LocalTwistedCharts.TensorModel => (⟨z.1, if hp : z.1 ∈ S4LocalTwistedCharts.plusBase E a b then (let e : S4LocalTwistedCharts.TwistedPlus E z.1 ≃L[ℂ] S4LocalTwistedCharts.TensorModel := S4LocalTwistedCharts.plusEquiv E a b z.1 hp; (e.symm : S4LocalTwistedCharts.TensorModel ≃L[ℂ] S4LocalTwistedCharts.TwistedPlus E z.1) z.2) else 0⟩ : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E))) ∧
  (plusPretrivialization E a b).baseSet = S4LocalTwistedCharts.plusBase E a b ∧
  (plusPretrivialization E a b).source = (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) → S4) ⁻¹' (S4LocalTwistedCharts.plusBase E a b) ∧
  (plusPretrivialization E a b).target = (S4LocalTwistedCharts.plusBase E a b) ×ˢ Set.univ := by
  intro E a b
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem plus_pretrivialization_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4),
  (plusPretrivialization E a b).IsLinear ℂ ∧ (plusPretrivialization E a b).IsLinear ℝ := by
  classical
  intro E a b
  constructor
  · constructor
    intro p hp
    change p ∈ S4LocalTwistedCharts.plusBase E a b at hp
    change IsLinearMap ℂ (fun v => if h : p ∈ S4LocalTwistedCharts.plusBase E a b then S4LocalTwistedCharts.plusEquiv E a b p h v else 0)
    simp only [dif_pos hp]
    exact LinearMap.isLinearMap_of_compatibleSMul ℂ (S4LocalTwistedCharts.plusEquiv E a b p hp).toLinearMap
  · constructor
    intro p hp
    change p ∈ S4LocalTwistedCharts.plusBase E a b at hp
    change IsLinearMap ℝ (fun v => if h : p ∈ S4LocalTwistedCharts.plusBase E a b then S4LocalTwistedCharts.plusEquiv E a b p h v else 0)
    simp only [dif_pos hp]
    exact LinearMap.isLinearMap_of_compatibleSMul ℝ ((S4LocalTwistedCharts.plusEquiv E a b p hp).toLinearMap.restrictScalars ℝ)

theorem plus_pretrivialization_fiber_inducing :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4),
  Topology.IsInducing ((plusPretrivialization E p p) ∘ (Bundle.TotalSpace.mk p : S4LocalTwistedCharts.TwistedPlus E p → Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E))) := by
  classical
  intro E p
  have hp := S4LocalTwistedCharts.plus_base_cover E p
  have heq : ((plusPretrivialization E p p) ∘ (Bundle.TotalSpace.mk p : S4LocalTwistedCharts.TwistedPlus E p → Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E))) =
      (fun v => (p, S4LocalTwistedCharts.plusEquiv E p p p hp v)) := by
    funext v
    change (p, if h : p ∈ S4LocalTwistedCharts.plusBase E p p then S4LocalTwistedCharts.plusEquiv E p p p h v else 0) =
      (p, S4LocalTwistedCharts.plusEquiv E p p p hp v)
    rw [dif_pos hp]
  rw [heq, Topology.isInducing_const_prod]
  exact (S4LocalTwistedCharts.plusEquiv E p p p hp).toHomeomorph.isInducing

run_cmd do let e ← IO.getStderr; e.putStrLn "B132:PLUS_PREBUNDLE:NOT_PASS"; e.flush


def plusRealPrebundle :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), VectorPrebundle ℝ S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) := by
  classical
  intro E
  refine {
    pretrivializationAtlas := Set.range (fun ab : S4 × S4 => plusPretrivialization E ab.1 ab.2)
    pretrivializationAt := fun p : S4 => plusPretrivialization E p p
    pretrivialization_linear' := ?_
    mem_base_pretrivializationAt := ?_
    pretrivialization_mem_atlas := ?_
    exists_coordChange := ?_
    totalSpaceMk_isInducing := plus_pretrivialization_fiber_inducing E
  }
  · intro e he
    rcases he with ⟨⟨a,b⟩, rfl⟩
    exact (plus_pretrivialization_linear E a b).2
  · intro p
    exact S4LocalTwistedCharts.plus_base_cover E p
  · intro p
    exact ⟨(p,p), rfl⟩
  · intro e he e2 he2
    rcases he with ⟨⟨a,b⟩, rfl⟩
    rcases he2 with ⟨⟨a2,b2⟩, rfl⟩
    refine ⟨(fun p => (TensorProduct.mapL
    ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
    ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ), ?_, ?_⟩
    · exact (S4TwistedTransitionSmoothness.plus_tensorTransition_real_smooth E a b a2 b2).continuousOn
    · intros p hp v
      have hp1 : p ∈ S4LocalTwistedCharts.plusBase E a b := hp.1
      have hp2 : p ∈ S4LocalTwistedCharts.plusBase E a2 b2 := hp.2
      rw [Bundle.Pretrivialization.mk_symm _ hp1]
      have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
        (S4LocalTwistedCharts.plus_overlap_whole E a b a2 b2 p hp1 hp2)
      simpa [plusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, hp1, hp2] using h.symm

theorem plus_realPrebundle_values :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  (plusRealPrebundle E).pretrivializationAtlas = Set.range (fun ab : S4 × S4 => plusPretrivialization E ab.1 ab.2) ∧
  (plusRealPrebundle E).pretrivializationAt = (fun p : S4 => plusPretrivialization E p p) := by
  intro E
  exact ⟨rfl, rfl⟩

theorem plus_realPrebundle_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), (plusRealPrebundle E).IsContMDiff (𝓡 4) ∞ := by
  intro E
  constructor
  intro e he e2 he2
  rcases he with ⟨⟨a,b⟩, rfl⟩
  rcases he2 with ⟨⟨a2,b2⟩, rfl⟩
  refine ⟨(fun p => (TensorProduct.mapL
    ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
    ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ), ?_, ?_⟩
  · exact S4TwistedTransitionSmoothness.plus_tensorTransition_real_smooth E a b a2 b2
  · intros p hp v
    have hp1 : p ∈ S4LocalTwistedCharts.plusBase E a b := hp.1
    have hp2 : p ∈ S4LocalTwistedCharts.plusBase E a2 b2 := hp.2
    rw [Bundle.Pretrivialization.mk_symm _ hp1]
    have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
      (S4LocalTwistedCharts.plus_overlap_whole E a b a2 b2 p hp1 hp2)
    simpa [plusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, hp1, hp2] using h.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B132:MINUS_DATA:NOT_PASS"; e.flush

def minusPretrivialization :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4), Bundle.Pretrivialization S4LocalTwistedCharts.TensorModel (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) → S4) := by
  classical
  intro E a b
  exact {
    toFun := fun q : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) => (q.proj, if hp : q.proj ∈ S4LocalTwistedCharts.minusBase E a b then S4LocalTwistedCharts.minusEquiv E a b q.proj hp q.snd else 0)
    invFun := fun z : S4 × S4LocalTwistedCharts.TensorModel => (⟨z.1, if hp : z.1 ∈ S4LocalTwistedCharts.minusBase E a b then (S4LocalTwistedCharts.minusEquiv E a b z.1 hp).symm z.2 else 0⟩ : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E))
    source := (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) → S4) ⁻¹' (S4LocalTwistedCharts.minusBase E a b)
    target := (S4LocalTwistedCharts.minusBase E a b) ×ˢ Set.univ
    baseSet := S4LocalTwistedCharts.minusBase E a b
    open_baseSet := S4LocalTwistedCharts.minus_base_open E a b
    open_target := (S4LocalTwistedCharts.minus_base_open E a b).prod isOpen_univ
    source_eq := rfl
    target_eq := rfl
    proj_toFun := by intros; rfl
    map_source' := by intro q h; exact ⟨h, Set.mem_univ _⟩
    map_target' := by intro z h; exact h.1
    left_inv' := by
      intro q h
      cases q with
      | mk p v =>
        simp only [Set.mem_preimage] at h
        simp only [dif_pos h]
        simp
    right_inv' := by
      intro z h
      rcases z with ⟨p, v⟩
      simp only [Set.mem_prod, Set.mem_univ, and_true] at h
      simp only [dif_pos h]
      simp
  }

theorem minus_pretrivialization_values :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4),
  (fun q : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) => minusPretrivialization E a b q) =
    (fun q => (q.proj, if hp : q.proj ∈ S4LocalTwistedCharts.minusBase E a b then S4LocalTwistedCharts.minusEquiv E a b q.proj hp q.snd else 0)) ∧
  (fun z : S4 × S4LocalTwistedCharts.TensorModel => (minusPretrivialization E a b).toPartialEquiv.symm z) =
    (fun z : S4 × S4LocalTwistedCharts.TensorModel => (⟨z.1, if hp : z.1 ∈ S4LocalTwistedCharts.minusBase E a b then (let e : S4LocalTwistedCharts.TwistedMinus E z.1 ≃L[ℂ] S4LocalTwistedCharts.TensorModel := S4LocalTwistedCharts.minusEquiv E a b z.1 hp; (e.symm : S4LocalTwistedCharts.TensorModel ≃L[ℂ] S4LocalTwistedCharts.TwistedMinus E z.1) z.2) else 0⟩ : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E))) ∧
  (minusPretrivialization E a b).baseSet = S4LocalTwistedCharts.minusBase E a b ∧
  (minusPretrivialization E a b).source = (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) → S4) ⁻¹' (S4LocalTwistedCharts.minusBase E a b) ∧
  (minusPretrivialization E a b).target = (S4LocalTwistedCharts.minusBase E a b) ×ˢ Set.univ := by
  intro E a b
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem minus_pretrivialization_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4),
  (minusPretrivialization E a b).IsLinear ℂ ∧ (minusPretrivialization E a b).IsLinear ℝ := by
  classical
  intro E a b
  constructor
  · constructor
    intro p hp
    change p ∈ S4LocalTwistedCharts.minusBase E a b at hp
    change IsLinearMap ℂ (fun v => if h : p ∈ S4LocalTwistedCharts.minusBase E a b then S4LocalTwistedCharts.minusEquiv E a b p h v else 0)
    simp only [dif_pos hp]
    exact LinearMap.isLinearMap_of_compatibleSMul ℂ (S4LocalTwistedCharts.minusEquiv E a b p hp).toLinearMap
  · constructor
    intro p hp
    change p ∈ S4LocalTwistedCharts.minusBase E a b at hp
    change IsLinearMap ℝ (fun v => if h : p ∈ S4LocalTwistedCharts.minusBase E a b then S4LocalTwistedCharts.minusEquiv E a b p h v else 0)
    simp only [dif_pos hp]
    exact LinearMap.isLinearMap_of_compatibleSMul ℝ ((S4LocalTwistedCharts.minusEquiv E a b p hp).toLinearMap.restrictScalars ℝ)

theorem minus_pretrivialization_fiber_inducing :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4),
  Topology.IsInducing ((minusPretrivialization E p p) ∘ (Bundle.TotalSpace.mk p : S4LocalTwistedCharts.TwistedMinus E p → Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E))) := by
  classical
  intro E p
  have hp := S4LocalTwistedCharts.minus_base_cover E p
  have heq : ((minusPretrivialization E p p) ∘ (Bundle.TotalSpace.mk p : S4LocalTwistedCharts.TwistedMinus E p → Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E))) =
      (fun v => (p, S4LocalTwistedCharts.minusEquiv E p p p hp v)) := by
    funext v
    change (p, if h : p ∈ S4LocalTwistedCharts.minusBase E p p then S4LocalTwistedCharts.minusEquiv E p p p h v else 0) =
      (p, S4LocalTwistedCharts.minusEquiv E p p p hp v)
    rw [dif_pos hp]
  rw [heq, Topology.isInducing_const_prod]
  exact (S4LocalTwistedCharts.minusEquiv E p p p hp).toHomeomorph.isInducing

run_cmd do let e ← IO.getStderr; e.putStrLn "B132:MINUS_PREBUNDLE:NOT_PASS"; e.flush


def minusRealPrebundle :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), VectorPrebundle ℝ S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) := by
  classical
  intro E
  refine {
    pretrivializationAtlas := Set.range (fun ab : S4 × S4 => minusPretrivialization E ab.1 ab.2)
    pretrivializationAt := fun p : S4 => minusPretrivialization E p p
    pretrivialization_linear' := ?_
    mem_base_pretrivializationAt := ?_
    pretrivialization_mem_atlas := ?_
    exists_coordChange := ?_
    totalSpaceMk_isInducing := minus_pretrivialization_fiber_inducing E
  }
  · intro e he
    rcases he with ⟨⟨a,b⟩, rfl⟩
    exact (minus_pretrivialization_linear E a b).2
  · intro p
    exact S4LocalTwistedCharts.minus_base_cover E p
  · intro p
    exact ⟨(p,p), rfl⟩
  · intro e he e2 he2
    rcases he with ⟨⟨a,b⟩, rfl⟩
    rcases he2 with ⟨⟨a2,b2⟩, rfl⟩
    refine ⟨(fun p => (TensorProduct.mapL
    ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
    ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ), ?_, ?_⟩
    · exact (S4TwistedTransitionSmoothness.minus_tensorTransition_real_smooth E a b a2 b2).continuousOn
    · intros p hp v
      have hp1 : p ∈ S4LocalTwistedCharts.minusBase E a b := hp.1
      have hp2 : p ∈ S4LocalTwistedCharts.minusBase E a2 b2 := hp.2
      rw [Bundle.Pretrivialization.mk_symm _ hp1]
      have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
        (S4LocalTwistedCharts.minus_overlap_whole E a b a2 b2 p hp1 hp2)
      simpa [minusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, hp1, hp2] using h.symm

theorem minus_realPrebundle_values :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  (minusRealPrebundle E).pretrivializationAtlas = Set.range (fun ab : S4 × S4 => minusPretrivialization E ab.1 ab.2) ∧
  (minusRealPrebundle E).pretrivializationAt = (fun p : S4 => minusPretrivialization E p p) := by
  intro E
  exact ⟨rfl, rfl⟩

theorem minus_realPrebundle_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), (minusRealPrebundle E).IsContMDiff (𝓡 4) ∞ := by
  intro E
  constructor
  intro e he e2 he2
  rcases he with ⟨⟨a,b⟩, rfl⟩
  rcases he2 with ⟨⟨a2,b2⟩, rfl⟩
  refine ⟨(fun p => (TensorProduct.mapL
    ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
    ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ), ?_, ?_⟩
  · exact S4TwistedTransitionSmoothness.minus_tensorTransition_real_smooth E a b a2 b2
  · intros p hp v
    have hp1 : p ∈ S4LocalTwistedCharts.minusBase E a b := hp.1
    have hp2 : p ∈ S4LocalTwistedCharts.minusBase E a2 b2 := hp.2
    rw [Bundle.Pretrivialization.mk_symm _ hp1]
    have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
      (S4LocalTwistedCharts.minus_overlap_whole E a b a2 b2 p hp1 hp2)
    simpa [minusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, hp1, hp2] using h.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B132:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory

-- Preserve the same H4 inner product for subsequently appended contract checks.
local instance : InnerProductSpace ℂ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
