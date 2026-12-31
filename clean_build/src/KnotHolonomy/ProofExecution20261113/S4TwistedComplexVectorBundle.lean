import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import KnotHolonomy.ProofExecution20261113.S4TwistedTransitionSmoothness
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
universe u

open S4TwistedTensorPrebundleFactory

private def parentH4Inner : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
attribute [local instance] parentH4Inner

run_cmd do let e ← IO.getStderr; e.putStrLn "B136:PLUS_HELPERS:NOT_PASS"; e.flush

private theorem plus_atlas_member_indices :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).totalSpaceTopology;
  letI := (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).toFiberBundle;
  ∀ (e : Bundle.Trivialization S4LocalTwistedCharts.TensorModel (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) → S4)),
  MemTrivializationAtlas e →
  ∃ (a b : S4) (he : S4TwistedTensorPrebundleFactory.plusPretrivialization E a b ∈ (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).pretrivializationAtlas),
    e = (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he := by
  intro E
  intro e h
  rcases h.out with ⟨e0, he0, rfl⟩
  change e0 ∈ (plusRealPrebundle E).pretrivializationAtlas at he0
  rw [(plus_realPrebundle_values E).1] at he0
  rcases he0 with ⟨⟨a, b⟩, rfl⟩
  exact ⟨a, b, by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩, rfl⟩

private theorem plus_promoted_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
  (he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  ((plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he).IsLinear ℂ := by
  intro E a b he
  letI := (plusRealPrebundle E).totalSpaceTopology
  exact ⟨(plus_pretrivialization_linear E a b).1.linear⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B136:PLUS_CERTIFICATE:NOT_PASS"; e.flush

theorem plusComplexVectorBundle :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).totalSpaceTopology;
  letI := (S4TwistedTensorPrebundleFactory.plusRealPrebundle E).toFiberBundle;
  VectorBundle ℂ S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) := by
  classical
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := plus_atlas_member_indices E e he
    exact plus_promoted_linear E a b hab
  · intro e e2 he he2
    obtain ⟨a, b, hab, rfl⟩ := plus_atlas_member_indices E e he
    obtain ⟨a2, b2, hab2, rfl⟩ := plus_atlas_member_indices E e2 he2
    letI := plus_promoted_linear E a b hab
    letI := plus_promoted_linear E a2 b2 hab2
    have hc := (S4TwistedTransitionSmoothness.plus_tensorTransition_complex_smooth E a b a2 b2).continuousOn
    refine hc.congr ?_
    intro p hp
    have hp1 : p ∈ S4LocalTwistedCharts.plusBase E a b := hp.1
    have hp2 : p ∈ S4LocalTwistedCharts.plusBase E a2 b2 := hp.2
    have hpp : p ∈ ((plusRealPrebundle E).trivializationOfMemPretrivializationAtlas hab).baseSet ∩
        ((plusRealPrebundle E).trivializationOfMemPretrivializationAtlas hab2).baseSet := hp
    ext v
    dsimp only
    rw [ContinuousLinearEquiv.coe_coe, Bundle.Trivialization.coordChangeL_apply _ _ hpp]
    rw [Bundle.Trivialization.mk_symm _ hpp.1]
    have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
      (S4LocalTwistedCharts.plus_overlap_whole E a b a2 b2 p hp1 hp2)
    simpa [plusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, VectorPrebundle.trivializationOfMemPretrivializationAtlas, FiberPrebundle.trivializationOfMemPretrivializationAtlas, hp1, hp2] using h

run_cmd do let e ← IO.getStderr; e.putStrLn "B136:MINUS_HELPERS:NOT_PASS"; e.flush

private theorem minus_atlas_member_indices :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).totalSpaceTopology;
  letI := (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).toFiberBundle;
  ∀ (e : Bundle.Trivialization S4LocalTwistedCharts.TensorModel (Bundle.TotalSpace.proj : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) → S4)),
  MemTrivializationAtlas e →
  ∃ (a b : S4) (he : S4TwistedTensorPrebundleFactory.minusPretrivialization E a b ∈ (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).pretrivializationAtlas),
    e = (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he := by
  intro E
  intro e h
  rcases h.out with ⟨e0, he0, rfl⟩
  change e0 ∈ (minusRealPrebundle E).pretrivializationAtlas at he0
  rw [(minus_realPrebundle_values E).1] at he0
  rcases he0 with ⟨⟨a, b⟩, rfl⟩
  exact ⟨a, b, by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩, rfl⟩

private theorem minus_promoted_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
  (he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas),
  letI := (minusRealPrebundle E).totalSpaceTopology;
  ((minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he).IsLinear ℂ := by
  intro E a b he
  letI := (minusRealPrebundle E).totalSpaceTopology
  exact ⟨(minus_pretrivialization_linear E a b).1.linear⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B136:MINUS_CERTIFICATE:NOT_PASS"; e.flush

theorem minusComplexVectorBundle :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).totalSpaceTopology;
  letI := (S4TwistedTensorPrebundleFactory.minusRealPrebundle E).toFiberBundle;
  VectorBundle ℂ S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) := by
  classical
  intro E
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).toFiberBundle
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := minus_atlas_member_indices E e he
    exact minus_promoted_linear E a b hab
  · intro e e2 he he2
    obtain ⟨a, b, hab, rfl⟩ := minus_atlas_member_indices E e he
    obtain ⟨a2, b2, hab2, rfl⟩ := minus_atlas_member_indices E e2 he2
    letI := minus_promoted_linear E a b hab
    letI := minus_promoted_linear E a2 b2 hab2
    have hc := (S4TwistedTransitionSmoothness.minus_tensorTransition_complex_smooth E a b a2 b2).continuousOn
    refine hc.congr ?_
    intro p hp
    have hp1 : p ∈ S4LocalTwistedCharts.minusBase E a b := hp.1
    have hp2 : p ∈ S4LocalTwistedCharts.minusBase E a2 b2 := hp.2
    have hpp : p ∈ ((minusRealPrebundle E).trivializationOfMemPretrivializationAtlas hab).baseSet ∩
        ((minusRealPrebundle E).trivializationOfMemPretrivializationAtlas hab2).baseSet := hp
    ext v
    dsimp only
    rw [ContinuousLinearEquiv.coe_coe, Bundle.Trivialization.coordChangeL_apply _ _ hpp]
    rw [Bundle.Trivialization.mk_symm _ hpp.1]
    have h := congrArg (fun f : S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel => f v)
      (S4LocalTwistedCharts.minus_overlap_whole E a b a2 b2 p hp1 hp2)
    simpa [minusPretrivialization, Bundle.Pretrivialization.toFun', PartialEquiv.symm, VectorPrebundle.trivializationOfMemPretrivializationAtlas, FiberPrebundle.trivializationOfMemPretrivializationAtlas, hp1, hp2] using h

run_cmd do let e ← IO.getStderr; e.putStrLn "B136:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle.parentH4Inner
