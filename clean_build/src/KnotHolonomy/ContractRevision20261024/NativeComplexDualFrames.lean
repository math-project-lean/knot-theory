import KnotHolonomy.ContractRevision20261024.NativeComplexDualLocalEvaluation
import KnotHolonomy.ContractRevision20261024.NativeComplexHomSmooth

/-!
Actual prescribed frame duals are parallel wherever the original unit is
parallel. Both local smoothness suppliers are derived in the same atlas;
the pairing is literally one on its genuine base set.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualFrames
open NativeComplexConnectionLocality NativeComplexDualConnection
open NativeComplexDualLocalEvaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I]

omit [∀ p, IsScalarTower ℝ ℂ (V p)] [IsManifold I ∞ M] in
theorem frame_unit_contMDiffOn
    (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ V → M)) [MemTrivializationAtlas e] :
    ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, e.symmL ℂ q 1⟩ : TotalSpace ℂ V)) e.baseSet := by
  apply (e.contMDiffOn_section_baseSet_iff (IB := I)).mpr
  apply (contMDiffOn_const (c := (1 : ℂ))).congr
  intro q hq
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hq,
    e.continuousLinearMapAt_symmL hq]

omit [IsManifold I ∞ M] in
theorem dual_frame_contMDiffOn (x : M)
    (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ V → M)) [MemTrivializationAtlas e] :
    ContMDiffOn I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, e.continuousLinearMapAt ℂ q⟩ :
        TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))) e.baseSet := by
  let : VectorBundle ℝ (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) :=
    NativeComplexBundleRealStructure.realVectorBundle
  let : ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) I :=
    NativeComplexHomSmooth.complexLineHom_real_smooth I
      (E₁ := V) (E₂ := Bundle.Trivial M ℂ)
  let et := trivializationAt ℂ (Bundle.Trivial M ℂ) x
  let ed := Trivialization.continuousLinearMap (RingHom.id ℂ) e et
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, e.continuousLinearMapAt ℂ q⟩ :
        TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))) ed.baseSet := by
    apply (ed.contMDiffOn_section_baseSet_iff (IB := I)).mpr
    apply (contMDiffOn_const (c := (1 : ℂ →L[ℂ] ℂ))).congr
    intro q hq
    change q ∈ e.baseSet ∩ et.baseSet at hq
    apply ContinuousLinearMap.ext
    intro z
    change et.continuousLinearMapAt ℂ q
      (e.continuousLinearMapAt ℂ q (e.symmL ℂ q z)) = z
    rw [e.continuousLinearMapAt_symmL hq.1,
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ et hq.2]
    rfl
  exact h.mono (fun q hq => ⟨hq, by trivial⟩)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Parallelism of an actual native frame transfers to its actual dual
frame, with the original same connection and the original base set. -/
theorem dualConnection_frame_eq_zero (b : CovariantDerivative I ℂ V)
    (hC : GlobalComplexLeibniz I b)
    (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ V → M)) [MemTrivializationAtlas e]
    {p : M} (hp : p ∈ e.baseSet)
    (hb : b (fun q => e.symmL ℂ q 1) p = 0) :
    dualConnection I b (fun q => e.continuousLinearMapAt ℂ q) p = 0 := by
  have he : (fun q => e.continuousLinearMapAt ℂ q (e.symmL ℂ q 1)) =ᶠ[𝓝 p]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    exact e.continuousLinearMapAt_symmL hq 1
  have hd : mvfderiv I (fun q => e.continuousLinearMapAt ℂ q (e.symmL ℂ q 1)) p = 0 := by
    change mfderiv I 𝓘(ℝ, ℂ) (fun q => e.continuousLinearMapAt ℂ q (e.symmL ℂ q 1)) p = 0
    rw [he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ)), mfderiv_const]
    simp
  apply ContinuousLinearMap.ext
  intro v
  have h := dualConnection_evaluation_on_open I b hC e.open_baseSet
    (dual_frame_contMDiffOn I p e) (frame_unit_contMDiffOn I e) hp v
  rw [hd, hb] at h
  have hunit : dualConnection I b (fun q => e.continuousLinearMapAt ℂ q) p v
      (e.symmL ℂ p 1) = 0 := by
    simpa only [zero_apply, map_zero, add_zero] using h.symm
  apply ContinuousLinearMap.ext
  intro w
  change dualConnection I b (fun q => e.continuousLinearMapAt ℂ q) p v w = 0
  have hw : w = e.continuousLinearMapAt ℂ p w • e.symmL ℂ p 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, e.symmL_continuousLinearMapAt hp]
  rw [hw, map_smul, hunit, smul_zero]

end KnotHolonomy.ContractRevision20261024.NativeComplexDualFrames
