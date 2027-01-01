import KnotHolonomy.ContractRevision20261024.NativeComplexHomAtlas

/-!
Actual evaluation of the canonical complex dual, in its existing Hom atlas,
is differentiable and smooth over the real base. The evaluation function is
derived from the original chart formula, rather than assumed smooth.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexHomEvaluation

private theorem restrict_smooth :
    ContMDiff 𝓘(ℝ, ℂ →L[ℂ] ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ) := by
  apply ContinuousLinearMap.contMDiff

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

theorem hom_coordinate_eval (x b : B) (f : E b →L[ℂ] ℂ) (v : E b)
    (hb : b ∈ (trivializationAt ℂ E x).baseSet) :
    ((trivializationAt (ℂ →L[ℂ] ℂ) (fun q => E q →L[ℂ] ℂ) x)
      (⟨b, f⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun q => E q →L[ℂ] ℂ))).2
        (((trivializationAt ℂ E x) (⟨b, v⟩ : TotalSpace ℂ E)).2) = f v := by
  change ((trivializationAt ℂ (Bundle.Trivial B ℂ) x).continuousLinearMapAt ℂ b)
    (f ((trivializationAt ℂ E x).symmL ℂ b
      (((trivializationAt ℂ E x) (⟨b, v⟩ : TotalSpace ℂ E)).2))) = f v
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ (show b ∈
    (trivializationAt ℂ (Bundle.Trivial B ℂ) x).baseSet from by trivial)]
  change f ((trivializationAt ℂ E x).symmL ℂ b
    (((trivializationAt ℂ E x) (⟨b, v⟩ : TotalSpace ℂ E)).2)) = f v
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hb]
  rw [Trivialization.symmL_continuousLinearMapAt _ hb]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]

theorem mdifferentiableWithinAt_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q}
    {a : Set B} {x : B}
    (hf : MDifferentiableWithinAt IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) a x)
    (hs : MDifferentiableWithinAt IB (IB.prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) a x) :
    MDifferentiableWithinAt IB 𝓘(ℝ, ℂ) (fun q => f q (s q)) a x := by
  rw [mdifferentiableWithinAt_section] at hf hs
  have h := ((restrict_smooth.mdifferentiable (by simp) _).comp_mdifferentiableWithinAt x hf).clm_apply hs
  apply h.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt ℂ E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E x))]
      with q hq
    exact (hom_coordinate_eval x q (f q) (s q) hq).symm
  · exact (hom_coordinate_eval x x (f x) (s x) (mem_baseSet_trivializationAt ℂ E x)).symm

theorem contMDiffWithinAt_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q}
    {a : Set B} {x : B}
    (hf : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) a x)
    (hs : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) a x) :
    ContMDiffWithinAt IB 𝓘(ℝ, ℂ) ∞ (fun q => f q (s q)) a x := by
  rw [contMDiffWithinAt_section] at hf hs
  have h := ((restrict_smooth _).comp_contMDiffWithinAt x hf).clm_apply hs
  apply h.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt ℂ E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E x))]
      with q hq
    exact (hom_coordinate_eval x q (f q) (s q) hq).symm
  · exact (hom_coordinate_eval x x (f x) (s x) (mem_baseSet_trivializationAt ℂ E x)).symm

theorem mdifferentiableAt_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q} {x : B}
    (hf : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) x)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) x) :
    MDifferentiableAt IB 𝓘(ℝ, ℂ) (fun q => f q (s q)) x := by
  rw [← mdifferentiableWithinAt_univ] at hf hs ⊢
  exact mdifferentiableWithinAt_eval IB hf hs

theorem contMDiffAt_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q} {x : B}
    (hf : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) x)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) x) :
    ContMDiffAt IB 𝓘(ℝ, ℂ) ∞ (fun q => f q (s q)) x := by
  rw [← contMDiffWithinAt_univ] at hf hs ⊢
  exact contMDiffWithinAt_eval IB hf hs

theorem mdifferentiableOn_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q} {a : Set B}
    (hf : MDifferentiableOn IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) a)
    (hs : MDifferentiableOn IB (IB.prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) a) :
    MDifferentiableOn IB 𝓘(ℝ, ℂ) (fun q => f q (s q)) a :=
  fun x hx => mdifferentiableWithinAt_eval IB (hf x hx) (hs x hx)

theorem contMDiffOn_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q} {a : Set B}
    (hf : ContMDiffOn IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))) a)
    (hs : ContMDiffOn IB (IB.prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E)) a) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) ∞ (fun q => f q (s q)) a :=
  fun x hx => contMDiffWithinAt_eval IB (hf x hx) (hs x hx)

theorem mdifferentiable_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q}
    (hf : MDifferentiable IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))))
    (hs : MDifferentiable IB (IB.prod 𝓘(ℝ, ℂ))
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E))) :
    MDifferentiable IB 𝓘(ℝ, ℂ) (fun q => f q (s q)) :=
  fun x => mdifferentiableAt_eval IB (hf x) (hs x)

theorem contMDiff_eval {f : ∀ q, E q →L[ℂ] ℂ} {s : ∀ q, E q}
    (hf : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ))))
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ℂ E))) :
    ContMDiff IB 𝓘(ℝ, ℂ) ∞ (fun q => f q (s q)) :=
  fun x => contMDiffAt_eval IB (hf x) (hs x)

end KnotHolonomy.ContractRevision20261024.NativeComplexHomEvaluation
