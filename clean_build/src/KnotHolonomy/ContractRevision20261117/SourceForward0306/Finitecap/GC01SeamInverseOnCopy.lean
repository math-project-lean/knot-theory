import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamRegionReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem signedNormal_involutive (side : Bool) (t : ℝ) :
    signedNormal side (signedNormal side t) = t := by
  cases side <;> simp [signedNormal]

/-- On a specified original copy, the seam inverse uses its signed time,
not an uncontrolled absolute-value branch. All actual collar-domain and
boundary-chart-target conditions are recovered from the true chart overlap. -/
theorem collarDoubleSeam_inverse_on_copy {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (he : ∀ z, collarProductHomeomorph B ε γ H z ∈
      subsetBoundary B (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
      z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) (side : Bool)
    (u : (Fin 3 → ℝ) × ℝ) :
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p c
    u ∈ C.target → C.symm u ∈ range (inclusion B side) →
      u.1 ∈ c.target ∧ signedNormal side u.2 ∈ Set.Ico 0 ε ∧
      C.symm u = inclusion B side (γ ((c.symm u.1).val,signedNormal side u.2)) := by
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let C := collarDoubleEuclideanSeam B U ε hU e he p c
  dsimp only
  intro hu hcopy
  obtain ⟨y,hyw⟩ := hcopy
  have hyU : y ∈ U := by
    have h := collarDoubleEuclideanSeam_projection_region B U ε hU e he p c
      (C.symm u) (C.map_target hu)
    rw [←hyw,projection_inclusion] at h
    exact h
  let z := e.symm ⟨y,hyU⟩
  have hr := collarDoubleEuclideanSeam_region_copy B U ε hU e he p c side ⟨y,hyU⟩
  have hyS : inclusion B side y ∈ C.source := hyw.symm ▸ C.map_target hu
  have hzS : z.1 ∈ c.source := hr.1.mp hyS
  have hue : u = (c z.1,signedNormal side z.2.val) := by
    calc
      u = C (C.symm u) := (C.right_inv hu).symm
      _ = C (inclusion B side y) := congrArg C hyw.symm
      _ = (c z.1,signedNormal side z.2.val) := hr.2
  have hbase : c.symm u.1 = z.1 := by
    rw [congrArg Prod.fst hue]
    exact c.left_inv hzS
  have htime : signedNormal side u.2 = z.2.val := by
    rw [congrArg Prod.snd hue]
    exact signedNormal_involutive side z.2.val
  have hγ : γ (z.1.val,z.2.val) = y := by
    have h := collarProductHomeomorph_readback B ε γ H hH z
    have hz : e z = (⟨y,hyU⟩ : U) := e.apply_symm_apply _
    exact h.symm.trans (congrArg Subtype.val hz)
  refine ⟨?_,?_,?_⟩
  · rw [congrArg Prod.fst hue]
    exact c.map_source hzS
  · rw [htime]
    exact z.2.property
  · rw [hbase,htime,hγ]
    exact hyw.symm

#print axioms signedNormal_involutive
#print axioms collarDoubleSeam_inverse_on_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
