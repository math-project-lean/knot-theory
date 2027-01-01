import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualThickenedCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier

abbrev ScaleTime := ↥(Set.Icc (0:ℝ) 1)
def scaleTimeZero : ScaleTime := ⟨0, by constructor <;> norm_num⟩
def scaleTimeOne : ScaleTime := ⟨1, by constructor <;> norm_num⟩
def scaleHalfCollar {F : Type*} (B : Set F) (ε : ℝ)
    (v : ScaleTime × ↥(B ×ˢ Ico 0 ε)) : ↥(B ×ˢ Ico 0 ε) :=
  ⟨(v.2.val.1, (1 - v.1.val) * v.2.val.2), v.2.property.1,
    mul_nonneg (sub_nonneg.mpr v.1.property.2) v.2.property.2.1,
    lt_of_le_of_lt (mul_le_of_le_one_left v.2.property.2.1 (sub_le_self _ v.1.property.1))
      v.2.property.2.2⟩

theorem continuous_scaleHalfCollar {F : Type*} [TopologicalSpace F] (B : Set F) (ε : ℝ) :
    Continuous (scaleHalfCollar B ε) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_snd).fst).prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).snd))

/-- The contraction on the literal open range, not a contraction of the entire filled cap.
The final conjunct is the exact formula on every collar coordinate. -/
theorem actualCollarContraction (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    (∀ p : B, γ (p.val,0) = p.val) ∧ IsOpen U ∧ B ⊆ U ∧ IsOpen (enlargedNegative B U) ∧
    range (inclusion B true) ∩ enlargedNegative B U = inclusion B true '' U ∧
    interior (range (inclusion B true)) ∪ enlargedNegative B U = univ ∧
    ∃ K : C(ScaleTime × U, U), (∀ u, K (scaleTimeZero,u) = u) ∧
      (∀ u, (K (scaleTimeOne,u)).val ∈ B) ∧
      (∀ s u, u.val ∈ B → K (s,u) = u) ∧
      ∀ s z, K (s,H z) = H (scaleHalfCollar B ε (s,z)) := by
  let B := actualBoundary x d n hn
  obtain ⟨ε,hε,γ,H,hH,h0,hu,hsub,hV,hI,hcov⟩ := actualThickenedCover x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let K : C(ScaleTime × U, U) := ⟨fun v => H (scaleHalfCollar B ε (v.1,H.symm v.2)),
    H.continuous.comp ((continuous_scaleHalfCollar B ε).comp
      (continuous_fst.prodMk (H.symm.continuous.comp continuous_snd)))⟩
  have read (s : ScaleTime) (z : ↥(B ×ˢ Set.Ico 0 ε)) :
      K (s,H z) = H (scaleHalfCollar B ε (s,z)) := by
    change H (scaleHalfCollar B ε (s,H.symm (H z))) = _
    rw [H.symm_apply_apply]
  refine ⟨ε,hε,γ,H,hH,h0,hu,hsub,hV,hI,hcov,K,?_,?_,?_,read⟩
  · intro u
    obtain ⟨z,rfl⟩ := H.surjective u
    rw [read]
    apply congrArg H
    apply Subtype.ext
    simp [scaleHalfCollar,scaleTimeZero]
  · intro u
    obtain ⟨z,rfl⟩ := H.surjective u
    rw [read,hH]
    change γ (z.val.1, (1-(1:ℝ))*z.val.2) ∈ B
    simpa [h0 ⟨z.val.1,z.property.1⟩] using z.property.1
  · intro s u hb
    let z : ↥(B ×ˢ Set.Ico 0 ε) := ⟨(u.val,0),hb,le_rfl,hε⟩
    have he : H z = u := Subtype.ext ((hH z).trans (h0 ⟨u.val,hb⟩))
    rw [←he,read]
    apply congrArg H
    apply Subtype.ext
    simp [z,scaleHalfCollar]
#print axioms actualCollarContraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
