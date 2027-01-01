import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData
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

def enlargedNegative {F : Type*} (B U : Set F) : Set (Double B) :=
  range (inclusion B false) ∪ inclusion B true '' U

theorem enlargedNegative_true {F : Type*} (B U : Set F) (h : B ⊆ U) (z : F) :
    inclusion B true z ∈ enlargedNegative B U ↔ z ∈ U := by
  constructor
  · rintro (⟨w,hw⟩ | ⟨w,hw,he⟩)
    · exact h ((seam_eq_iff B z w).mp hw.symm).2
    · exact (inclusion_injective B true he) ▸ hw
  · exact fun hz => Or.inr ⟨z,hz,rfl⟩

theorem enlargedNegative_laws {F : Type*} [TopologicalSpace F] (B U : Set F)
    (hc : IsClosed B) (hu : IsOpen U) (h : B ⊆ U) :
    IsOpen (enlargedNegative B U) ∧
    range (inclusion B true) ∩ enlargedNegative B U = inclusion B true '' U ∧
    interior (range (inclusion B true)) ∪ enlargedNegative B U = univ := by
  constructor
  · change IsOpen ((Quotient.mk (doubleSetoid B) : Bool × F → Quotient (doubleSetoid B)) ⁻¹' enlargedNegative B U)
    have eqs : (Quotient.mk (doubleSetoid B) : Bool × F → Quotient (doubleSetoid B)) ⁻¹' enlargedNegative B U =
        ({false} ×ˢ (univ : Set F)) ∪ ({true} ×ˢ U) := by
      ext ⟨s,z⟩
      cases s
      · constructor
        · exact fun _ => Or.inl ⟨rfl,mem_univ _⟩
        · exact fun _ => Or.inl ⟨z,rfl⟩
      · change inclusion B true z ∈ enlargedNegative B U ↔ _
        rw [enlargedNegative_true B U h]
        simp
    rw [eqs]
    exact ((isOpen_discrete {false}).prod isOpen_univ).union ((isOpen_discrete {true}).prod hu)
  constructor
  · ext y
    constructor
    · rintro ⟨⟨z,rfl⟩, hz⟩
      exact ⟨z,(enlargedNegative_true B U h z).mp hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,rfl⟩,Or.inr ⟨z,hz,rfl⟩⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨s,z,rfl⟩ := every_point_on_original_copy B y
    cases s
    · exact Or.inr (Or.inl ⟨z,rfl⟩)
    · by_cases hz : z ∈ B
      · exact Or.inr (Or.inr ⟨z,h hz,rfl⟩)
      · apply Or.inl
        apply interior_maximal (image_subset_range ..) (inclusion_image_open B Bᶜ hc.isOpen_compl (Subset.rfl) true)
        exact ⟨z,hz,rfl⟩

/-- One actual realized collar, its homeomorphism and zero section, and the exact
one-sided thickening on which the interiors-cover condition holds. -/
theorem actualThickenedCover (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    (∀ p : B, γ (p.val,0) = p.val) ∧ IsOpen U ∧ B ⊆ U ∧
    IsOpen (enlargedNegative B U) ∧
    range (inclusion B true) ∩ enlargedNegative B U = inclusion B true '' U ∧
    interior (range (inclusion B true)) ∪ enlargedNegative B U = univ := by
  let B := actualBoundary x d n hn
  have hw := (actualGC01Data x d n hn).certificate
  obtain ⟨ε,hε,γ,H,hH,_,_,hu,_,_,_,_,_,_,_,_,_,_,h0,rest⟩ := hw
  have hsub : B ⊆ range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val) := by
    intro p hp
    exact ⟨⟨(p,0),hp,le_rfl,hε⟩,h0 ⟨p,hp⟩⟩
  exact ⟨ε,hε,γ,H,hH,h0,hu,hsub,enlargedNegative_laws B _ (actualBoundary_closed x d n hn) hu hsub⟩
#print axioms actualThickenedCover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
