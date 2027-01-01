import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralSupportRank
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (e : OpenPartialHomeomorph X E) {Z : Set X} (s : Z ⊆ e.source) (hc : IsCompact Z) (hs : StarConvex ℝ 0 (e '' Z))
include s hc hs in
theorem physical_chart_rank (j : ℕ) (rank : Module.finrank ℝ E = j+2) (ne : Z.Nonempty) :
    Nonempty ((integralRelativeHomology (j+2) Zᶜ) ≃ₗ[ℤ] ℤ) ∧
    ∀ k, j+2 < k → Subsingleton (integralRelativeHomology k Zᶜ) := by
  let L := e '' Z
  have cp : IsCompact L := hc.image_of_continuousOn (e.continuousOn.mono s)
  have inside : L ⊆ e.target := by rintro _ ⟨p,hp,rfl⟩;exact e.map_source (s hp)
  have back : e.symm '' L = Z := by
    ext x; constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩;simpa [e.left_inv (s hp)] using hp
    · intro hx; exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (s hx)⟩
  have h0 : (0:E) ∈ L := hs.mem (ne.image _)
  have iso (k : ℕ) : Nonempty ((integralRelativeHomology k Zᶜ) ≃ₗ[ℤ] integralRelativeHomology k Lᶜ) := by
    rw [← back]; exact ⟨(integralRelativeHomologyOpenPartialHomeomorphIso k e L cp inside).toLinearEquiv⟩
  refine ⟨⟨(iso _).some.trans (integralSupportTopRank j rank h0 hs cp)⟩,?_⟩
  intro k hk
  haveI := integralSupportAboveRank j k rank hk h0 hs cp
  exact (iso k).some.injective.subsingleton
#print axioms physical_chart_rank
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
