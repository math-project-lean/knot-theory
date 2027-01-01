import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02GlobalOpenPhaseEmbedding
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
variable {X : Type*} [TopologicalSpace X]
def allScales (r : ℝ × X → X) (V : Set X) : Set X := {z | ∀ s ∈ Icc (0:ℝ) 1, r (s,z) ∈ V}
theorem allScales_open {r : ℝ × X → X} (cr : Continuous r) {V : Set X} (oV : IsOpen V) :
    IsOpen (allScales r V) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  have sub : Icc (0:ℝ) 1 ×ˢ {z} ⊆ r ⁻¹' V := by rintro ⟨s,y⟩ ⟨hs,hy⟩; have e : y=z := hy; subst y; exact hz s hs
  obtain ⟨A,B,_,ob,ha,hb,ab⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton (oV.preimage cr) sub
  exact ⟨B,fun y hy s hs => ab (show (s,y) ∈ A ×ˢ B from ⟨ha hs,hy⟩),ob,hb (mem_singleton _)⟩
theorem allScales_stable {r : ℝ × X → X} (act : ∀ s t z, r (s,r (t,z))=r (s*t,z))
    {V : Set X} {z : X} (hz : z ∈ allScales r V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    r (t,z) ∈ allScales r V := by
  intro s hs
  rw [act]
  exact hz _ ⟨mul_nonneg hs.1 ht.1,(mul_le_mul_of_nonneg_left ht.2 hs.1).trans (by simpa using hs.2)⟩
#print axioms allScales_open
#print axioms allScales_stable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
