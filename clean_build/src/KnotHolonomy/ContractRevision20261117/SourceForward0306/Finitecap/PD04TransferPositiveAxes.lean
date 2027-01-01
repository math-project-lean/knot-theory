import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OrderedPhysicalAxes
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def axesChart (e : OpenPartialHomeomorph X E) (J : E ≃L[ℝ] F) := e.trans J.toHomeomorph.toOpenPartialHomeomorph
theorem axesChart_data (e : OpenPartialHomeomorph X E) (J : E ≃L[ℝ] F) {K : Set X} (src : K ⊆ e.source)
    (star : StarConvex ℝ 0 (e '' K)) :
    K ⊆ (axesChart e J).source ∧ StarConvex ℝ 0 ((axesChart e J) '' K) := by
  constructor
  · exact fun p hp => ⟨src hp,Set.mem_univ _⟩
  · rintro _ ⟨p,hp,rfl⟩ a b ha hb hab
    obtain ⟨q,hq,eq⟩ := star (Set.mem_image_of_mem _ hp) ha hb hab
    refine ⟨q,hq,?_⟩
    change J (e q) = a • 0 + b • J (e p)
    rw [eq,map_add,map_smul,map_smul,map_zero]
#print axioms axesChart_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
