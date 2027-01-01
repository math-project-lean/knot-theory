import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04TransferPositiveAxes
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC02
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
theorem orderedChartFour (e : OpenPartialHomeomorph X DoubleCoordinates) {K : Set X} (kc : IsCompact K)
    (ks : K ⊆ e.source) (s : StarConvex ℝ 0 (e '' K)) (ne : K.Nonempty) :
    PositiveSupportResult 4 literalFourClass (axesChart e nativeDoubleFour) K := by
  obtain ⟨ins,ss⟩ := axesChart_data e nativeDoubleFour ks s
  exact actual.positive4 _ _ kc ins ss ne
theorem orderedChartProduct (e : OpenPartialHomeomorph X DoubleCoordinates) (f : OpenPartialHomeomorph Y DoubleCoordinates)
    {K : Set X} {L : Set Y} (kc : IsCompact K) (lc : IsCompact L)
    (ks : K ⊆ e.source) (ls : L ⊆ f.source) (s : StarConvex ℝ 0 (e '' K))
    (t : StarConvex ℝ 0 (f '' L)) (kn : K.Nonempty) (ln : L.Nonempty) :
    PositiveSupportResult 8 literalEightClass (axesChart (e.prod f) nativeDoubleEight) (K ×ˢ L) := by
  have st : StarConvex ℝ 0 ((e.prod f) '' (K ×ˢ L)) := by
    rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩ a b ha hb hab
    obtain ⟨u,hu,eu⟩ := s (Set.mem_image_of_mem _ hp) ha hb hab
    obtain ⟨v,hv,fv⟩ := t (Set.mem_image_of_mem _ hq) ha hb hab
    exact ⟨(u,v),⟨hu,hv⟩,Prod.ext eu fv⟩
  obtain ⟨ins,ss⟩ := axesChart_data (e.prod f) nativeDoubleEight (fun p hp => ⟨ks hp.1,ls hp.2⟩) st
  exact actual.positive8 _ _ (kc.prod lc) ins ss (kn.prod ln)
#print axioms orderedChartProduct
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
