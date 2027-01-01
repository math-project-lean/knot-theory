import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualGC11FourPositiveCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TrueFourCofinalRestriction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
open GC01 GC02 GC03 GC05 GC07 GC11 PD04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "I" => 𝓘(ℝ,RawDoubleCoords)
local notation "sgn" => actualDoubleGeneratorCalibration x d n hn

/-- Feed the canonical GC11 closed pieces of the actual auxiliary double into
the original four-cube positive gluing. The overlap sign is derived from the
native GC01 signed calibrations and the actual GC11 normalized charts. -/
theorem actual_GC11_four_hull_in_neighborhood
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    {L : (E) ≃L[ℝ] Coord 4} {G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)}
    {F N B : Set (M)} {ht : (M) → ℝ} {R : (M) → (E) →L[ℝ] (E)}
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen (inferInstance : ChartedSpace (E) (M)))
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (D : GC11Data L G F N B ht R (fun p q => sgn (ind p) (Gen (ind p) q)))
    (sm : ChartSmoothTensorOn (I) G univ) (sy : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (rn : ∀ p, (R p).det ≠ 0)
    (Fc : IsClosed F) :
    let a := fun p : M => convertChartModel tangentNormalSplit4.symm
      (signedNativePointChart (Gen (ind p)) (sgn (ind p) (Gen (ind p) p)) (laws.2.1 _ _))
    ∀ K : Set M,IsCompact K → K ⊆ F → ∀ O : Set M,IsOpen O → K ⊆ O →
      ∃ C : FourHull a,K ⊆ interior ((Fᶜ) ∪ C.carrier) ∧ K ⊆ C.carrier ∧ C.carrier ⊆ F ∩ O := by
  classical
  dsimp only
  intro K kc kf O op ko
  obtain ⟨P,s,fit,inside,cover,geom,_⟩ := actual_GC11_original_four_positive_cover x d n hn Gen laws ind indAt D sm sy pos rn K kc kf Fc
    (fun _ => O) (fun _ => O) (fun _ => op) (fun _ => op) (fun p => ⟨ko p.property,ko p.property⟩)
  let C : FourHull _ := ⟨K,fun i => (P i).carrier ∩ F,fun i => (P i).carrier_compact.inter_right Fc,geom,s⟩
  refine ⟨C,?_,cover,?_⟩
  · apply inside.trans (interior_mono ?_)
    intro q h
    by_cases hf : q ∈ F
    · obtain ⟨i,his,hp⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨i,his,hp,hf⟩)
    · exact Or.inl hf
  · intro q h
    obtain ⟨i,_,hp,hf⟩ := mem_iUnion₂.mp h
    exact ⟨hf,((fit i).2 hp).1⟩
#print axioms actual_GC11_four_hull_in_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
