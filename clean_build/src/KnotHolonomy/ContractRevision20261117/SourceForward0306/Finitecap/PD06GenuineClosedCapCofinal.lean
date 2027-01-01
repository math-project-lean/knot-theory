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
theorem actual_GC11_four_cofinal_on_closed_clip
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
    let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨(indAt p).symm ▸ mem_chart_source (E) p, trivial⟩,trivial⟩
    ∃ z : supportH 4 F, positiveReadback 4 (trueFourPointOrientation a ac) z ∧
      ∀ (K : Set M) (kf : K ⊆ F), positiveReadback 4 (trueFourPointOrientation a ac) (supportRestriction 4 kf z) ∧
        ∀ (C : FourHull a) (kc : K ⊆ C.carrier) (cf : C.carrier ⊆ F),
          supportRestriction 4 kf z = C.onSubset ac kc := by
  classical
  dsimp only
  let a := fun p : M => convertChartModel tangentNormalSplit4.symm
    (signedNativePointChart (Gen (ind p)) (sgn (ind p) (Gen (ind p) p)) (laws.2.1 _ _))
  let ac : ∀ p,p ∈ (a p).source := fun p => ⟨⟨(indAt p).symm ▸ mem_chart_source (E) p,trivial⟩,trivial⟩
  obtain ⟨P,s,_,_,sub,_,_,_,⟨u,pu,_⟩⟩ := actual_GC11_original_four_positive_cover x d n hn Gen laws ind indAt D sm sy pos rn F Fc.isCompact Subset.rfl Fc
    (fun _ => univ) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => isOpen_univ) (fun _ => ⟨trivial,trivial⟩)
  let T := ⋃ i ∈ s,((P i).carrier ∩ F)
  have eq : T = F := subset_antisymm (by intro q h;obtain ⟨i,_,h⟩ := mem_iUnion₂.mp h;exact h.2) sub
  have hh : ∃ z : supportH 4 F,positiveReadback 4 (trueFourPointOrientation a ac) z := by
    rw [←eq];exact ⟨u,pu⟩
  obtain ⟨z,hz⟩ := hh
  refine ⟨z,hz,fun K kf => ⟨restricted_positiveReadback 4 _ kf hz,?_⟩⟩
  intro C kc cf
  have zz : supportRestriction 4 cf z = C.fundamental ac := (C.signed ac).1 _ _ (fun p =>
    (restricted_positiveReadback 4 _ cf hz p).trans (C.fundamental_positive ac p).symm)
  exact (supportRestriction_comp 4 cf kc z).symm.trans (congrArg (supportRestriction 4 kc) zz)
#print axioms actual_GC11_four_cofinal_on_closed_clip
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
