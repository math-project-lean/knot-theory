-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import P040ReusePD05ActualEightTimeOrderOrientation
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01 GC02 GC03 GC05 GC07 GC11 PD04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "sG" => actualDoubleGeneratorCalibration x d n hn

/-- Same original DG06 finite family and its unique positive rational class, read in time-first coordinates of BOTH physical factors by actual integral point naturality. -/
theorem actual_PD05_DG06_originalTimeFirst_eight_readback
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen A)
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)) (sm : ChartSmoothTensorOn 𝓘(ℝ,RawDoubleCoords) G univ)
    (sy : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (L : (E) ≃L[ℝ] Coord 4)
    (K O : Set ((M) × (M))) (kc : IsCompact K) (oo : IsOpen O) (ko : K ⊆ O)
    (W : (M) → Set (M)) (wo : ∀ p, IsOpen (W p)) (wp : ∀ p, p ∈ W p)
    (R : (M) → (E) →L[ℝ] (E))
    (sg : ∀ p y, y ∈ W p → 0 < (R p).det * sG (ind p) (Gen (ind p) y)) :
    let a₀ := fun p : M => signedNativePointChart (Gen (ind p)) (sG (ind p) (Gen (ind p) p)) (laws.2.1 _ _)
    let a := fun p : (M) × (M) => convertChartModel PD06.timeFirstDoubleEight ((a₀ p.1).prod (a₀ p.2))
    let m : ∀ p : M, p ∈ (a₀ p).source := fun p => ⟨(indAt p).symm ▸ mem_chart_source (E) p,trivial⟩
    let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨m p.1,m p.2⟩,trivial⟩
    ∃ (P : (p : K) → ClosedNativePatch 𝓘(ℝ,RawDoubleCoords) G (ordinaryManifoldChart L p.val.1) p.val.1)
      (Q : (p : K) → ClosedNativePatch 𝓘(ℝ,RawDoubleCoords) G (ordinaryManifoldChart L p.val.2) p.val.2)
      (s : Finset K),
      let X := fun i : K => (P i).carrier ×ˢ (Q i).carrier
      let T := ⋃ i ∈ s, X i
      (∀ p : K, p.val ∈ (P p).inside ×ˢ (Q p).inside ∧ X p ⊆ O) ∧
      K ⊆ interior T ∧ IsCompact T ∧ closure T ⊆ O ∧
      Subsingleton (supportH 9 T) ∧ allPointRestrictionInjective 8 T ∧
      ∃! z : supportH 8 T, positiveReadback 8 (trueEightPointOrientation a ac) z := by
  classical
  dsimp only
  let a₀ := fun p : M => signedNativePointChart (Gen (ind p)) (sG (ind p) (Gen (ind p) p)) (laws.2.1 _ _)
  have ap (p : M) : p ∈ (a₀ p).source := ⟨(indAt p).symm ▸ mem_chart_source (E) p,trivial⟩
  have eq := originalEightPointClass_bothAxes a₀ a₀ ap ap
  dsimp only at eq
  rw [eq]
  exact actual_PD05_DG06_eight_readback x d n hn Gen laws ind indAt G sm sy pos L K O kc oo ko W wo wp R sg
#print axioms actual_PD05_DG06_originalTimeFirst_eight_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
