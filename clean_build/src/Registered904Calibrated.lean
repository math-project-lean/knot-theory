import Calibrated904V2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
/-- Actual registered regular density and actual smooth packet, with explicit
orientation-density and punctured calibrated-sign obligations. -/
theorem registered904_calibrated_orientation
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a:axisPlane} {r δ:ℝ} {hd:δ≤r} {U W:Set M}
    {E:punctBox (a:=a) (R:=r) ≃ₜ U} {F:punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L:axisBox a δ→M} {K:M→N} {div:Set N}
    (inv:Original829InverseData hd U W E F L K div) (emb:IsOpenEmbedding (K ∘ L))
    (q₀:axisBox a δ) (s:axisBox a δ→Coord 4) (hs:IsOpenEmbedding s)
    (j:OpenPartialHomeomorph (Coord 4) N)
    (Fs Gs:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) (wS wT:Coord 4→ℝ) :
    let P:=coordinate880Partial q₀ s hs (K ∘ L) emb j
    Four890PhysicalCoordinates j div P Fs Gs A (s q₀) →
    ContDiffOn ℝ ∞ wS A → ContDiffOn ℝ ∞ wT (P '' A) →
    (∀y∈A,wS y≠0) → (∀y∈P '' A,wT y≠0) →
    (∀y∈A,j (P y)∉div→0<calibrated904 P wS wT y) →
    ContinuousOn (calibrated904 P wS wT) A ∧
    (∀y∈A,0<calibrated904 P wS wT y ∧
      calibrated904 P.symm wT wS (P y)=(calibrated904 P wS wT y)⁻¹ ∧
      0<calibrated904 P.symm wT wS (P y)) :=by
  intro P packet ss st ns nt positive
  obtain ⟨R,_,dR,regular⟩:=registered890_same_chart_offaxis inv emb q₀ s hs j A
    packet.1 packet.2.2.1
  have dense:A⊆closure {y | y∈A ∧ j (P y)∉div}:=by
    intro y hy
    apply closure_mono (t:={y | y∈A ∧ j (P y)∉div}) _
      (coordinate896_dense_pullback P A R packet.1 packet.2.2.1 dR hy)
    intro z hz
    exact ⟨hz.1,regular (P z) ⟨⟨z,hz.1,rfl⟩,hz.2⟩⟩
  obtain ⟨oa,_,sub,fw,bw,_⟩:=packet
  refine ⟨calibrated904_continuous P A oa sub fw wS wT ss.continuousOn st.continuousOn ns,?_⟩
  exact calibrated904_positive_closure P A _ oa sub fw bw wS wT ss.continuousOn st.continuousOn
    ns nt (fun _ h=>h.1) dense (fun y h=>positive y h.1 h.2)
#print axioms registered904_calibrated_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
