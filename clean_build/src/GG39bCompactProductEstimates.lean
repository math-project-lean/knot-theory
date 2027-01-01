import GG39bProductFiniteEstimates

/-! Finite core functions represented in the unchanged product charts have a
real compact coordinate closure in space and clock. Every requested finite
full derivative order is bounded there, including derivatives of all guards. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCompactProduct
open GG39bSquareCover
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  (I : ModelWithCorners ℝ E H) {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : ι→OpenPartialHomeomorph M F)
  (p : Data I M ι univ (fun i=>(e i).source)) (f : κ→M×ℝ→ℝ)
  (hf : ∀i,ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (f i))
  (he : ∀i,ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target)
  (a b : ℝ) (hlo : ∀i q,q.2≤a→f i q=0) (hhi : ∀i q,b≤q.2→f i q=0)

include hlo hhi in
theorem coordinate_compact (ij : ι×κ) :
    HasCompactSupport (GG39bProductFiniteEstimates.coordinate I e p f ij) := by
  let K := GG39bProductFiniteEstimates.closure I e p ij
  have hK : IsCompact K := GG39bProductFiniteEstimates.closure_compact I e p ij
  apply (hK.prod (isCompact_Icc : IsCompact (Icc a b))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.isClosed.prod isClosed_Icc)
  intro q hq
  have hn : GG39bProductFiniteEstimates.coordinate I e p f ij q≠0 := hq
  refine ⟨GG39bProductFiniteEstimates.coordinate_spatial I e p f ij q hn,?_,?_⟩
  · by_contra hh
    exact hn (GG39bProductFiniteEstimates.coordinate_low I e p f a hlo ij q (le_of_lt (lt_of_not_ge hh)))
  · by_contra hh
    have hz := GG39bProductCoordinates.coordinate_high (e ij.1) (p.guard ij.1) (f ij.2)
      (fun _=>0) b (hhi ij.2) q (le_of_lt (lt_of_not_ge hh))
    exact hn (hz.trans (by simp [GG39bNativeClosure.coordinate]))


include hf he hlo hhi in
theorem exists_bound (m : ℕ) : ∃C : ℝ,0≤C ∧ ∀ij j,j≤m→∀q,
    ‖iteratedFDeriv ℝ j (GG39bProductFiniteEstimates.coordinate I e p f ij) q‖≤C := by
  have hh : ∀ij : ι×κ,∃C : ℝ,0≤C ∧ ∀j≤m,∀q,
      ‖iteratedFDeriv ℝ j (GG39bProductFiniteEstimates.coordinate I e p f ij) q‖≤C := by
    intro ij
    exact (coordinate_compact I e p f a b hlo hhi ij).exists_bound_iteratedFDeriv
      (GG39bProductFiniteEstimates.coordinate_smooth I e p f hf he ij) m
  choose C hC hCb using hh
  refine ⟨∑ij,C ij,Finset.sum_nonneg (fun ij _=>hC ij),?_⟩
  intro ij j hj q
  exact (hCb ij j hj q).trans (Finset.single_le_sum (fun ij _=>hC ij) (Finset.mem_univ ij))

def derivativeRange (m : ℕ) : Set ℝ := {v | ∃ij : ι×κ,∃j≤m,∃q : F×ℝ,
  v=‖iteratedFDeriv ℝ j (GG39bProductFiniteEstimates.coordinate I e p f ij) q‖}
def derivativeBound (m : ℕ) : ℝ := max 0 (sSup (derivativeRange I e p f m))+1

theorem derivativeBound_positive (m : ℕ) : 0<derivativeBound I e p f m := by
  unfold derivativeBound
  linarith [le_max_left (0:ℝ) (sSup (derivativeRange I e p f m))]

include hf he hlo hhi in
theorem native_bound (m j : ℕ) (hj : j≤m) (i : ι) (v : κ) (q : F×ℝ)
    (hq : q.1∈(e i).target) (hy : (e i).symm q.1∈tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ j (fun z=>f v ((e i).symm z.1,z.2)) q‖≤derivativeBound I e p f m := by
  rw [← (GG39bProductFiniteEstimates.coordinate_eventuallyEq I e p f i v q hq hy).iteratedFDeriv ℝ j |>.eq_of_nhds]
  obtain ⟨C,hC,hCb⟩ := exists_bound I e p f hf he a b hlo hhi m
  have hb : BddAbove (derivativeRange I e p f m) :=
    ⟨C,by rintro v ⟨ij,j,hj,q,rfl⟩;exact hCb ij j hj q⟩
  have h := le_csSup hb (show ‖iteratedFDeriv ℝ j (GG39bProductFiniteEstimates.coordinate I e p f (i,v)) q‖∈
    derivativeRange I e p f m from ⟨(i,v),j,hj,q,rfl⟩)
  unfold derivativeBound
  linarith [le_max_right (0:ℝ) (sSup (derivativeRange I e p f m))]

#print axioms native_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCompactProduct
