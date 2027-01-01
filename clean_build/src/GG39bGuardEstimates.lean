import GG39bActualInvariantBoundary
import GG39bProductTailPartition

/-! The larger nested guards have their own uniform full-jet constants and
finite overlap bounds. Constants are separately indexed by each requested
finite order; no bound on all orders at once is asserted. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bGuardEstimates
open GG39bFixedGrid GG39bSquareCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

def generator (f : E → ℝ) (q : E × ℝ) : ℝ := f q.1 * GG39bFixedGrid.guard q.2
def translated (f : E → ℝ) (a : ℝ) (q : E × ℝ) : ℝ := f q.1 * translatedGuard a q.2

theorem generator_compact {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (generator f) := by
  apply (hf.prod GG39bFixedGrid.guard_compact).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
  intro q hq
  exact ⟨subset_closure (fun h0 => hq (by simp [generator,h0])),
    subset_closure (fun h0 => hq (by simp [generator,h0]))⟩

theorem generator_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (generator f) :=
  (hf.comp contDiff_fst).mul (GG39bFixedGrid.guard_smooth.comp contDiff_snd)

def derivativeRange (f : ι → E → ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ i : ι, ∃ k≤m, ∃ q : E × ℝ, r=‖iteratedFDeriv ℝ k (generator (f i)) q‖}
def derivativeBound (f : ι → E → ℝ) (m : ℕ) : ℝ := max 0 (sSup (derivativeRange f m))+1

theorem derivativeRange_bdd (f : ι → E → ℝ)
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ContDiff ℝ ∞ (f i)) (m : ℕ) :
    BddAbove (derivativeRange f m) := by
  have h : ∀ i, ∃ C, 0≤C ∧ ∀ k≤m, ∀ q, ‖iteratedFDeriv ℝ k (generator (f i)) q‖≤C :=
    fun i => (generator_compact (hc i)).exists_bound_iteratedFDeriv (generator_smooth (hs i)) m
  choose C hC hbound using h
  refine ⟨∑ i,C i,?_⟩
  rintro r ⟨i,k,hk,q,rfl⟩
  exact (hbound i k hk q).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

theorem derivativeBound_positive (f : ι → E → ℝ) (m : ℕ) : 0 < derivativeBound f m := by
  unfold derivativeBound
  linarith [le_max_left (0 : ℝ) (sSup (derivativeRange f m))]

theorem translated_derivative (f : E → ℝ) (a : ℝ) (k : ℕ) (q : E × ℝ) :
    iteratedFDeriv ℝ k (translated f a) q = iteratedFDeriv ℝ k (generator f) (q.1,q.2-a) := by
  have heq : translated f a = fun z => generator f (z-(0,a)) := by
    funext z
    simp [translated,generator,translatedGuard]
  rw [heq,iteratedFDeriv_comp_sub]
  congr 1
  exact Prod.ext (sub_zero _) rfl

theorem translated_bound (f : ι → E → ℝ)
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (m k : ℕ) (hk : k≤m) (i : ι) (a : ℝ) (q : E × ℝ) :
    ‖iteratedFDeriv ℝ k (translated (f i) a) q‖ ≤ derivativeBound f m := by
  rw [translated_derivative]
  have hb := le_csSup (derivativeRange_bdd f hc hs m)
    (show ‖iteratedFDeriv ℝ k (generator (f i)) (q.1,q.2-a)‖∈derivativeRange f m from
      ⟨i,k,hk,(q.1,q.2-a),rfl⟩)
  unfold derivativeBound
  linarith [le_max_right (0 : ℝ) (sSup (derivativeRange f m))]

theorem grid_locallyFinite : LocallyFinite (fun k : ℤ => tsupport (translatedGuard (k : ℝ))) := by
  apply (locallyFinite_Icc_of_tendsto
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-2 : ℝ)
      (tendsto_intCast_atTop_atTop : Filter.Tendsto (fun k : ℤ => (k : ℝ)) Filter.atTop Filter.atTop))
    (Filter.tendsto_atBot_add_const_right Filter.atBot (4 : ℝ)
      (tendsto_intCast_atBot_iff.mpr Filter.tendsto_id))).subset
  intro k
  simpa only [sub_eq_add_neg,id_eq] using translatedGuard_tsupport (k : ℝ)

section Native
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {κ : Type*} [Fintype κ] {s : Set M}

theorem native_finite_order_bound [CompactSpace M]
    (e : ι → OpenPartialHomeomorph M E)
    (p : Data I M ι s (fun i => (e i).source)) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,E) I ∞ (e i).symm (e i).target)
    (m k : ℕ) (hk : k≤m) (i : ι) (j : κ) (a : ℝ) (q : E × ℝ)
    (hz : q.1 ∈ (e i).target) (hx : (e i).symm q.1∈tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ k (fun y => f j ((e i).symm y.1)*translatedGuard a y.2) q‖≤
      derivativeBound (GG39bFiniteChartFamily.coordinate e p f) m := by
  have hlocal : translated (GG39bFiniteChartFamily.coordinate e p f (i,j)) a =ᶠ[𝓝 q]
      (fun y => f j ((e i).symm y.1)*translatedGuard a y.2) := by
    have h := (GG39bFiniteChartFamily.coordinate_eventuallyEq e p f i j q.1 hz hx).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (Prod.fst : E × ℝ → E) q)
    filter_upwards [h] with y hy
    exact congrArg (fun r => r*translatedGuard a y.2) hy
  rw [←(hlocal.iteratedFDeriv ℝ k).eq_of_nhds]
  exact translated_bound _ (GG39bFiniteChartFamily.coordinate_compact e p f)
    (GG39bFiniteChartFamily.coordinate_smooth e p f hf he) m k hk (i,j) a q

variable {U : ι → Set M} (p : Data I M ι univ U)
theorem product_guard_locallyFinite : LocallyFinite
    (fun ik : ι × ℤ => tsupport (GG39bProductTail.guard p ik.1 ik.2)) := by
  intro q
  obtain ⟨N,hN,hfin⟩ := grid_locallyFinite q.2
  refine ⟨Prod.snd ⁻¹' N,continuous_snd.continuousAt.preimage_mem_nhds hN,?_⟩
  apply ((Set.toFinite (univ : Set ι)).prod hfin).subset
  rintro ⟨i,k⟩ ⟨y,hy,hyN⟩
  exact ⟨mem_univ _,⟨y.2,(GG39bProductTail.guard_tsupport p i k hy).2,hyN⟩⟩

theorem product_guard_overlap (q : M × ℝ) :
    {ik : ι × ℤ | q ∈ tsupport (GG39bProductTail.guard p ik.1 ik.2)}.ncard≤Fintype.card ι*7 := by
  have hs : {ik : ι × ℤ | q ∈ tsupport (GG39bProductTail.guard p ik.1 ik.2)} ⊆
      (univ : Set ι) ×ˢ {k : ℤ | q.2 ∈ tsupport (translatedGuard (k : ℝ))} := by
    rintro ⟨i,k⟩ h
    exact ⟨mem_univ _,(GG39bProductTail.guard_tsupport p i k h).2⟩
  calc
    _ ≤ ((univ : Set ι) ×ˢ {k : ℤ | q.2 ∈ tsupport (translatedGuard (k : ℝ))}).ncard :=
      Set.ncard_le_ncard hs ((Set.toFinite (univ : Set ι)).prod (grid_locallyFinite.point_finite q.2))
    _ = Fintype.card ι*{k : ℤ | q.2∈tsupport (translatedGuard (k : ℝ))}.ncard := by
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_left _ (guard_grid_tsupport_overlap_bound q.2)
end Native
#print axioms translated_bound
#print axioms native_finite_order_bound
#print axioms product_guard_locallyFinite
#print axioms product_guard_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bGuardEstimates
