import GG39bFiniteChartEstimates

/-! Uniform finite-order tensor bounds for a finite family that is zero at the
low clock and equals its fixed boundary profile at the high clock. Only finitely
many integer translates meet the compact transition strip; all other nonzero
translates are literal translates of the unchanged product generator. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bEventuallyProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

def generator (P : E→ℝ) (ψ : ℝ→ℝ) (q : E×ℝ) : ℝ := P q.1*ψ q.2
def piece (F : E×ℝ→ℝ) (ψ : ℝ→ℝ) (k : ℤ) (q : E×ℝ) : ℝ := F q*ψ (q.2-k)

theorem generator_compact (P : E→ℝ) (ψ : ℝ→ℝ)
    (hP : HasCompactSupport P) (hψ : HasCompactSupport ψ) : HasCompactSupport (generator P ψ) := by
  apply (hP.prod hψ).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
  intro q hq
  have h : P q.1*ψ q.2≠0 := hq
  exact ⟨subset_closure (fun hh=>h (by simp [hh])),subset_closure (fun hh=>h (by simp [hh]))⟩

theorem piece_compact (F : E×ℝ→ℝ) (ψ : ℝ→ℝ) (K : Set E) (l r : ℝ)
    (hK : IsCompact K) (hF : ∀q,F q≠0→q.1∈K) (hψ : tsupport ψ⊆Icc l r) (k : ℤ) :
    HasCompactSupport (piece F ψ k) := by
  apply (hK.prod (isCompact_Icc : IsCompact (Icc ((k:ℝ)+l) ((k:ℝ)+r)))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.isClosed.prod isClosed_Icc)
  intro q hq
  have h : F q*ψ (q.2-k)≠0 := hq
  have h1 : F q≠0 := fun hh=>h (by simp [hh])
  have h2 : ψ (q.2-k)≠0 := fun hh=>h (by simp [hh])
  have ht := hψ (subset_closure h2)
  exact ⟨hF q h1,show q.2∈Icc ((k:ℝ)+l) ((k:ℝ)+r) from ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

variable (F : ι→E×ℝ→ℝ) (P : ι→E→ℝ) (ψ : ℝ→ℝ) (a b l r : ℝ)
  (hFs : ∀i,ContDiff ℝ ∞ (F i)) (hPs : ∀i,ContDiff ℝ ∞ (P i))
  (hψs : ContDiff ℝ ∞ ψ) (hψ : tsupport ψ⊆Icc l r)
  (hPc : ∀i,HasCompactSupport (P i))
  (K : ι→Set E) (hK : ∀i,IsCompact (K i)) (hFK : ∀i q,F i q≠0→q.1∈K i)
  (hlo : ∀i q,q.2≤a→F i q=0) (hhi : ∀i q,b≤q.2→F i q=P i q.1)

include hlo hψ in
theorem low_piece (i : ι) (k : ℤ) (hk : (k:ℝ)+r≤a) : piece (F i) ψ k=0 := by
  funext q
  by_cases hz : ψ (q.2-k)=0
  · simp [piece,hz]
  · have ht := hψ (subset_closure hz)
    simp [piece,hlo i q (by linarith [ht.2])]

include hhi hψ in
theorem high_piece (i : ι) (k : ℤ) (hk : b≤(k:ℝ)+l) :
    piece (F i) ψ k=fun q=>generator (P i) ψ (q-(0,(k:ℝ))) := by
  funext q
  by_cases hz : ψ (q.2-k)=0
  · simp [piece,generator,hz]
  · have ht := hψ (subset_closure hz)
    simp [piece,generator,hhi i q (by linarith [ht.1])]

def exceptions : Finset ℤ := Finset.Icc ⌊a-r⌋ ⌈b-l⌉

theorem exception_mem (k : ℤ) (hlo : ¬((k:ℝ)+r≤a)) (hhi : ¬(b≤(k:ℝ)+l)) :
    k∈exceptions a b l r := by
  apply Finset.mem_Icc.mpr
  constructor
  · have hh : (⌊a-r⌋:ℝ)≤(k:ℝ) := (Int.floor_le _).trans (by linarith)
    exact_mod_cast hh
  · have hh : (k:ℝ)≤(⌈b-l⌉:ℝ) := (show (k:ℝ)≤b-l by linarith).trans (Int.le_ceil _)
    exact_mod_cast hh

include hFs hPs hψs hψ hPc hK hFK hlo hhi in
theorem exists_uniform_bound (m : ℕ) : ∃C : ℝ,0≤C ∧
    ∀i k j,j≤m→∀q,‖iteratedFDeriv ℝ j (piece (F i) ψ k) q‖≤C := by
  classical
  have hpure : ∀i,∃C : ℝ,0≤C ∧ ∀j≤m,∀q,‖iteratedFDeriv ℝ j (generator (P i) ψ) q‖≤C := by
    intro i
    apply (generator_compact (P i) ψ (hPc i)
      (isCompact_Icc.of_isClosed_subset isClosed_closure hψ)).exists_bound_iteratedFDeriv
    exact (hPs i |>.comp contDiff_fst).mul (hψs.comp contDiff_snd)
  choose Cp hCp hCpbound using hpure
  have hfinite : ∀i,∀k : exceptions a b l r,∃C : ℝ,0≤C ∧
      ∀j≤m,∀q,‖iteratedFDeriv ℝ j (piece (F i) ψ k.val) q‖≤C := by
    intro i k
    apply (piece_compact (F i) ψ (K i) l r (hK i) (hFK i) hψ k.val).exists_bound_iteratedFDeriv
    exact (hFs i).mul (hψs.comp (contDiff_snd.sub contDiff_const))
  choose Cf hCf hCfbound using hfinite
  refine ⟨(∑i,Cp i)+(∑i,∑k,Cf i k),add_nonneg (Finset.sum_nonneg (fun i _=>hCp i))
    (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hCf i k))),?_⟩
  intro i k j hj q
  by_cases hl : (k:ℝ)+r≤a
  · rw [low_piece F ψ a l r hψ hlo i k hl]
    simpa using add_nonneg (Finset.sum_nonneg (fun i _=>hCp i))
      (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hCf i k)))
  by_cases hh : b≤(k:ℝ)+l
  · rw [high_piece F P ψ b l r hψ hhi i k hh,iteratedFDeriv_comp_sub]
    apply (hCpbound i j hj (q-(0,(k:ℝ)))).trans
    exact (Finset.single_le_sum (fun i _=>hCp i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hCf i k))))
  · let k' : exceptions a b l r := ⟨k,exception_mem a b l r k hl hh⟩
    apply (hCfbound i k' j hj q).trans
    have hle : Cf i k'≤∑i,∑k,Cf i k :=
      (Finset.single_le_sum (fun k _=>hCf i k) (Finset.mem_univ k')).trans
        (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun k _=>hCf i k)) (Finset.mem_univ i))
    exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _=>hCp i)))

#print axioms exists_uniform_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bEventuallyProduct
